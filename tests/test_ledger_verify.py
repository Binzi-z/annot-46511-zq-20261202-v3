# -*- coding: utf-8 -*-
"""ledger_verify 的单元测试：小历史独立枚举验算 + 各机制专项。"""

import random
import unittest

from ledger_verify import (
    Entry, Export, Op, Stats, View,
    build_demo, build_universe, difference_proof, enumerate_naive,
    history_key, must_visible, seal_signature, solve, state_at,
    view_from_export,
)


def make_view(batches, truth, K, keep_pins=None, keep_seals=None, seed=0):
    """由真实历史生成一套导出视图：随机漏报观测与签章。"""
    rnd = random.Random(seed)
    cum, all_seals = set(), {}
    for k in range(1, K + 1):
        for b, s in truth.items():
            if s == k:
                cum |= {o.oid for o in batches[b]}
        all_seals[k] = seal_signature(k, cum)
    pins = {b: s for b, s in truth.items()
            if keep_pins is None or rnd.random() < keep_pins}
    seals = {k: v for k, v in all_seals.items()
             if keep_seals is None or rnd.random() < keep_seals}
    return View("t", batches, pins, seals, K), all_seals


class CrossCheckSmall(unittest.TestCase):
    """小历史：求解器结果必须与独立枚举完全一致。"""

    def test_random_small_histories(self):
        for trial in range(40):
            rnd = random.Random(1000 + trial)
            nb, K = rnd.randint(3, 6), rnd.randint(1, 3)
            batches = {}
            for i in range(nb):
                b = "B%d" % i
                batches[b] = (Op(b, "X%d" % i, "证物%d" % i, "add", "p%d" % i, i),)
            truth = {b: rnd.randint(1, K) for b in batches}
            view, _ = make_view(batches, truth, K,
                                keep_pins=rnd.choice([0.3, 0.5, 0.8]),
                                keep_seals=rnd.choice([0.4, 0.7, 1.0]),
                                seed=trial)
            fast = {history_key(h) for h in solve(view)}
            slow = {history_key(h) for h in enumerate_naive(view)}
            self.assertEqual(fast, slow, "trial %d 求解器与独立枚举不一致" % trial)

    def test_inconsistent_pins_both_empty(self):
        batches = {"B0": (Op("B0", "X", "甲物", "add", "p", 0),),
                   "B1": (Op("B1", "Y", "乙物", "add", "q", 1),)}
        view = View("t", batches, {"B0": 1, "B1": 2},
                    {1: seal_signature(1, {"B0:X", "B1:Y"})}, 2)
        self.assertEqual(solve(view), [])
        self.assertEqual(enumerate_naive(view), [])


class DemoScenario(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.batches, cls.truth, cls.K, exports = build_demo()
        uni, cls.report = build_universe(list(exports))
        cls.uni = {b: tuple(ops.values()) for b, ops in uni.items()}
        cls.views = {ex.label: view_from_export(ex, cls.uni, cls.report["K"])
                     for ex in exports}
        cls.feasible = {lb: solve(v) for lb, v in cls.views.items()}

    def test_seal_order_may_invert_gen_order(self):
        # B03 的 gen=5 晚于 B02 的 gen=3,4，却封存在更早的槽位 —— 必须被允许
        truth = self.truth
        max_gen = lambda b: max(o.gen for o in self.batches[b])
        self.assertGreater(max_gen("B03"), max_gen("B02"))
        self.assertLess(truth["B03"], truth["B02"])
        self.assertIn(truth, [dict(h) for h in self.feasible["甲"]])

    def test_consistency_and_difference(self):
        # 甲 vs 丙：一致；甲 vs 乙：不一致且证明可复算
        proof_ac, sa, sc = difference_proof(self.views["甲"], self.views["丙"])
        self.assertIsNone(proof_ac)
        self.assertEqual(sa, sc)
        proof_ab, sa, sb = difference_proof(self.views["甲"], self.views["乙"])
        self.assertIsNotNone(proof_ab)
        self.assertNotEqual(sa, sb)
        self.assertTrue(proof_ab.verify(self.views[proof_ab.feasible_in],
                                        self.views[proof_ab.infeasible_in]))
        # 极小性：再删任何一条钉住，对方就不再被证伪
        self.assertEqual(proof_ab.pins, {"B02": 3})

    def test_underreported_seal_gives_multiple_histories(self):
        # 乙漏报 sig2 与批次 B02 -> B02 可落于槽 2 或槽 3
        slots = sorted(h["B02"] for h in self.feasible["乙"])
        self.assertEqual(slots, [2, 3])
        self.assertEqual(len(self.feasible["甲"]), 1)

    def test_must_visible_states(self):
        mv = must_visible(self.views["乙"], self.feasible["乙"])
        # 封存点 1：两条历史一致，全部必定可见
        self.assertEqual(set(mv[1]), {"B01:JIAN", "B01:FU", "B03:JING"})
        # 封存点 2：B02 是否已封存不确定，且 B01:JIAN 可能被补刻云纹改写，
        # 故必定可见集合收缩（状态值不唯一即不算必定可见）
        self.assertNotIn("B02:LUOPAN", mv[2])
        self.assertNotIn("B01:JIAN", mv[2])
        self.assertIn("B03:JING", mv[2])
        # 封存点 3：末槽覆盖一切，但 B01:JIAN 的值仍依赖 B02 落槽先后
        self.assertIn("B04:JIAN2", mv[3])

    def test_reconcile_duplicates_and_same_name(self):
        dups = [(oid, kind) for oid, _, kind in self.report["duplicates"]]
        self.assertIn(("B01:JIAN", "日志内重复补录"), dups)  # 重复补录被鉴别并去重
        self.assertEqual(self.report["conflicts"], [])
        same = self.report["same_name"]
        self.assertIn("桃木剑", same)
        self.assertEqual(set(same["桃木剑"]),
                         {"B01:JIAN", "B02:JIANFIX", "B04:JIAN2"})

    def test_atomicity_conflict_detected(self):
        # 同一批次两条目封存次序不一致 -> 原子性冲突 -> 无可行历史
        op = Op("B09", "Z", "断剑", "add", "残片", 0)
        ex = Export("丁", (Entry(op, 1), Entry(op, 2)), {})
        uni, rep = build_universe([ex])
        uni = {b: tuple(ops.values()) for b, ops in uni.items()}
        view = view_from_export(ex, uni, rep["K"])
        self.assertTrue(view.conflict)
        self.assertEqual(solve(view), [])


class RecomputeCount(unittest.TestCase):
    """规模变更记录：实际复算的签章依赖数必须显著小于朴素枚举。"""

    def test_solver_recomputes_fewer_dependencies(self):
        rnd = random.Random(7)
        nb, K = 8, 3
        batches = {}
        for i in range(nb):
            b = "B%d" % i
            batches[b] = (Op(b, "X%d" % i, "证物%d" % i, "add", "p%d" % i, i),)
        truth = {b: rnd.randint(1, K) for b in batches}
        view, _ = make_view(batches, truth, K, keep_pins=0.4,
                            keep_seals=1.0, seed=7)
        s_fast, s_slow = Stats(), Stats()
        a = {history_key(h) for h in solve(view, stats=s_fast)}
        b = {history_key(h) for h in enumerate_naive(view, stats=s_slow)}
        self.assertEqual(a, b)
        self.assertLess(s_fast.sig_checks, s_slow.sig_checks)
        self.assertLess(s_fast.nodes, s_slow.nodes)


if __name__ == "__main__":
    unittest.main()
