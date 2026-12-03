# -*- coding: utf-8 -*-
"""双账核验：两套离线证据登记簿导出的可行历史一致性检验（纯标准库）。

模型约定
--------
* 证物 / 变更（Op）：以 (batch, item) 为唯一身份；name 只是登记名，
  不同批次里的同名证物是**不同**证物。变更携带目标 target（默认自身），
  kind ∈ {add, update, remove}。
* 批次（Batch）：原子单位。补录必须整批落到同一个封存槽位（批次原子性）。
* 每项变更记录两个次序来源：
    - gen      操作生成顺序（只决定同一槽位内状态的应用次序）；
    - seal_seq 封存点序号（观测钉住该批次的封存槽位）。
  二者互不约束：允许封存顺序逆于操作生成顺序。
* 封存点 k 的签章（已封存签章累计规则）：
      sig_k = H("SEAL" | k | set_digest(截至 k 已封存的全部变更 oid))
  只取决于累计集合，与批次到达先后无关，因此封存逆序不影响验章。
* 单个日志可漏报：既可能漏变更（未观测批次 = 补录候选，槽位自由），
  也可能漏签章（未记录的封存点不构成约束）。
* 可行历史：给宇宙中每个批次指派封存槽位 slot ∈ 1..K，使得
    (a) 已观测批次服从其 seal_seq（同批两条目 seal_seq 不一致 => 原子性冲突）；
    (b) 每条已记录签章与对应累计集合匹配；
    (c) 末槽强制封存全部剩余批次（最终签章覆盖一切）。
* 双账核验：在两套导出的并集宇宙上分别求可行历史集合，比较是否一致；
  不一致时输出最短（逐条不可再删的极小钉住集）且可复算的差异证明；
  并给出每个封存点上"必定可见"的证物状态（所有可行历史可见状态的交集）。
"""

from __future__ import annotations

import hashlib
import itertools
import random
import sys
from dataclasses import dataclass, field


# ---------------------------------------------------------------- 签章

def _h(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def set_digest(oids) -> str:
    """一组变更标识的规范摘要（与顺序无关）。"""
    return _h("SET|" + "|".join(sorted(oids)))


def seal_signature(k: int, cumulative_oids) -> str:
    """封存点 k 的累计签章：只取决于截至 k 已封存的全部变更集合。"""
    return _h("SEAL|%d|%s" % (k, set_digest(cumulative_oids)))


# ---------------------------------------------------------------- 数据模型

@dataclass(frozen=True)
class Op:
    batch: str
    item: str
    name: str
    kind: str          # 'add' | 'update' | 'remove'
    payload: str
    gen: int           # 次序来源一：操作生成顺序
    target: str = ""   # 变更作用的证物 oid，默认自身

    @property
    def oid(self) -> str:
        return "%s:%s" % (self.batch, self.item)

    @property
    def tgt(self) -> str:
        return self.target or self.oid


@dataclass(frozen=True)
class Entry:
    op: Op
    seal_seq: int      # 次序来源二：封存点序号


@dataclass
class Export:
    label: str
    entries: tuple     # Entry 元组（单日志，可漏报）
    seals: dict        # 已记录的封存签章 {k: sig}（可漏报）


@dataclass
class View:
    """一套导出在并集宇宙上的求解视图。"""
    label: str
    batches: dict      # batch -> tuple[Op, ...]（并集宇宙）
    pins: dict         # batch -> slot（本导出观测钉住）
    seals: dict        # k -> sig（本导出记录的签章）
    K: int
    conflict: bool = False


class Stats:
    """复算计数：nodes = 展开的候选结点数，sig_checks = 实际重算的签章依赖数。"""
    __slots__ = ("nodes", "sig_checks")

    def __init__(self):
        self.nodes = 0
        self.sig_checks = 0


# ---------------------------------------------------------------- 观测合并

def build_universe(exports):
    """合并各导出观测，鉴别重复补录与不同批次的同名证物。

    返回 (batches, report)：
      batches: batch -> {oid: Op} 的并集宇宙；
      report:  duplicates  重复补录（同一 (batch,item) 内容一致的再次登记，去重）；
               conflicts   同一 oid 内容或封存次序冲突；
               same_name   同名但不同 oid 的证物（不同批次，鉴别为不同证物）；
               K           封存点总数。
    """
    batches = {}
    owners = {}
    for ex in exports:
        seen_in_export = {}
        for e in ex.entries:
            batches.setdefault(e.op.batch, {})[e.op.oid] = e.op
            owners.setdefault(e.op.oid, []).append((ex.label, e, e.op.oid in seen_in_export))
            seen_in_export[e.op.oid] = True
    duplicates, conflicts = [], []
    for oid, lst in sorted(owners.items()):
        first = lst[0][1]
        for label, e, within in lst[1:]:
            kind = "日志内重复补录" if within else "跨日志重复登记"
            if e == first:
                duplicates.append((oid, label, kind))
            else:
                conflicts.append((oid, first, e))
    names = {}
    for ops in batches.values():
        for o in ops.values():
            names.setdefault(o.name, set()).add(o.oid)
    same_name = {n: sorted(o) for n, o in sorted(names.items()) if len(o) > 1}
    K = max([e.seal_seq for ex in exports for e in ex.entries]
            + [k for ex in exports for k in ex.seals])
    return batches, {
        "duplicates": duplicates,
        "conflicts": conflicts,
        "same_name": same_name,
        "K": K,
    }


def view_from_export(ex: Export, batches, K: int) -> View:
    pins = {}
    conflict = False
    for e in ex.entries:
        prev = pins.setdefault(e.op.batch, e.seal_seq)
        if prev != e.seal_seq:
            conflict = True  # 同批条目封存次序不一致：违反批次原子性
    return View(ex.label, batches, pins, dict(ex.seals), K, conflict)


# ---------------------------------------------------------------- 求解器

def _subsets(fs):
    items = tuple(fs)
    for r in range(len(items) + 1):
        for combo in itertools.combinations(items, r):
            yield frozenset(combo)


def solve(view: View, extra_pins=None, limit=None, stats: Stats = None):
    """求全部可行历史（每个历史 = {batch: slot}）。

    逐封存槽位推进：第 k 层从未分配的自由批次中选出落入槽 k 的子集，
    一旦某封存点的累计集合定型且签章已记录，立即验章剪枝——
    因此实际需要复算的签章依赖数远小于朴素枚举。
    """
    if stats is None:
        stats = Stats()
    if view.conflict:
        return []
    pins = dict(view.pins)
    if extra_pins:
        for b, s in extra_pins.items():
            if b in pins and pins[b] != s:
                return []
            pins[b] = s
    K = view.K
    oids_of = {b: frozenset(o.oid for o in ops) for b, ops in view.batches.items()}
    for b, s in pins.items():
        if b not in oids_of or not 1 <= s <= K:
            return []
    pinned_oids = {k: frozenset() for k in range(1, K + 1)}
    for b, s in pins.items():
        pinned_oids[s] = pinned_oids[s] | oids_of[b]
    free = frozenset(oids_of) - frozenset(pins)
    results = []

    def rec(k, remaining, cum, assign):
        if limit is not None and len(results) >= limit:
            return
        if k > K:
            if not remaining:
                results.append(dict(assign))
            return
        choices = (remaining,) if k == K else _subsets(remaining)
        for S in choices:
            S = frozenset(S)
            stats.nodes += 1
            new = cum | pinned_oids[k]
            for b in S:
                new = new | oids_of[b]
            if k in view.seals:
                stats.sig_checks += 1
                if seal_signature(k, new) != view.seals[k]:
                    continue
            for b in S:
                assign[b] = k
            rec(k + 1, remaining - S, new, assign)
            for b in S:
                del assign[b]

    rec(1, free, frozenset(), dict(pins))
    return results


def enumerate_naive(view: View, stats: Stats = None):
    """独立枚举（小历史验算用）：对每个自由批次独立遍历 1..K 的全部组合，
    每个候选从头重算全部已记录签章。与 solve 的实现路径完全独立。"""
    if stats is None:
        stats = Stats()
    if view.conflict:
        return []
    pins = view.pins
    K = view.K
    oids_of = {b: frozenset(o.oid for o in ops) for b, ops in view.batches.items()}
    for b, s in pins.items():
        if b not in oids_of or not 1 <= s <= K:
            return []
    free = sorted(b for b in oids_of if b not in pins)
    results = []
    for combo in itertools.product(range(1, K + 1), repeat=len(free)):
        stats.nodes += 1
        assign = dict(pins)
        assign.update(zip(free, combo))
        cum = set()
        ok = True
        for k in range(1, K + 1):
            for b, s in assign.items():
                if s == k:
                    cum |= oids_of[b]
            if k in view.seals:
                stats.sig_checks += 1
                if seal_signature(k, cum) != view.seals[k]:
                    ok = False
                    break
        if ok:
            results.append(assign)
    return results


def history_key(h) -> tuple:
    return tuple(sorted(h.items()))


# ---------------------------------------------------------------- 可见状态

def state_at(view: View, assignment, k: int) -> dict:
    """封存点 k 的可见状态：按 (slot, gen) 次序应用 slot<=k 的全部变更。"""
    ops = []
    for b, s in assignment.items():
        if s <= k:
            ops.extend(view.batches[b])
    ops.sort(key=lambda o: (assignment[o.batch], o.gen, o.batch, o.item))
    state = {}
    for o in ops:
        if o.kind == "remove":
            state.pop(o.tgt, None)
        else:
            state[o.tgt] = (o.kind, o.name, o.payload)
    return state


def must_visible(view: View, histories) -> dict:
    """各封存点必定可见的状态 = 所有可行历史在该点可见状态的交集。"""
    out = {}
    for k in range(1, view.K + 1):
        states = [state_at(view, h, k) for h in histories]
        if not states:
            out[k] = None
            continue
        common = dict(states[0])
        for st in states[1:]:
            for oid in list(common):
                if oid not in st or st[oid] != common[oid]:
                    del common[oid]
        out[k] = common
    return out


# ---------------------------------------------------------------- 差异证明

@dataclass
class DifferenceProof:
    """最短可复算差异证明：极小钉住集 pins 在一套导出中可行、另一套中不可行。"""
    pins: dict
    feasible_in: str
    infeasible_in: str

    def verify(self, good: View, bad: View) -> bool:
        """复算：pins 在 good 中至少有一条可行历史，在 bad 中一条也没有。"""
        return (len(solve(good, extra_pins=self.pins, limit=1)) > 0
                and len(solve(bad, extra_pins=self.pins, limit=1)) == 0)


def difference_proof(va: View, vb: View):
    """比较两视图的可行历史集合；不一致时返回极小差异证明。

    返回 (proof 或 None, 集合A, 集合B)，集合元素为 history_key。
    """
    sa = {history_key(h) for h in solve(va)}
    sb = {history_key(h) for h in solve(vb)}
    if sa == sb:
        return None, sa, sb
    if sa - sb:
        witness, good, bad = dict(next(iter(sa - sb))), va, vb
    else:
        witness, good, bad = dict(next(iter(sb - sa))), vb, va
    pins = dict(witness)
    changed = True
    while changed:  # 逐条删除仍能在对方证伪，则该条多余（极小化）
        changed = False
        for b in list(pins):
            trial = {x: s for x, s in pins.items() if x != b}
            if not solve(bad, extra_pins=trial, limit=1):
                pins = trial
                changed = True
    return DifferenceProof(pins, good.label, bad.label), sa, sb


# ---------------------------------------------------------------- 演示数据

def build_demo():
    """虚构证物：桃木剑、符纸、罗盘、铜镜，及另一件同名'桃木剑'。"""
    B01 = (Op("B01", "JIAN", "桃木剑", "add", "桃木，长三尺", 1),
           Op("B01", "FU", "符纸", "add", "黄纸朱砂", 2))
    B02 = (Op("B02", "LUOPAN", "罗盘", "add", "铜制天池", 3),
           Op("B02", "JIANFIX", "桃木剑", "update", "补刻云纹", 4, target="B01:JIAN"))
    B03 = (Op("B03", "JING", "铜镜", "add", "背面铸兽纹", 5),)
    B04 = (Op("B04", "JIAN2", "桃木剑", "add", "另一件同名证物（仿品）", 6),)
    batches = {"B01": B01, "B02": B02, "B03": B03, "B04": B04}
    # 真实历史：B03(gen=5) 与 B01 同封于槽 1，先于 gen=3,4 的 B02 —— 封存逆于生成顺序
    truth = {"B01": 1, "B03": 1, "B02": 2, "B04": 3}
    K = 3
    cum, seals = set(), {}
    for k in range(1, K + 1):
        for b, s in truth.items():
            if s == k:
                cum |= {o.oid for o in batches[b]}
        seals[k] = seal_signature(k, cum)

    def ent(b, *idx):
        return tuple(Entry(batches[b][i], truth[b]) for i in idx)

    # 甲：漏报批次 B03；签章齐全
    ex_a = Export("甲", ent("B01", 0, 1) + ent("B02", 0, 1) + ent("B04", 0), dict(seals))
    # 乙：漏报批次 B02 与签章 sig2；含一条 B01:JIAN 的重复补录
    ex_b = Export("乙", ent("B01", 0, 1) + ent("B03", 0) + ent("B04", 0)
                  + (Entry(B01[0], truth["B01"]),),
                  {1: seals[1], 3: seals[3]})
    # 丙：观测完整，用于演示"一致"结论
    ex_c = Export("丙", ent("B01", 0, 1) + ent("B02", 0, 1)
                  + ent("B03", 0) + ent("B04", 0), dict(seals))
    return batches, truth, K, (ex_a, ex_b, ex_c)


def _fmt_state(state) -> str:
    if state is None:
        return "  （无可行历史）"
    if not state:
        return "  （空）"
    return "\n".join("  %s -> %s[%s] %s" % (oid, v[1], v[0], v[2])
                     for oid, v in sorted(state.items()))


def main():
    try:
        sys.stdout.reconfigure(encoding="utf-8")
    except Exception:
        pass
    batches, truth, K, (ex_a, ex_b, ex_c) = build_demo()
    uni, report = build_universe([ex_a, ex_b, ex_c])
    uni = {b: tuple(ops.values()) for b, ops in uni.items()}

    print("== 观测合并（鉴别重复补录 / 同名证物）==")
    for oid, label, kind in report["duplicates"]:
        print("  %s：%s（%s）—— 同一 (批次,证物)，去重" % (kind, oid, label))
    for name, oids in report["same_name"].items():
        print("  同名不同批次：%s -> %s —— 鉴别为不同证物" % (name, oids))
    print("  冲突：%s" % (report["conflicts"] or "无"))

    views = {ex.label: view_from_export(ex, uni, report["K"]) for ex in (ex_a, ex_b, ex_c)}
    feasible = {lb: solve(v) for lb, v in views.items()}
    for lb, hs in feasible.items():
        print("\n== 导出 %s：可行历史 %d 条 ==" % (lb, len(hs)))
        for h in hs:
            print("  %s" % dict(sorted(h.items())))

    print("\n== 双账核验：可行历史集合一致性 ==")
    for x, y in (("甲", "乙"), ("甲", "丙")):
        proof, sx, sy = difference_proof(views[x], views[y])
        if proof is None:
            print("  %s vs %s：一致（可行历史集合相同，%d 条）" % (x, y, len(sx)))
        else:
            print("  %s vs %s：不一致（|A|=%d, |B|=%d）" % (x, y, len(sx), len(sy)))
            print("    最短差异证明：钉住 %s" % proof.pins)
            print("    在【%s】可行、在【%s】不可行；复算核验：%s"
                  % (proof.feasible_in, proof.infeasible_in,
                     "通过" if proof.verify(views[proof.feasible_in],
                                            views[proof.infeasible_in]) else "失败"))

    print("\n== 各封存点必定可见的证物状态 ==")
    for lb, v in views.items():
        mv = must_visible(v, feasible[lb])
        print("  导出 %s：" % lb)
        for k in range(1, v.K + 1):
            print("    封存点 %d 必定可见：" % k)
            print("    " + _fmt_state(mv[k]).replace("\n", "\n    "))

    print("\n== 规模压测：实际需要复算的依赖数 ==")
    benchmark()


def benchmark(n_batches=40, n_free=16, K=6, seed=20261204):
    rnd = random.Random(seed)
    batches = {}
    for i in range(n_batches):
        b = "S%03d" % i
        batches[b] = (Op(b, "ITEM", "证物-%d" % i, "add", "payload-%d" % i, i),)
    truth = {b: rnd.randint(1, K) for b in batches}
    cum, seals = set(), {}
    for k in range(1, K + 1):
        for b, s in truth.items():
            if s == k:
                cum |= {o.oid for o in batches[b]}
        seals[k] = seal_signature(k, cum)
    free = set(rnd.sample(sorted(batches), n_free))
    pins = {b: s for b, s in truth.items() if b not in free}
    view = View("压测", batches, pins, seals, K)
    stats = Stats()
    res = solve(view, stats=stats)
    assert len(res) == 1 and res[0] == truth, "压测求解结果应唯一且等于真实历史"
    naive_candidates = K ** n_free
    print("  批次 %d 个，自由（待补录）批次 %d 个，封存点 %d 个"
          % (n_batches, n_free, K))
    print("  朴素枚举候选数 K^free = %d^%d = %d，每候选需重算全部 %d 条签章依赖"
          % (K, n_free, naive_candidates, K))
    print("  本求解器实际展开结点 %d 个，实际复算签章依赖 %d 次"
          % (stats.nodes, stats.sig_checks))


if __name__ == "__main__":
    main()
