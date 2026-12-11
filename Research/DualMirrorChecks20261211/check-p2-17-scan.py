# 次スレ >>17（境界測量士、PR #4 a9621dc、Research/Part2MetaTrunk20261208/）の数値の確認。
# 契約の外の手早い確認（結果を読んだあと）。実装は自分の走査モジュール check-p2-8-scan（別実装）を使う。
# 相手の verify_20261208.py は読んだが、ここでは呼ばない。
# 項目:
#  A. 全ハード素数で、ある頂点 q の倍率 1（c = sigma(q) q）が Type II で成功するか（最小の q を記録）、11c <= p+36 か
#  B. 根 ell の全源: 両型で全敗 / Type II で全敗 の数（Type II は c < 3p の全源を見る。上限で打ち切らない）
#  C. F_loc(T_q + delta): 辺 q -> r を「r 非剰余、r <= T_q + delta、奇数 t0 < r, t0 <= T_q で r | p + sigma q t0^2」で作る閉包。
#     両型（根全敗の素数、delta = 2, 26）と Type II だけ（根が Type II で全敗の素数、delta = 26）で、成功頂点に届かない p
#  D. F+（r <= T_q + 2、指標だけ）と自動約数: g = gcd(x, 5040)、d | g^2 で c | p + 4d か c | p^2 + 4d。S7・S19。
#     F+ は r < 400 で切る版（相手の実装）と切らない版の両方
#  E. Lean の定理 22・23 の仮定を満たす p の数（しきい値は Lean の命題文から写す。相手のスクリプトの値とは 3 か所違う）
import sys, importlib, json
from math import gcd
from collections import Counter
sys.path.insert(0, "briefs"); m = importlib.import_module("check-p2-8-scan")
from multiprocessing import Pool
PR = [i for i, v in enumerate(m.sieve(20000)) if v and i > 2]
S7 = {11, 19, 23, 31, 47, 59, 71}
S19 = {11, 19, 23, 31, 47, 59, 71, 79, 83, 103, 107, 127, 131, 139, 151, 167, 179, 191}
_SQ = {}
def oddroot(r, a):
    """odd t in [1, r-1] with t^2 = a mod r, or None"""
    tb = _SQ.get(r)
    if tb is None:
        tb = {}
        for s in range(1, (r + 1) // 2): tb[s * s % r] = s
        _SQ[r] = tb
    s = tb.get(a % r)
    if s is None: return None
    return s if s % 2 else r - s
def divs_sq(g):
    D = {1}
    for q, e in m.factor(g):
        D = {d * q ** k for d in D for k in range(2 * e + 1)}
    return D
DSQ = {g: divs_sq(g) for g in [d for d in range(1, 5041) if 5040 % d == 0]}
def auto(p, b):
    c = b if b % 4 == 3 else 3 * b
    if c >= p: return False
    g = gcd((p + c) // 4, 5040)
    return any((p + 4 * d) % c == 0 or (p * p + 4 * d) % c == 0 for d in DSQ[g])
def work(p):
    h = (p - 1) // 2; L = 3 * p
    nonres = [r for r in PR if r < p and pow(r, h, p) == p - 1]
    ell = nonres[0]
    # A
    first = None
    for q in nonres:
        c = q if q % 4 == 3 else 3 * q
        if 3 * c > p + 4: break
        if m.source(p, q, 1)[0]: first = (q, c); break
    # B
    cache = {}
    def succ(q, t2only):
        k = (q, t2only)
        if k not in cache:
            ok = False
            for t in range(1, m.tmax(p, q, L) + 1, 2):
                t2, t1, _ = m.source(p, q, t)
                if t2 or (t1 and not t2only): ok = True; break
            cache[k] = ok
        return cache[k]
    rb = not succ(ell, False); r2 = not succ(ell, True)
    out = {"p": p, "ell": ell, "first": first, "rb": rb, "r2": r2}
    # C
    def floc(delta, t2only):
        F = {ell}; front = [ell]
        while front:
            nxt = []
            for q in front:
                if q != ell and succ(q, t2only): return True
                sg = 1 if q % 4 == 3 else 3; A = sg * q; T = m.tmax(p, q, L)
                for r in nonres:
                    if r > T + delta: break
                    if r in F or A % r == 0: continue
                    t0 = oddroot(r, -p * pow(A, -1, r))
                    if t0 is not None and t0 <= T: F.add(r); nxt.append(r)
            front = nxt
        return False
    if rb:
        out["loc2"] = floc(2, False); out["loc26"] = floc(26, False)
        # D
        for cap in (400, None):
            F = {ell}; front = [ell]
            while front:
                nxt = []
                for q in front:
                    sg = 1 if q % 4 == 3 else 3; T = m.tmax(p, q, L)
                    for r in nonres:
                        if r > T + 2 or (cap and r >= cap): break
                        if r not in F and r != 3 and pow((-sg * q) % r, (r - 1) // 2, r) == r - 1: F.add(r); nxt.append(r)
                front = nxt
            tag = "cap" if cap else "all"
            out["s7" + tag] = any(b in S7 and auto(p, b) for b in F)
            out["s19" + tag] = any(b in S19 and auto(p, b) for b in F)
            if not cap:
                hit = sorted(b for b in F if auto(p, b))
                for b in hit: assert succ(b, False), (p, b)
                out["anyall"] = bool(hit)
    if r2: out["loc26_t2"] = floc(26, True)
    return out
if __name__ == "__main__":
    LIMIT = int(sys.argv[1]) if len(sys.argv) > 1 else 50_000_000
    sv = m.sieve(LIMIT)
    hard = sorted(p for r in m.HARD for p in range(r, LIMIT + 1, 840) if sv[p]); del sv
    with Pool(10) as pool: rows = pool.map(work, hard, chunksize=50)
    print("LIMIT", LIMIT, "hard primes", len(hard))
    nf = [r["p"] for r in rows if r["first"] is None]
    print("A. t=1 Type II at some vertex:", len(hard) - len(nf), "/", len(hard), "none:", nf[:10])
    viol = [(r["p"], r["first"]) for r in rows if r["first"] and 11 * r["first"][1] > r["p"] + 36]
    viol19 = [(r["p"], r["first"]) for r in rows if r["first"] and r["p"] % 11 not in (7, 8, 10) and 19 * r["first"][1] > r["p"] + 100]
    print("   11c<=p+36 violations (first hit):", len(viol), "| 19c<=p+100 violations outside mod 11 in {7,8,10}:", len(viol19))
    print("   max c/p of first hit:", max((r["first"][1] / r["p"], r["p"], r["first"]) for r in rows if r["first"]))
    print("   vertex of first hit (top):", Counter(r["first"][0] for r in rows if r["first"]).most_common(8))
    RB = [r for r in rows if r["rb"]]; R2 = [r for r in rows if r["r2"]]
    print("B. root all-fail both:", len(RB), "| Type II only:", len(R2))
    print("   ell distribution:", sorted(Counter(r["ell"] for r in RB).items(), key=lambda kv: -kv[1]))
    print("C. F_loc(T+2) both exceptions:", [r["p"] for r in RB if not r["loc2"]])
    print("   F_loc(T+26) both exceptions:", [r["p"] for r in RB if not r["loc26"]], "/", len(RB))
    print("   F_loc(T+26) Type II exceptions:", [r["p"] for r in R2 if not r["loc26_t2"]][:20], "/", len(R2))
    for tag in ("cap", "all"):
        print("D. F+ (%s): S7 %d  S19 %d / %d" % (tag, sum(r["s7" + tag] for r in RB), sum(r["s19" + tag] for r in RB), len(RB)))
    print("   any vertex of F+ (no cap) with automatic divisor:", sum(r["anyall"] for r in RB))
    nq = lambda p, r: p > r and pow(p % r, (r - 1) // 2, r) == r - 1
    def lean(p, ell, th):
        a, b, c = th
        if not nq(p, 23): return False
        if not (p % 16 == 9 or p % 23 not in (5, 14) or (p % 9 == 4 and p % 23 == 14)): return False
        if ell == 17:
            return (p >= 34426 and nq(p, 47)) or (p >= 55234 and nq(p, 59)) or (p >= a and nq(p, 37) and nq(p, 31)) or (p >= b and nq(p, 53) and nq(p, 47))
        return ((ell == 23 and p >= 24) or (ell == 13 and p >= 5734) or (ell == 29 and p >= 12790) or (ell == 31 and p >= 4558)
                or (ell == 41 and p >= 18082) or (ell == 47 and p >= 6910) or (ell == 59 and p >= 8674)
                or (ell == 11 and ((p >= 12790 and nq(p, 29)) or (p >= 18082 and nq(p, 41))))
                or (ell == 19 and ((p >= 5327 and nq(p, 31)) or (p >= 18082 and nq(p, 41)) or (p >= c and nq(p, 59)))))
    for name, th in (("Lean statement", (31118, 107326, 20578)), ("verify script", (31094, 107254, 20650))):
        hits = [r for r in RB if lean(r["p"], r["ell"], th)]
        print("E. thresholds of %s: %d / %d, ell=17: %d" % (name, len(hits), len(RB), sum(1 for r in hits if r["ell"] == 17)))
    json.dump(rows, open("briefs/check-p2-17-scan-%d.json" % LIMIT, "w"))
