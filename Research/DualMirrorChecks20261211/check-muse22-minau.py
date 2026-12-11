# part 2 >>22 (ミュゼ) 案 3 の測定。契約の外の探索。
# 対象: p <= 5e7 のハード素数のうち、予算 au <= B = ceil(log2 p) の中に「c が頂点の源の形 sigma(q) q t^2」の証人がないもの
#   Type II だけで数えて空 = 145 個、両型で空 = 134 個（check-dual-layers2 の nc == 0 / nv == 0）。
# 測るもの: 予算を外して au = n を 1 から上げ、最初に頂点の源の形の証人が出る n（Type II、Type I、両型の小さいほう）。
#   定義は check-dual-layers2.py と同じ（(k/p)=+1 ⇔ (c/p)=-1、Type I は c < 3p・p ∤ c・判定 assert）。頂点は G_p のどの頂点でもよい（閉包に限らない）。
#   因数分解は sympy（a p + u が 1.6e9 を超えるので、40000 までの試し割りは使わない）。
import sys, json
from math import gcd
from collections import Counter
from multiprocessing import Pool
import sympy
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
def vertex_of(c):
    mm = 1
    for q, e in sympy.factorint(c).items():
        if e % 2: mm *= q
    if mm % 3 == 0 and mm > 3:
        q = mm // 3
        return q if (q % 4 == 1 and sympy.isprime(q)) else None
    return mm if (mm > 3 and mm % 4 == 3 and sympy.isprime(mm)) else None
def pairs(n): return [(a, n // a) for a in sympy.divisors(n) if gcd(a, n // a) == 1]
def first(p, typ, nmax):
    h = (p - 1) // 2
    for n in range(1, nmax + 1):
        best = None
        for a, u in pairs(n):
            if typ == 2:
                N = a * p + u
                for s in sympy.divisors(N):
                    if s % (4 * n) != 4 * n - 1: continue
                    k = (s + 1) // (4 * n); d = u * u * k; s2 = N // s
                    assert (s2 + u) % a == 0
                    c = (s2 + u) // a; x = (p + c) // 4
                    assert (4 * n * k - 1) * c == p + 4 * d and c % 4 == 3 and x * x % d == 0 and (d + x) % c == 0
                    if pow(c % p, h, p) != p - 1: continue
                    q = vertex_of(c)
                    if q is None: continue
                    assert pow(q, h, p) == p - 1
                    cand = (n, a, u, k, q, c)
                    if best is None or cand[4] < best[4]: best = cand
            else:
                N = u * p + a
                for s in sympy.divisors(N):
                    if s % (4 * n) != (-p) % (4 * n): continue
                    k = (s + p) // (4 * n); e = a * a * k; s2 = N // s
                    assert (p * s2 + a) % u == 0
                    c = (p * s2 + a) // u
                    assert (4 * n * k - p) * c == p * p + 4 * e and c % 4 == 3
                    if c >= 3 * p or c % p == 0: continue
                    x = (p + c) // 4
                    assert x * x % e == 0 and (e + p * x) % c == 0
                    if pow(c % p, h, p) != p - 1: continue
                    q = vertex_of(c)
                    if q is None: continue
                    assert pow(q, h, p) == p - 1
                    cand = (n, a, u, k, q, c)
                    if best is None or cand[4] < best[4]: best = cand
        if best: return best
    return None
def work(r):
    p = r["p"]; B = r["B"]
    assert B == (p - 1).bit_length()
    w2 = first(p, 2, NMAX) if r["nc"] == 0 else None
    # Type I: 両型の小さいほうを決めるには、Type II の値まで調べれば足りる（Type II が既に予算内なら不要）
    lim = (w2[0] if w2 else NMAX) if r["nc"] == 0 else 0
    w1 = first(p, 1, lim) if (r["nv"] == 0 and lim) else None
    return {"p": p, "ell": r["ell"], "rb": r["rb"], "B": B, "nc": r["nc"], "nv": r["nv"], "II": w2, "I_upto_II": w1}
def q(v, f): v = sorted(v); return v[min(len(v) - 1, int(f * len(v)))]
if __name__ == "__main__":
    rows0 = json.load(open("briefs/check-dual-layers-typeI-50000000.json"))
    sel = [r for r in rows0 if r["nc"] == 0]
    print("hard primes:", len(rows0), "| Type II layer (c) empty:", len(sel), "| both types empty:", sum(r["nv"] == 0 for r in sel),
          "| root all-fail among both-empty:", sum(r["nv"] == 0 and r["rb"] for r in sel), "| NMAX", NMAX)
    with Pool(10) as pool: rows = pool.map(work, sel, chunksize=1)
    json.dump(rows, open("briefs/check-muse22-minau.json", "w"))
    # sanity: 予算内には無いはず
    for r in rows:
        if r["II"]: assert r["II"][0] > r["B"], r
        if r["I_upto_II"]: assert r["I_upto_II"][0] > r["B"], r
    def report(name, R, key):
        v = [(key(r), r) for r in R]; miss = [r["p"] for x, r in v if x is None]; v = [(x, r) for x, r in v if x is not None]
        au = [x for x, r in v]; ra = [x / r["B"] for x, r in v]; ex = [x - r["B"] for x, r in v]
        print("\n==", name, ": n =", len(R), "| not found up to NMAX:", miss)
        print("  min au: min", min(au), "median", q(au, .5), "90%", q(au, .9), "max", max(au))
        print("  au/B  : min %.2f median %.2f 90%% %.2f max %.2f" % (min(ra), q(ra, .5), q(ra, .9), max(ra)))
        print("  au-B  : hist(<=10)", sorted(Counter(e for e in ex if e <= 10).items()), "| >10:", sum(e > 10 for e in ex))
        for lab, lo, hi in (("<=2B", 0, 2), ("2B..4B", 2, 4), ("4B..8B", 4, 8), ("8B..16B", 8, 16), (">16B", 16, 1e9)):
            print("   ", lab, sum(lo < x <= hi for x in ra), end=" |")
        print()
        N = len(v); vs = sorted(v, key=lambda t: t[1]["p"])
        print("  by thirds of p (median au/B):", ["%.2f" % q([x / r["B"] for x, r in vs[i * N // 3:(i + 1) * N // 3]], .5) for i in range(3)],
              "| max au/B by thirds:", ["%.2f" % max(x / r["B"] for x, r in vs[i * N // 3:(i + 1) * N // 3]) for i in range(3)])
        top = sorted(v, key=lambda t: -t[0] / t[1]["B"])[:8]
        print("  largest au/B:", [(r["p"], x, r["B"]) for x, r in top])
    both = lambda r: min(w[0] for w in (r["II"], r["I_upto_II"]) if w) if (r["II"] or r["I_upto_II"]) else None
    report("Type II only, Type-II-empty primes (145)", rows, lambda r: r["II"][0] if r["II"] else None)
    R134 = [r for r in rows if r["nv"] == 0]
    report("both types, both-empty primes (134)", R134, both)
    print("  which type gives the minimum (134): II", sum(1 for r in R134 if r["II"] and (not r["I_upto_II"] or r["II"][0] <= r["I_upto_II"][0])),
          "| I strictly smaller", sum(1 for r in R134 if r["I_upto_II"] and r["II"] and r["I_upto_II"][0] < r["II"][0]))
    R20 = [r for r in R134 if r["rb"]]
    report("both types, root all-fail and both-empty (20)", R20, both)
    print("\n20 root all-fail primes: (p, B, min au any vertex, type, a, u, q)")
    for r in sorted(R20, key=lambda r: r["p"]):
        w2, w1 = r["II"], r["I_upto_II"]; w, t = (w1, "I") if (w1 and (not w2 or w1[0] < w2[0])) else (w2, "II")
        print("  ", r["p"], r["B"], w[0] if w else None, t, w[1:5] if w else None)
    # 根全敗 7,209 個のうち「最初の深さの成功の最小 au が予算を超える」1,403 個について: どの頂点でもよければ予算内に源の形の証人があるか
    try:
        rb = json.load(open("briefs/check-dual-rball.json")); L2 = {r["p"]: r for r in rows0}
        mau = lambda r: min(w[0] for w in (r["II"], r["I"]) if w)
        over = [r for r in rb if mau(r) > L2[r["p"]]["B"]]
        print("\nroot all-fail primes in check-dual-rball.json:", len(rb))
        hit = [r for r in over if L2[r["p"]]["nv"] > 0]
        fb = [L2[r["p"]]["fboth"] / L2[r["p"]]["B"] for r in hit]
        print("  any-vertex min au / B for those with a budget witness: median %.2f 90%% %.2f max %.2f" % (q(fb, .5), q(fb, .9), max(fb)))
        print("\nroot all-fail with first-depth min au > B:", len(over), "| of these, some vertex-shaped witness within budget (any vertex, both types):",
              sum(L2[r["p"]]["nv"] > 0 for r in over), "| none:", sum(L2[r["p"]]["nv"] == 0 for r in over))
    except Exception as ex: print("\n(check-dual-rball.json の読み込みは省略:", repr(ex), ")")
