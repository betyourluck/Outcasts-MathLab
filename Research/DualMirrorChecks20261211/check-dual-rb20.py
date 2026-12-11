# 根全敗かつ層 (c) が空（予算内の鏡像の証人が頂点の源に落ちない）20 素数で、グラフの成功の内訳を見る。契約の外の探索。
# 根 ell から BFS（全敗の頂点の全源の非剰余素因数が子）。初めて成功頂点が出る深さで止め、その深さの成功を全部列挙。
# 各成功 (q, t, 型, d) を鏡像に直す: Type II: J = (d+x)/c, g = gcd(J,d), a = J/g, u = d/g, k = g/u
#                                   Type I : J = (d+px)/c, g = gcd(J,d), a = d/g, u = J/g, k = g/a    -> 必要な予算 au
import sys, json, importlib
from math import gcd
sys.path.insert(0, "briefs"); L = importlib.import_module("check-dual-layers2")
def sources(p, q):
    sg = 1 if q % 4 == 3 else 3; t = 1
    while sg * q * t * t < 3 * p:
        c = sg * q * t * t
        if c % p: yield t, c, (p + c) // 4
        t += 2
def analyse(p, ell):
    h = (p - 1) // 2; B = (p - 1).bit_length()
    seen = {ell}; front = [ell]; depth = 0
    while front:
        succ = []; nxt = []
        for q in front:
            ws = []; kids = set()
            for t, c, x in sources(p, q):
                f = L.fac(x); D = [1]
                for r, e in f: D = [d * r ** k for d in D for k in range(2 * e + 1)]
                for d in D:
                    if (d + x) % c == 0:
                        J = (d + x) // c; g = gcd(J, d); a, u = J // g, d // g
                        assert g % u == 0 and gcd(a, u) == 1 and (a * p + u) % (4 * J - 1) == 0
                        ws.append((a * u, "II", t, d, a, u, g // u))
                    if (d + p * x) % c == 0:
                        J = (d + p * x) // c; g = gcd(J, d); a, u = d // g, J // g
                        assert g % a == 0 and gcd(a, u) == 1 and (u * p + a) % (4 * J - p) == 0
                        ws.append((a * u, "I", t, d, a, u, g // a))
                for r, e in f:
                    if r > 2 and r < p and pow(r, h, p) == p - 1: kids.add(r)
            if ws: succ.append((q, sorted(ws)))
            else: nxt += [r for r in kids if r not in seen]; seen |= kids
        if succ: return depth, len(front), succ, B
        front = sorted(set(nxt)); depth += 1
    return None
if __name__ == "__main__":
    rows = json.load(open("briefs/check-dual-layers-typeI-50000000.json"))
    T = [(r["p"], r["ell"]) for r in rows if r["rb"] and r["nv"] == 0]
    print(len(T), "primes"); summ = []
    for p, ell in T:
        depth, nfront, succ, B = analyse(p, ell)
        allw = [(w, q) for q, ws in succ for w in ws]
        b2 = min((w for w, q in allw if w[1] == "II"), default=None); b1 = min((w for w, q in allw if w[1] == "I"), default=None)
        best = min(allw)
        print("p=%d ell=%d B=%d depth=%d layer=%d success vertices=%d (II at %d, I at %d)" % (p, ell, B, depth, nfront, len(succ),
              sum(any(w[1] == "II" for w in ws) for q, ws in succ), sum(any(w[1] == "I" for w in ws) for q, ws in succ)))
        print("    min au overall: au=%d type %s q=%d t=%d d=%d (a,u,k)=(%d,%d,%d) | min au Type II: %s | min au Type I: %s" % (
              best[0][0], best[0][1], best[1], best[0][2], best[0][3], best[0][4], best[0][5], best[0][6], b2[0] if b2 else None, b1[0] if b1 else None))
        summ.append((p, B, depth, best[0][0], best[0][1], b2[0] if b2 else None, b1[0] if b1 else None, len(succ)))
    print("summary: depth", sorted(__import__("collections").Counter(s[2] for s in summ).items()), "| type of min:", sorted(__import__("collections").Counter(s[4] for s in summ).items()))
    print("  primes with a Type II success at first depth:", sum(s[5] is not None for s in summ), "| min Type II au / B:", [(s[0], s[5], s[1]) for s in summ if s[5] is not None])
    print("  primes with only Type I at first depth:", [(s[0], s[6], s[1]) for s in summ if s[5] is None])
    print("  any success within budget (must be none):", [s[0] for s in summ if s[3] <= s[1]])
