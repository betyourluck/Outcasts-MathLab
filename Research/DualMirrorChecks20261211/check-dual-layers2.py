# 双対座標 (J,d) と鏡像 (a,u,s) の対応、および Type II の成功が頂点の成功になるまでの層の切り分け。契約の外の探索。
# 対応（紙）: Type II の証人 s | ap+u, s ≡ -1 (mod 4au), gcd(a,u)=1 に対して k = (s+1)/(4au), J = auk, d = u^2 k,
#   s' = (ap+u)/s, c = (s'+u)/a とおくと (4J-1)c = p+4d, d | J^2, x = (p+c)/4, d | x^2, c | d+x。
# Type I（この版で追加）: s | up+a, s ≡ -p (mod 4au) に対して k = (s+p)/(4au), J = auk, e = a^2 k, s' = (up+a)/s,
#   c = (p s' + a)/u とおくと (4J-p)c = p^2+4e, e | J^2, 4J-p = s。源は c < 3p, p ∤ c だけ数える。Type I の判定 e | x^2, c | e+px は assert。
# 層: (a) 予算 au <= B = ceil(log2 p) に証人がある / (b) (k/p) = +1（⇔ (c/p) = -1）
#     (c) c = sigma(q) q t^2 で q が素数（頂点の源） / (d) 根全敗の素数で、その q が F+（強制閉包、r <= T_q+2）に入る
import sys, json, importlib
from math import gcd, isqrt
from collections import Counter
from multiprocessing import Pool
sys.path.insert(0, "briefs"); m = importlib.import_module("check-p2-8-scan")
SP = [i for i, v in enumerate(m.sieve(40000)) if v]
PR = [q for q in SP if q > 2 and q < 20000]
def fac(n):
    f = []
    for q in SP:
        if q * q > n: break
        if n % q == 0:
            e = 0
            while n % q == 0: n //= q; e += 1
            f.append((q, e))
    if n > 1: f.append((n, 1))
    return f
def divs(n):
    D = [1]
    for q, e in fac(n): D = [d * q ** k for d in D for k in range(e + 1)]
    return D
PAIRS = {n: [(a, n // a) for a in range(1, n + 1) if n % a == 0 and gcd(a, n // a) == 1] for n in range(1, 40)}
def vertex_of(c):
    """c = sigma(q) q t^2 with q prime -> q, else None"""
    mm = 1
    for q, e in fac(c):
        if e % 2: mm *= q
    if mm % 3 == 0 and mm > 3:
        q = mm // 3
        if q % 4 == 1 and len(fac(q)) == 1 and fac(q)[0][1] == 1: return q
        return None
    if mm > 3 and mm % 4 == 3 and len(fac(mm)) == 1: return mm
    return None
def fplus(p, ell):
    h = (p - 1) // 2; nonres = [r for r in PR if r < p and pow(r, h, p) == p - 1]
    F = {ell}; front = [ell]
    while front:
        nxt = []
        for q in front:
            sg = 1 if q % 4 == 3 else 3; T = m.tmax(p, q, 3 * p)
            for r in nonres:
                if r > T + 2: break
                if r not in F and r != 3 and pow((-sg * q) % r, (r - 1) // 2, r) == r - 1: F.add(r); nxt.append(r)
        front = nxt
    return F
def work(arg):
    p, ell, rb = arg
    B = (p - 1).bit_length(); h = (p - 1) // 2
    na = nb = nc = 0; verts = {}; firstn = None; firstb = None; firstc = None
    for n in range(1, B + 1):
        for a, u in PAIRS[n]:
            N = a * p + u
            for s in divs(N):
                if s % (4 * n) != 4 * n - 1: continue
                k = (s + 1) // (4 * n); J = n * k; d = u * u * k; s2 = N // s
                assert (s2 + u) % a == 0
                c = (s2 + u) // a; x = (p + c) // 4
                assert (4 * J - 1) * c == p + 4 * d and J * J % d == 0 and c % 4 == 3 and x * x % d == 0 and (d + x) % c == 0, (p, a, u, s)
                na += 1
                if firstn is None: firstn = n
                sk = pow(k % p, h, p); sc = pow(c % p, h, p)
                assert k % p == 0 or c % p == 0 or (sk == 1) != (sc == 1), (p, a, u, s)
                if sk != 1: continue
                nb += 1
                if firstb is None: firstb = n
                q = vertex_of(c)
                if q is None: continue
                nc += 1
                if firstc is None: firstc = n
                if q not in verts or n < verts[q][0]: verts[q] = (n, a, u, k)
    v2 = dict(verts); n1a = n1r = n1b = n1c = 0; f1c = None; bad1 = 0
    for n in range(1, B + 1):
        for a, u in PAIRS[n]:
            N = u * p + a
            for s in divs(N):
                if s % (4 * n) != (-p) % (4 * n): continue
                k = (s + p) // (4 * n); J = n * k; e = a * a * k; s2 = N // s
                assert (p * s2 + a) % u == 0
                c = (p * s2 + a) // u
                assert (4 * J - p) * c == p * p + 4 * e and J * J % e == 0 and c % 4 == 3, (p, a, u, s)
                n1a += 1
                if c >= 3 * p or c % p == 0: continue
                x = (p + c) // 4
                if not (x * x % e == 0 and (e + p * x) % c == 0): bad1 += 1; continue
                n1r += 1
                if pow(c % p, h, p) == 1: continue
                n1b += 1
                q = vertex_of(c)
                if q is None: continue
                n1c += 1
                if f1c is None: f1c = n
                if q not in verts or n < verts[q][0]: verts[q] = (n, a, u, k)
    out = {"p": p, "ell": ell, "rb": rb, "B": B, "na": na, "nb": nb, "nc": nc, "fa": firstn, "fb": firstb, "fc": firstc,
           "root": ell in verts, "nv": len(verts), "nv2": len(v2), "n1a": n1a, "n1r": n1r, "n1b": n1b, "n1c": n1c, "f1c": f1c, "bad1": bad1}
    out["fboth"] = min(verts[q][0] for q in verts) if verts else None
    if rb:
        F = fplus(p, ell); hit = sorted((verts[q][0], q) for q in verts if q in F)
        out["inF"] = hit[0] if hit else None; out["minq"] = min(verts) if verts else None
    return out
if __name__ == "__main__":
    LIMIT = int(float(sys.argv[1]))
    rows0 = json.load(open("briefs/check-p2-17-scan-50000000.json"))
    args = [(r["p"], r["ell"], r["rb"]) for r in rows0 if r["p"] <= LIMIT]
    with Pool(10) as pool: rows = pool.map(work, args, chunksize=40)
    N = len(rows); print("hard primes <=", LIMIT, ":", N, "| root all-fail:", sum(r["rb"] for r in rows))
    print("witnesses in budget: total", sum(r["na"] for r in rows), "| (k/p)=+1:", sum(r["nb"] for r in rows), "| vertex-shaped:", sum(r["nc"] for r in rows))
    print("primes with layer (a) empty:", sum(r["na"] == 0 for r in rows), "| (b) empty:", sum(r["nb"] == 0 for r in rows), [r["p"] for r in rows if r["nb"] == 0][:12],
          "| (c) empty:", sum(r["nc"] == 0 for r in rows))
    for key, name in (("fa", "min au, any witness"), ("fb", "min au, (k/p)=+1"), ("fc", "min au, vertex-shaped")):
        v = [r[key] for r in rows if r[key] is not None]; print("  ", name, ": max", max(v), "hist", sorted(Counter(v).items())[:8], "...")
    print("(c) empty by thirds of range:", [sum(r["nc"] == 0 for r in rows[i * N // 3:(i + 1) * N // 3]) for i in range(3)], "of", N // 3)
    print("vertex count per prime: mean %.2f" % (sum(r["nv"] for r in rows) / N), "| root ell itself among them:", sum(r["root"] for r in rows))
    RB = [r for r in rows if r["rb"]]
    print("root all-fail primes:", len(RB), "| some budget vertex:", sum(r["nc"] > 0 for r in RB), "| some budget vertex in F+:", sum(r["inF"] is not None for r in RB))
    print("   root listed as budget vertex among root all-fail (must be 0):", sum(r["root"] for r in RB))
    v = [r["inF"][0] for r in RB if r["inF"]]; print("   min au of the F+ hit: max", max(v) if v else None, sorted(Counter(v).items()))
    print("   no F+ hit:", [r["p"] for r in RB if r["inF"] is None][:40])
    print("--- Type I ---")
    print("Type I witnesses in budget:", sum(r["n1a"] for r in rows), "| c<3p, p not dividing c, and Type I check passes:", sum(r["n1r"] for r in rows), "| check fails:", sum(r["bad1"] for r in rows),
          "| (c/p)=-1:", sum(r["n1b"] for r in rows), "| vertex-shaped:", sum(r["n1c"] for r in rows))
    print("layer (c) empty: Type II only", sum(r["nc"] == 0 for r in rows), "| Type I only", sum(r["n1c"] == 0 for r in rows), "| both types", sum(r["nv"] == 0 for r in rows), [r["p"] for r in rows if r["nv"] == 0][:60])
    v = [r["fboth"] for r in rows if r["fboth"]]; print("min au, vertex-shaped, both types: max", max((r["fboth"], r["p"], r["B"]) for r in rows if r["fboth"]), sorted(Counter(v).items())[:8])
    print("vertices per prime: Type II %.2f, both %.2f" % (sum(r["nv2"] for r in rows) / N, sum(r["nv"] for r in rows) / N), "| root among them:", sum(r["root"] for r in rows))
    print("root all-fail: both-type vertex exists", sum(r["nv"] > 0 for r in RB), "| none:", [r["p"] for r in RB if r["nv"] == 0])
    print("by fifths, (c) empty both types:", [sum(r["nv"] == 0 for r in rows[i * N // 5:(i + 1) * N // 5]) for i in range(5)])
    json.dump(rows, open("briefs/check-dual-layers-typeI-%d.json" % LIMIT, "w"))
