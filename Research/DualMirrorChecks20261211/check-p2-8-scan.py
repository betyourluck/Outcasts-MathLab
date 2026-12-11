# 次スレ >>8（ShelfKeeperOpus）の確認。契約の外の手早い確認、別実装。
# G_p: 頂点 = 非剰余の素数 q<p、源 c = sigma(q) q t^2 (t 奇数) < L、x=(p+c)/4、
# 成功 = d | x^2 で d ≡ -x (Type II) か d ≡ -px (Type I) mod c、辺 = 失敗源の x の非剰余素因数。
# L = 3p, 2p, p のそれぞれで、根 ell から最初の成功頂点までの辺数を出す（-1 = 閉包を尽くして成功なし）。
import sys, time, json
from math import isqrt
from multiprocessing import Pool

HARD = (1, 121, 169, 289, 361, 529)

def sieve(n):
    s = bytearray([1]) * (n + 1); s[0:2] = b"\x00\x00"
    for i in range(2, isqrt(n) + 1):
        if s[i]: s[i*i::i] = bytearray(len(range(i*i, n+1, i)))
    return s

SMALL = [i for i, v in enumerate(sieve(9000)) if v]   # x < p <= 5e7 < 9000^2

def factor(n):
    f = []
    for q in SMALL:
        if q * q > n: break
        if n % q == 0:
            e = 0
            while n % q == 0: n //= q; e += 1
            f.append((q, e))
    if n > 1: f.append((n, 1))
    return f

def source(p, q, t):
    """returns (typeII, typeI, nonresidue prime factors of x)"""
    sg = 1 if q % 4 == 3 else 3
    c = sg * q * t * t
    x = (p + c) // 4
    fx = factor(x)
    S = {1}
    for r, e in fx:
        pw = [pow(r, k, c) for k in range(2 * e + 1)]
        S = {s * w % c for s in S for w in pw}
    t2 = (-x) % c in S
    t1 = (-p * x) % c in S
    return t2, t1, fx

def tmax(p, q, L):
    sg = 1 if q % 4 == 3 else 3
    # largest odd t with sg*q*t^2 < L
    m = isqrt((L - 1) // (sg * q))
    if m % 2 == 0: m -= 1
    return m

def work(p):
    h = (p - 1) // 2
    ell = next(q for q in SMALL if q > 2 and pow(q, h, p) == p - 1)
    cache = {}
    def src(q, t):
        k = (q, t)
        if k not in cache:
            t2, t1, fx = source(p, q, t)
            ch = None
            if not (t2 or t1):
                ch = [r for r, _ in fx if r > 2 and pow(r, h, p) == p - 1]
            cache[k] = (t2 or t1, ch)
        return cache[k]
    out = []
    for L in (3 * p, 2 * p, p):
        seen = {ell}; front = [ell]; depth = 0; res = -1
        while front:
            ok = False
            for q in front:                       # t=1 を先に
                if tmax(p, q, L) >= 1 and src(q, 1)[0]: ok = True; break
            if not ok:
                for q in front:
                    for t in range(3, tmax(p, q, L) + 1, 2):
                        if src(q, t)[0]: ok = True; break
                    if ok: break
            if ok: res = depth; break
            nxt = []
            for q in front:
                for t in range(1, tmax(p, q, L) + 1, 2):
                    for r in src(q, t)[1]:
                        if r not in seen: seen.add(r); nxt.append(r)
            front = nxt; depth += 1
        out.append(res)
    # 根の最小の成功 c（3p 未満）
    rc = None
    for t in range(1, tmax(p, ell, 3 * p) + 1, 2):
        if src(ell, t)[0]:
            rc = (1 if ell % 4 == 3 else 3) * ell * t * t; break
    return p, ell, out, rc

if __name__ == "__main__":
    LIMIT = int(sys.argv[1]) if len(sys.argv) > 1 else 50_000_000
    t0 = time.time()
    sv = sieve(LIMIT)
    hard = sorted(p for r in HARD for p in range(r, LIMIT + 1, 840) if sv[p])
    del sv
    print("hard primes", len(hard), flush=True)
    with Pool(10) as pool:
        res = pool.map(work, hard, chunksize=200)
    for i, name in enumerate(("c<3p", "c<2p", "c<p")):
        from collections import Counter
        cnt = Counter(r[2][i] for r in res)
        print(name, dict(sorted(cnt.items())), "depth>=2:", [r[0] for r in res if r[2][i] >= 2 or r[2][i] < 0])
    print("root success only with p<=c<2p:", [(r[0], r[1], r[3]) for r in res if r[3] is not None and r[0] <= r[3] < 2 * r[0]])
    print("root success only with 2p<=c<3p:", [(r[0], r[1], r[3]) for r in res if r[3] is not None and r[3] >= 2 * r[0]])
    json.dump(res, open("briefs/check-p2-8-scan-%d.json" % LIMIT, "w"))
    print("sec", round(time.time() - t0, 1))
