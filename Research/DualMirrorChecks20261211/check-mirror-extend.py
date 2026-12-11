# 鏡像予算（次スレ >>4 の H_mirror_log）の走査を 5e7 の先へ広げる。契約の外の探索。
# 量: ハード素数 p（p mod 840 in {1,121,169,289,361,529}）について、互いに素な (a,u) の積 n = au の最小値
#   Type I : d | up+a, d ≡ -p (mod 4n)      Type II: d | ap+u, d ≡ -1 (mod 4n)
# m1, m2 と either = min(m1, m2) を記録。上限は B = ceil(log2 p)。上限内に無ければ None。
# 定義は briefs/check-p2-4-quick.py の mirror_min と同じ（自己検査: p <= 5e7 で最大 14・14・11 を再現すること）。
import sys, json, time
from math import gcd, isqrt
from multiprocessing import Pool
HARD = (1, 121, 169, 289, 361, 529)
def small_primes(n):
    s = bytearray([1]) * (n + 1); s[0:2] = b"\x00\x00"
    for i in range(2, isqrt(n) + 1):
        if s[i]: s[i * i::i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(n + 1) if s[i]]
SP = small_primes(700000)          # 平方 4.9e11 まで試し割りで完全分解
def is_prime(n):                    # n < 3.4e14 で決定的
    for q in (2, 3, 5, 7, 11, 13, 17):
        if n % q == 0: return n == q
    d = n - 1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True
def divisors(n):
    assert n < 4.9e11
    D = [1]
    for q in SP:
        if q * q > n: break
        if n % q == 0:
            e = 0
            while n % q == 0: n //= q; e += 1
            D = [d * q ** k for d in D for k in range(e + 1)]
    if n > 1: D = D + [d * n for d in D]
    return D
PAIRS = {n: [(a, n // a) for a in range(1, n + 1) if n % a == 0 and gcd(a, n // a) == 1] for n in range(1, 64)}
def mirror_min(p):
    B = (p - 1).bit_length(); m1 = m2 = None
    for n in range(1, B + 1):
        m = 4 * n
        for a, u in PAIRS[n]:
            if m1 is None:
                r = (-p) % m
                if any(d % m == r for d in divisors(u * p + a)): m1 = n
            if m2 is None:
                if any(d % m == m - 1 for d in divisors(a * p + u)): m2 = n
        if m1 is not None and m2 is not None: break
    return m1, m2
def chunk(args):
    lo, hi = args; out = {}; cnt = 0; top = []
    k0 = lo // 840
    for k in range(k0, hi // 840 + 1):
        for r in HARD:
            p = 840 * k + r
            if p < 2 or p <= lo or p > hi or not is_prime(p): continue
            cnt += 1
            m1, m2 = mirror_min(p)
            e = min(x for x in (m1, m2, 10 ** 9) if x is not None)
            key = (m1, m2); out[key] = out.get(key, 0) + 1
            if e >= 9 or (m1 or 99) >= 13 or (m2 or 99) >= 13: top.append((p, m1, m2))
    return cnt, out, top
if __name__ == "__main__":
    LO, HI = int(float(sys.argv[1])), int(float(sys.argv[2])); t0 = time.time()
    step = 2_000_000
    jobs = [(a, min(a + step, HI)) for a in range(LO, HI, step)]
    cnt = 0; hist = {}; top = []
    with Pool(10) as pool:
        for c, o, t in pool.imap_unordered(chunk, jobs):
            cnt += c; top += t
            for k, v in o.items(): hist[k] = hist.get(k, 0) + v
    top.sort()
    N = lambda x: 10 ** 9 if x is None else x
    print("range (%d, %d] hard primes %d  seconds %.0f" % (LO, HI, cnt, time.time() - t0))
    print("none within B: TypeI", sum(v for (a, b), v in hist.items() if a is None), "TypeII", sum(v for (a, b), v in hist.items() if b is None),
          "both", sum(v for (a, b), v in hist.items() if a is None and b is None))
    print("max m1", max(a for (a, b) in hist if a is not None), "max m2", max(b for (a, b) in hist if b is not None),
          "max either", max(min(N(a), N(b)) for (a, b) in hist))
    eh = {}
    for (a, b), v in hist.items(): eh[min(N(a), N(b))] = eh.get(min(N(a), N(b)), 0) + v
    print("either histogram:", sorted(eh.items()))
    print("p with either >= 9:", [(p, a, b) for p, a, b in top if min(N(a), N(b)) >= 9])
    print("p with m1 >= 13 or m2 >= 13:", [(p, a, b) for p, a, b in top if N(a) >= 13 or N(b) >= 13][:60])
    json.dump({"lo": LO, "hi": HI, "count": cnt, "hist": [[a, b, v] for (a, b), v in hist.items()], "top": top}, open("briefs/check-mirror-extend-%d-%d.json" % (LO, HI), "w"))
