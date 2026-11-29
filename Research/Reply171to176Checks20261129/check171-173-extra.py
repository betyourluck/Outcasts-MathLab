# -*- coding: utf-8 -*-
"""Contract-free, 2026-11-29.  Data around >>171, >>172, >>173.
A. How far the fixed-divisor cover of >>171 reaches: for b = 3 (mod 4), b < 400, the divisor F_b of X_b = (p+b)/4 forced by
   p = 9 (mod 32), p = 1 (mod 3), p = 4 (mod 5), p = 2 (mod 13), and the share of the non-residue classes mod b covered
   by a factor pair (k u | F_b) or by a Type I witness X s/t (s, t | F_b).
B. The 271 primes of the 273 failing pairs below 2*10^10: which are settled by 23, by 31, by 19 -> 71 (>>169, >>171);
   and the proposition of >>171: a window vertex b = 3 (mod 4) with a factor pair, reached by one edge from 13 or from 19.
C. The examples of >>173 inside the graph: window vertices whose multiplier-1 source succeeds, and their distance from the root.
D. Hard primes below 2*10^5 for which no first denominator X has a prime r | X with c | 4r+1 or c | X+r (the property of 118801 in >>173)."""
import sys, json, time, math
import sympy
sys.stdout.reconfigure(encoding='utf-8')
t0 = time.time()
HARD = {1, 121, 169, 289, 361, 529}
def A(q): return q if q % 4 == 3 else 3 * q
def nr(q, p): return pow(q, (p - 1) // 2, p) == p - 1
def J(a, n):
    a %= n; r = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5): r = -r
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3: r = -r
        a %= n
    return r if n == 1 else 0
def icbrt(n):
    r = int(round(n ** (1 / 3)))
    while (r + 1) ** 3 <= n: r += 1
    while r ** 3 > n: r -= 1
    return r
def source(p, c):
    x = (p + c) // 4; inv4 = pow(4, -1, c)
    tI = (-inv4) % c; tII = (-p * inv4) % c
    ds = [1]
    for r, e in sympy.factorint(x).items():
        pw = [1]; rc = r % c
        for _ in range(2 * e): pw.append(pw[-1] * rc % c)
        ds = [a * b % c for a in ds for b in pw]
    s = set(ds)
    return tI in s, tII in s
SQF = [1, 2, 3, 5, 6, 7, 10, 11, 13]
K8 = [1, 2, 3, 5, 6, 7, 10, 11]
def pairs_k(p, b, ks):
    x = (p + b) // 4; out = []; f = sympy.factorint(x)
    for k in ks:
        if x % k: continue
        y = x // k; g = dict(f)
        for r, e in sympy.factorint(k).items(): g[r] -= e
        divs = [1]
        for r, e in g.items():
            if e: divs = [a * r**i for a in divs for i in range(e + 1)]
        for u in sorted(divs):
            if u * u > y: break
            if (u + y // u) % b == 0: out.append((k, u, y // u))
    return out
PR = list(sympy.primerange(5, 6000))

print('--- A. the fixed-divisor cover of >>171 for other b')
def Fb(b):
    s = 9 + b; v = 0
    while s % 2 == 0 and v < 5: s //= 2; v += 1
    F = 2 ** max(v - 2, 0)
    if (1 + b) % 3 == 0: F *= 3
    if (4 + b) % 5 == 0: F *= 5
    if (2 + b) % 13 == 0: F *= 13
    return F
full = []; rowsA = []
for b in sympy.primerange(19, 400):
    if b % 4 != 3: continue
    F = Fb(b); non = {a for a in range(1, b) if J(a, b) == -1}; dvs = sympy.divisors(F)
    pr = {(-4 * k * u * u) % b for k in SQF for u in dvs if F % (k * u) == 0}
    t1 = {(-t * pow(s, -1, b)) % b for s in dvs for t in dvs}
    cov = len(non & (pr | t1)); rowsA.append((b, F, cov, len(non), J(-39, b)))
    if cov == len(non): full.append(b)
print('   b, F_b, covered / non-residue classes, (-39/b):')
print('   ' + '; '.join('%d: F=%d %d/%d (%+d)' % r for r in rowsA))
print('   fully covered b < 400: %s' % full)
print('--- B. the 271 primes of the failing pairs')
D = json.load(open('check160-scan-20000000000.json', encoding='utf-8'))
rows = [(r['p'], r['q']) for r in D['rows']]; P = sorted({p for p, q in rows})
n23 = n31 = n1971 = nun = 0; rest = []
for p in P:
    a = nr(23, p); b = nr(31, p) and p >= 31**3; c = nr(19, p) and nr(71, p) and p >= 71**3
    n23 += a; n31 += b; n1971 += c
    if a or b or c: nun += 1
    else: rest.append(p)
print('   primes %d; 23 a non-residue: %d; 31 a non-residue (p >= 31^3): %d; 19 and 71 non-residues (p >= 71^3): %d; at least one of the three: %d; none: %d' % (len(P), n23, n31, n1971, nun, len(rest)))
cnt = {}; worst = []; hyp = []
for p in P:
    lim = icbrt(p); W = [b for b in PR if b <= lim and nr(b, p)]
    from13 = {b for b in W if b != 13 and J(-39, b) == -1}
    from19 = {b for b in W if b != 19 and J(-19, b) == -1} if (19 in W) else set()
    T = [b for b in W if b > 13 and b % 4 == 3 and pairs_k(p, b, K8)]
    d13 = [b for b in T if b in from13]; d19 = [b for b in T if b in from19]
    key = ('13' if d13 else '') + ('+19' if d19 else '') or 'neither'
    cnt[key] = cnt.get(key, 0) + 1
    if not d13: worst.append((p, 19 in W, d19[:3], T[:4]))
    X19 = (p + 19) // 4
    if p % 19 == 8 and not nr(23, p) and not nr(31, p) and not nr(71, p) and sympy.isprime(X19): hyp.append(p)
print('   a window vertex b = 3 (mod 4) with a factor pair (eight k), one edge from 13 / from 19: %s' % sorted(cnt.items()))
print('   primes with none one edge from 13: %s' % worst)
print('   primes meeting the hypotheses of the last branch of >>171 (p = 8 mod 19, 23, 31, 71 residues, X_19 prime): %s' % hyp)
print('   %.0f s' % (time.time() - t0), flush=True)
print('--- C. the examples of >>173 (and >>172) inside the graph')
def graph_view(p, cap=None):
    lim = icbrt(p) if cap is None else min(cap, icbrt(p))
    W = [b for b in PR if b <= lim and nr(b, p)]; root = W[0]
    succ = []
    for b in W:
        if 3 * A(b) < p:
            i, ii = source(p, A(b))
            if i or ii: succ.append((b, 'I' if i else 'II'))
    direct = {b for b in W if b != root and J(-A(root), b) == -1}
    out = []
    for b, ty in succ:
        if b == root: dd = 0
        elif b in direct: dd = 1
        elif any(c != b and J(-A(c), b) == -1 for c in direct): dd = 2
        else: dd = None
        out.append((b, ty, dd))
    return root, len(W), out
for p in (12794334001, 945697201, 2274190013929, 167235119209, 38879336329):
    root, nW, out = graph_view(p, cap=3000)
    near = sorted([o for o in out if o[2] is not None], key=lambda o: (o[2], o[0]))
    print('   p=%d: root %d, window vertices (<= 3000) %d, with a successful multiplier-1 source %d; nearest (vertex, type, edges from the root): %s' % (p, root, nW, len(out), near[:4]))
p = 118801; root, nW, out = graph_view(p)
print('   p=118801: root %d, window vertices %d, successful multiplier-1 sources: %s' % (root, nW, out))
print('   %.0f s' % (time.time() - t0), flush=True)
print('--- D. primes with no single-prime witness')
LIM = 2 * 10**5
spf = list(range(LIM + 1))
for i in range(2, int(LIM ** 0.5) + 1):
    if spf[i] == i:
        for j in range(i * i, LIM + 1, i):
            if spf[j] == j: spf[j] = i
def pfs(n):
    out = []
    while n > 1:
        r = spf[n]; out.append(r)
        while n % r == 0: n //= r
    return out
none = []; nh = 0
for p in sympy.primerange(1000, LIM):
    if p % 840 not in HARD: continue
    nh += 1; hit = False
    for X in range(p // 4 + 1, (p + 1) // 2 + 1):
        c = 4 * X - p
        for r in pfs(X):
            if (4 * r + 1) % c == 0 or (X + r) % c == 0: hit = True; break
        if hit: break
    if not hit: none.append(p)
print('   hard primes below %d: %d; with no prime r | X giving e = r or d = r at any first denominator: %d %s' % (LIM, nh, len(none), [(p, next(b for b in PR if nr(b, p))) for p in none]))
print('%.0f s' % (time.time() - t0))
