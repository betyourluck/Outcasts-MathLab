# -*- coding: utf-8 -*-
"""Contract-free quick check, 2026-11-29, of >>171, >>172, >>173 (thread 80c02e64).  Everything is recomputed here.
Conventions: first denominator X = (p+c)/4, c = 3 (mod 4).  Type I: e | X^2, c | 4e+1.  Type II: d | X^2, c | 4d+p (same as c | X+d).
Graph sources: c = A(q) t^2, q a non-residue prime, A(q) = q or 3q; lower sources 3c < p.
Sections: 1 = >>171, 2 = >>172, 3 = >>173.   usage: python check171-173-quick.py [sections, default 123]"""
import sys, math, time, json, itertools
from fractions import Fraction
import sympy
from sympy.ntheory.modular import crt
sys.stdout.reconfigure(encoding='utf-8')
t0 = time.time()
SECT = sys.argv[1] if len(sys.argv) > 1 else '123'
HARD = {1, 121, 169, 289, 361, 529}
OK = 0; DIFF = 0
def chk(name, got, want=True):
    global OK, DIFF
    if got == want: OK += 1; print('OK   %s' % name, flush=True)
    else: DIFF += 1; print('DIFF %s: got %r, want %r' % (name, got, want), flush=True)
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
def typeI_ok(p, c, e):
    x = (p + c) // 4
    return (p + c) % 4 == 0 and e > 0 and (x * x) % e == 0 and (4 * e + 1) % c == 0
def typeII_ok(p, c, d):
    x = (p + c) // 4
    return (p + c) % 4 == 0 and d > 0 and (x * x) % d == 0 and (4 * d + p) % c == 0
def fracI(p, c, e):
    x = (p + c) // 4; m = (4 * e + 1) // c
    y = m * (x * x // e) - x; z = p * (m * x - e)
    return y > 0 and z > 0 and Fraction(4, p) == Fraction(1, x) + Fraction(1, y) + Fraction(1, z)
def fracII(p, c, d):
    x = (p + c) // 4
    if (x + d) % c or (x + x * x // d) % c: return False
    y = p * (x + d) // c; z = p * (x + x * x // d) // c
    return Fraction(4, p) == Fraction(1, x) + Fraction(1, y) + Fraction(1, z)
def source(p, c):
    """(Type I succeeds, Type II succeeds) over ALL divisors of x^2, x = (p+c)/4, c odd, gcd(c, x) = 1"""
    x = (p + c) // 4; inv4 = pow(4, -1, c)
    tI = (-inv4) % c; tII = (-p * inv4) % c
    ds = [1]
    for r, e in sympy.factorint(x).items():
        pw = [1]; rc = r % c
        for _ in range(2 * e): pw.append(pw[-1] * rc % c)
        ds = [a * b % c for a in ds for b in pw]
    s = set(ds)
    return tI in s, tII in s
def all_fail(p, a):
    t = 1; n = nI = nII = 0
    while 3 * a * t * t < p:
        i, ii = source(p, a * t * t); n += 1; nI += i; nII += ii; t += 2
    return n, nI, nII
def edge_t(p, a, b):
    Aa = A(a); t = 1
    while Aa * t * t < 3 * p and t < 2 * b:
        if (p + Aa * t * t) % (4 * b) == 0: return t
        t += 2
    return None
def branch(p, q):
    return (bool(sympy.isprime(p)), p % 840 in HARD, [r for r in sympy.primerange(3, 14) if nr(r, p)], p % 416, bool(sympy.isprime(q)), q % 156, ((p + 39) // 16) % q, (p + 39) % 16)
BR = (True, True, [13], 41, True, 7, 0, 0)
SQF = [1, 2, 3, 5, 6, 7, 10, 11, 13]
def pairs_k(p, b, ks=SQF):
    """all (k, u, v), u <= v, with (p+b)/4 = k u v and b | u + v"""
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
def cls(mods, rems, n, lo=0):
    r, m = crt(mods, rems); r = int(r); m = int(m); out = []; j = 0
    while len(out) < n:
        v = r + j * m; j += 1
        if v > lo: out.append(v)
    return out

if '1' in SECT:
    print('=== 1. >>171')
    # 1a. the two tables
    def tab(b, F):
        non = {a for a in range(1, b) if J(a, b) == -1}
        dv = sympy.divisors(F)
        pr = {(-4 * k * u * u) % b for k in SQF for u in dv if F % (k * u) == 0}
        t1 = {(-t * pow(s, -1, b)) % b for s in dv for t in dv}
        return len(non), len(non & pr), sorted(non - pr), (non - pr) <= t1
    chk('b = 31, F = 10: 15 non-residue classes, 9 by a factor pair, the rest 6,12,21,26,29,30 all by Type I', tab(31, 10), (15, 9, [6, 12, 21, 26, 29, 30], True))
    chk('b = 71, F = 60: 35 classes, 26 by a factor pair, the rest 11,17,22,34,41,44,56,65,68 all by Type I', tab(71, 60), (35, 26, [11, 17, 22, 34, 41, 44, 56, 65, 68], True))
    chk('(-39/31) = (-39/19) = (-19/71) = -1', (J(-39, 31), J(-39, 19), J(-19, 71)), (-1, -1, -1))
    # 1c. on primes: hard, p = 9 (mod 32), p = 4 (mod 5)
    n = {31: 0, 71: 0}; bad = {31: 0, 71: 0}; nF = 0; ne = [0, 0, 0, 0]
    for cl840 in sorted(HARD):
        if cl840 % 5 != 4: continue
        r, m = crt([840, 32], [cl840, 9]); r = int(r); m = int(m)
        for p in range(r, 3 * 10**7, m):
            if p < 1000 or not sympy.isprime(p): continue
            for b, F in ((31, 10), (71, 60)):
                if not nr(b, p): continue
                n[b] += 1; X = (p + b) // 4; nF += (X % F != 0)
                i, ii = source(p, b); bad[b] += not (i or ii)
            if p >= 71**3 and nr(13, p) and not nr(11, p):
                if nr(31, p): ne[0] += 1; ne[1] += edge_t(p, 13, 31) is None
                if nr(19, p) and nr(71, p): ne[2] += 1; ne[3] += (edge_t(p, 13, 19) is None or edge_t(p, 19, 71) is None)
    chk('hard primes below 3*10^7, p = 9 (mod 32), p = 4 (mod 5): b a non-residue => (b,1) succeeds; F | X_b  (31: %d primes, 71: %d primes)' % (n[31], n[71]), (bad[31], bad[71], nF), (0, 0, 0))
    chk('root 13, p >= 71^3: edge 13 -> 31 when 31 is a non-residue (%d primes); edges 13 -> 19 -> 71 when 19 and 71 are (%d primes)' % (ne[0], ne[2]), (ne[1], ne[3]), (0, 0))
    # 1e. vertex 19
    bad = 0
    for p in cls([4, 19, 7], [1, 8, 2], 20000, 200):
        X = (p + 19) // 4; bad += not (X % 7 == 0 and typeI_ok(p, 19, 7 * X))
    chk('p = 8 (mod 19), p = 2 (mod 7), p = 1 (mod 4): 7 | X and e = 7X is a Type I witness at c = 19 (20,000 integers)', bad, 0)
    H = {1, 7, 8, 11, 12, 18}
    chk('cubic residues mod 19', sorted({pow(a, 3, 19) for a in range(1, 19)}), sorted(H))
    bad = 0; n = 0; nyes = 0; k17 = 0; kset = set()
    for p in cls([416, 3, 5, 19, 7], [41, 1, 4, 8, 2], 6000, 19**3):
        X = (p + 19) // 4; f = sympy.factorint(X)
        assert X % 19 == 2 and math.gcd(X, 2 * 3 * 5 * 13) == 1 and X % 7 == 0
        nc = sum(e for r, e in f.items() if r % 19 not in H)
        pk = pairs_k(p, 19); n += 1
        bad += (bool(pk) != (nc >= 2))
        if pk:
            nyes += 1; kset |= {k for k, u, v in pk}; k17 += any(k in (1, 7) for k, u, v in pk)
    chk('class p = 41 (416), 1 (3), 4 (5), 8 (19), 2 (7): a factor pair at 19 (k <= 13 squarefree) iff at least two non-cubic prime factors of X with multiplicity (%d integers, %d with a pair; k seen %s)' % (n, nyes, sorted(kset)), (bad, k17), (0, nyes))
    # 1f. the three inputs
    D = json.load(open('check160-scan-20000000000.json', encoding='utf-8')); rows = {(r['p'], r['q']) for r in D['rows']}
    T3 = [(6904297129, 10771, {7: 1, 29: 2, 293201: 1}, [(1, 203)]), (7588151209, 15139, {7: 1, 271005401: 1}, []), (287350033609, 2971, {7: 1, 167: 1, 61452103: 1}, [(7, 167)])]
    for p, q, fx, pk in T3:
        X = (p + 19) // 4
        chk('p=%d q=%d: branch, p = 8 (mod 19), X_19 = %s, pairs at 19 = %s, Type I e = 7X at 19' % (p, q, fx, pk),
            (branch(p, q), p % 19, sympy.factorint(X), [(k, u) for k, u, v in pairs_k(p, 19)], typeI_ok(p, 19, 7 * X) and fracI(p, 19, 7 * X)), (BR, 8, fx, pk, True))
    chk('the first two inputs are in the list of the 273 failing pairs below 2*10^10', ((6904297129, 10771) in rows, (7588151209, 15139) in rows), (True, True))
    p, q = 287350033609, 2971
    na, a1, a2 = all_fail(p, 39); nb, b1, b2 = all_fail(p, A(q))
    print('    p=%d: root lower sources %d (successes %d/%d), child %d lower sources %d (successes %d/%d)' % (p, na, a1, a2, q, nb, b1, b2))
    chk('p=287,350,033,609: root and child fail at every lower source; at 31 a pair with k = 1', (a1, a2, b1, b2, nr(31, p), any(k == 1 for k, u, v in pairs_k(p, 31))), (0, 0, 0, 0, True, True))
    # 1g
    p, q = 38879336329, 163
    na, a1, a2 = all_fail(p, 39); nb, b1, b2 = all_fail(p, A(q))
    chk('p=38,879,336,329 q=163: branch; root 9,115 and child 4,458 lower sources all fail', (branch(p, q), na, a1, a2, nb, b1, b2), (BR, 9115, 0, 0, 4458, 0, 0))
    X19 = (p + 19) // 4; X71 = (p + 71) // 4
    chk('23 and 31 residues; X_19 = 9,719,834,087 prime, = 2 (mod 19); (19,1) fails in both types; 19 a non-residue, 3*19 < p',
        (nr(23, p), nr(31, p), X19, bool(sympy.isprime(X19)), X19 % 19, source(p, 19), nr(19, p)), (False, False, 9719834087, True, 2, (False, False), True))
    chk('13 -7-> 19 -9-> 71; 71 a non-residue in the window; X_71 = 15*647,988,940, 15 + 647,988,940 = 71*9,126,605; Type II d = 225 with the three fractions',
        (edge_t(p, 13, 19), ((p + 19 * 81) // 4) % 71, (p + 19 * 81) % 4, nr(71, p), 71**3 <= p, X71, 15 + 647988940, typeII_ok(p, 71, 225) and fracII(p, 71, 225)),
        (7, 0, 0, True, True, 15 * 647988940, 71 * 9126605, True))
    # 1h
    p, q = 167235119209, 13917703
    na, a1, a2 = all_fail(p, 39); nb, b1, b2 = all_fail(p, A(q))
    chk('p=167,235,119,209 q=13,917,703: branch; root 18,903 and child 32 lower sources all fail', (branch(p, q), na, a1, a2, nb, b1, b2), (BR, 18903, 0, 0, 32, 0, 0))
    X19 = (p + 19) // 4; X311 = (p + 311) // 4
    chk('23, 31, 71 residues; p = 8 (mod 19); X_19 = 41,808,779,807 prime; (19,1) fails',
        (nr(23, p), nr(31, p), nr(71, p), p % 19, X19, bool(sympy.isprime(X19)), source(p, 19)), (False, False, False, 8, 41808779807, True, (False, False)))
    chk('13 -63-> 311; 311 a non-residue in the window; X_311 = 2*7806*2677990, 311 | 7806 + 2677990; Type II d = 2*7806^2 with the three fractions',
        (((p + 39 * 63 * 63) // 4) % 311, (p + 39 * 63 * 63) % 4, nr(311, p), 311**3 <= p, X311, (7806 + 2677990) % 311, typeII_ok(p, 311, 2 * 7806**2) and fracII(p, 311, 2 * 7806**2)),
        (0, 0, True, True, 2 * 7806 * 2677990, 0, True))
    # 1i. the population of the 26,870 triples of >>168
    def cnt168(p):
        cand = [n for n in sympy.primerange(5, 181) if n**3 <= p]
        W = [n for n in cand if nr(n, p)]
        E = {(a, b): (b in W and edge_t(p, a, b) is not None) for a in W for b in cand if a != b}
        comp = succ = bad = 0
        for a in W:
            for q in W:
                if a == q: continue
                dl = J(-1, q); gm = J(3, q)
                for b in cand:
                    if b == a or b == q: continue
                    comp += 1
                    direct = E[(a, b)] and E[(b, q)]
                    signs = (J(p, b) == -1) and (J(-A(a), b) == -1) and (J(gm * dl * q, b) == -gm * dl)
                    succ += direct; bad += (signs != direct)
        return comp, succ, bad
    chk('>>168 triples: p = 7681, 42698041, 14147458249 give (comparisons, both edges, disagreements with the three signs)', [cnt168(p) for p in (7681, 42698041, 14147458249)], [(8, 0, 0), (11322, 1352, 0), (15540, 2257, 0)])
    # constants quoted from Bach-Sorenson Table 3 (not read here): sqrt(b) <= A L + 8B + C with A <= 1.629, 8B + C <= 37.8
    L18 = 4 * math.log(12 * (1e18) ** (5 / 3))
    print('    with the quoted constants: 1.629 L + 37.8 at p = 10^18 is %.1f (p^(1/6) = 1000); L = %.2f' % (1.629 * L18 + 37.8, L18))
    print('   %.0f s' % (time.time() - t0), flush=True)

if '2' in SECT:
    print('=== 2. >>172')
    bad = 0
    for n in range(1, 20001):
        p = 260 * n - 11; X = (p + 11) // 4
        bad += not (X == 65 * n and Fraction(4, p) == Fraction(1, 65 * n) + Fraction(1, 6 * p * n) + Fraction(1, 390 * p * n) and typeII_ok(p, 11, n))
    chk('p = 260n - 11: 4/p = 1/(65n) + 1/(6pn) + 1/(390pn); it is the Type II witness d = n at c = 11 (n <= 20,000, p not necessarily prime)', bad, 0)
    D = json.load(open('check160-scan-20000000000.json', encoding='utf-8'))
    P1635 = sorted({p for p, q in D['pairs']})
    chk('the %d primes of the exceptional pairs below 2*10^10 (source (13,1) fails): all are -11 (mod 260)' % len(P1635), sum(1 for p in P1635 if (p + 11) % 260), 0)
    bad = 0
    for s in range(1, 20001):
        p = 76 * s - 11; X = (p + 11) // 4; h = 7 * s - 1
        bad += not (X == 19 * s and p + s == 11 * h and typeI_ok(p, 11, 19) and Fraction(4, p) == Fraction(1, X) + Fraction(1, X * h) + Fraction(1, 19 * p * h))
    chk('p = 76s - 11: e = 19 is a Type I witness at c = 11, 4/p = 1/X + 1/(Xh) + 1/(19ph), h = 7s - 1 (s <= 20,000)', bad, 0)
    U = {1: 57, 3: 1, 4: 15, 5: 3, 9: 5}; bad = 0; n = 0
    for r11, u in U.items():
        for p in cls([416, 3, 5, 19, 11], [41, 1, 4, 8, r11], 3000, 10**4):
            X = (p + 11) // 4; n += 1
            ok = X % (3 * 5 * 13 * 19) == 0 and X % (13 * u) == 0
            if ok:
                v = X // (13 * u); ok = (u + v) % 11 == 0 and (p + 4 * 13 * u * u) % 11 == 0 and typeII_ok(p, 11, 13 * u * u) and fracII(p, 11, 13 * u * u)
            bad += not ok
    chk('branch with p = 8 (mod 19): 3*5*13*19 | X = (p+11)/4 and X = 13 u v, 11 | u + v, u = 57, 1, 15, 3, 5 for p mod 11 = 1, 3, 4, 5, 9 (%d integers)' % n, bad, 0)
    p, q = 2274190013929, 1119187999
    chk('p=2,274,190,013,929 q=1,119,187,999: branch', branch(p, q), BR)
    print('    p mod 19 = %d, p mod 11 = %d, p mod 5 = %d; residues: 23 %s, 31 %s, 71 %s, 19 %s' % (p % 19, p % 11, p % 5, not nr(23, p), not nr(31, p), not nr(71, p), not nr(19, p)))
    chk('both types fail at c = 23, 31, 71 (first denominators (p+c)/4, all divisors)', [source(p, c) for c in (23, 31, 71)], [(False, False)] * 3)
    ms = [m for m in range(1, p // q + 1) if p < 4 * m * q and m * q < p]
    nsol = 0
    for m in ms:
        x = m * q; c = 4 * x - p; i, ii = source(p, c); nsol += (i or ii)
    chk('multiples x of q with p/4 < x < p: 1,524, none with a solution (c = 4x - p, all divisors of x^2)', (len(ms), nsol), (1524, 0))
    X3 = (p + 3) // 4
    chk('(p+3)/4 is divisible by 29 and e = 29 is a Type I witness at c = 3', (X3 % 29, typeI_ok(p, 3, 29) and fracI(p, 3, 29)), (0, True))
    X = (p + 11) // 4
    chk('X = 568,547,503,485 = 13*5*8,746,884,669, 11 | 5 + 8,746,884,669; three fractions for d = 13*25 (Type II) and for 4/p = 1/(65n)+...', (X, 13 * 5 * 8746884669, (5 + 8746884669) % 11, typeII_ok(p, 11, 325) and fracII(p, 11, 325), (p + 11) % 260), (568547503485, 568547503485, 0, True, 0))
    p = 167235119209; X = (p + 11) // 4; u = U[p % 11]
    chk('p=167,235,119,209: e = 19 at c = 11 and the k = 13 pair, three fractions', (typeI_ok(p, 11, 19) and fracI(p, 11, 19), X % (13 * u), (u + X // (13 * u)) % 11, fracII(p, 11, 13 * u * u)), (True, 0, 0, True))
    print('   %.0f s' % (time.time() - t0), flush=True)

if '3' in SECT:
    print('=== 3. >>173')
    p = 118801
    chk('p=118801: prime, hard class, least non-residue 13, (p+39)/4 = 2*5*2971, only 2971 a non-residue', (bool(sympy.isprime(p)), p % 840 in HARD, [r for r in sympy.primerange(3, 14) if nr(r, p)], sympy.factorint((p + 39) // 4), [r for r in (2, 5, 2971) if nr(r, p)]), (True, True, [13], {2: 1, 5: 1, 2971: 1}, [2971]))
    chk('root lower sources t = 1..31 (16) and child 2971 lower sources t = 1, 3 (2) all fail', (all_fail(p, 39), all_fail(p, A(2971))), ((16, 0, 0), (2, 0, 0)))
    def single_prime_hits(p, lo, hi):
        hits = []
        for X in range(lo, hi + 1):
            c = 4 * X - p
            for r in sympy.primefactors(X):
                if (4 * r + 1) % c == 0 or (X + r) % c == 0: hits.append((X, c, r))
        return hits
    h1 = single_prime_hits(p, 29701, 59401)
    chk('no X in 29701..59401 (29,701 integers) has a prime r | X with c | 4r+1 or c | X+r', (59401 - 29701 + 1, len(h1)), (29701, 0))
    h2 = single_prime_hits(p, 59402, p - 1)
    print('    the same for X up to p - 1 (beyond the bound of >>173): %d hits' % len(h2))
    chk('c = 59, X = 29715: d = 21, X + 21 = 59*504;  c = 63, X = 29716: e = X/17 = 1748, 4e+1 = 63*111; three fractions', ((p + 59) // 4, 29715 + 21, typeII_ok(p, 59, 21) and fracII(p, 59, 21), (p + 63) // 4, 29716 // 17, 4 * 1748 + 1, typeI_ok(p, 63, 1748) and fracI(p, 63, 1748)), (29715, 59 * 504, True, 29716, 1748, 63 * 111, True))
    # 3b. the cover
    M = 2**5 * 3**2 * 5**2 * 7 * 11 * 13
    chk('M = 7,207,200', M, 7207200)
    DIV = {}
    def dv(n):
        d = DIV.get(n)
        if d is None: d = DIV[n] = sympy.divisors(n)
        return d
    def cover(R, L, clist):
        """first (c, row, data) of the five rows of >>173 that applies to the class R mod L"""
        for c in clist:
            if (R + c) % 4: continue
            F = math.gcd((R + c) // 4, L // 4); dF = dv(F); dF2 = dv(F * F)
            for w in dF2:
                if (4 * w + 1) % c == 0: return c, 1, (w,)
            for s in dF:
                for t in dF:
                    if (s + t) % c == 0: return c, 2, (s, t)
            if L % c == 0:
                for w in dF2:
                    if (R + 4 * w) % c == 0: return c, 3, (w,)
                for w in dF2:
                    if (R * R + 4 * w) % c == 0: return c, 4, (w,)
                for s in dF:
                    for t in dF:
                        if (R * s + t) % c == 0: return c, 5, (s, t)
        return None
    def witness_ok(p, cv):
        c, row, dat = cv; X = (p + c) // 4
        if row == 1: return typeI_ok(p, c, dat[0]) and fracI(p, c, dat[0])
        if row == 2: d = X * dat[0] // dat[1]; return X * dat[0] % dat[1] == 0 and typeII_ok(p, c, d) and fracII(p, c, d)
        if row == 3: return typeII_ok(p, c, dat[0]) and fracII(p, c, dat[0])
        if row == 4: e = X * X // dat[0]; return typeI_ok(p, c, e) and fracI(p, c, e)
        if row == 5: e = X * dat[0] // dat[1]; return X * dat[0] % dat[1] == 0 and typeI_ok(p, c, e) and fracI(p, c, e)
    def first_prime(R, L, lo=10**6):
        p = R + ((lo - R) // L + 1) * L
        while not sympy.isprime(p): p += L
        return p
    C1 = [7, 11, 15, 19, 31, 39, 63, 71, 143, 175, 383, 455, 799]
    cl288 = [r for r in range(1, 288, 24)]; cl25 = [r for r in range(25) if r % 5 in (1, 4)]
    classes = []
    for a in cl288:
        for b in cl25:
            for c7 in (1, 2, 4):
                for c11 in (1, 3, 4, 5, 9):
                    for c13 in (2, 5, 6, 7, 8, 11):
                        classes.append(int(crt([288, 25, 7, 11, 13], [a, b, c7, c11, c13])[0]))
    per13 = {}
    for R in classes: per13[R % 13] = per13.get(R % 13, 0) + 1
    chk('root-13 classes mod M: 10,800, 1,800 for each of the six non-residues mod 13', (len(classes), sorted(per13.items())), (10800, [(r, 1800) for r in (2, 5, 6, 7, 8, 11)]))
    left = []; byrow = {}; badw = 0; n479 = 0; left13 = {}
    for R in sorted(classes):
        cv = cover(R, M, C1)
        if cv is None:
            if (479 * R + 1) % (4 * 39 * 440) == 0:
                n479 += 1; p = first_prime(R, M); U = (479 * p + 1) // 4
                badw += not (U % (39 * 440) == 0 and Fraction(4, p) == Fraction(1, p * U) + Fraction(1, U // 39) + Fraction(1, U // 440))
            else: left.append(R)
            continue
        byrow[cv[1]] = byrow.get(cv[1], 0) + 1
        badw += not witness_ok(first_prime(R, M), cv)
    chk('first cover (c in %s, five rows, plus the 479 identity): the classes left are 1554001, 2995441, 3956401, 5397841' % C1, left, [1554001, 2995441, 3956401, 5397841])
    print('    classes by row: %s; by the 479 identity only: %d; witnesses checked on the first prime above 10^6 of every covered class: %d bad' % (sorted(byrow.items()), n479, badw))
    chk('every witness of the first cover gives the three fractions on a prime of its class', badw, 0)
    print('    the four classes: mod 13 %s, mod 5 %s, mod 32 %s, mod 9 %s, mod 7 %s, mod 11 %s' % ([R % 13 for R in left], [R % 5 for R in left], [R % 32 for R in left], [R % 9 for R in left], [R % 7 for R in left], [R % 11 for R in left]))
    C2 = [7, 11, 19, 35, 63]; L2 = 19 * M; left2 = {}; n2 = 0; badw = 0
    for R in left:
        for j in range(19):
            R2 = R + j * M
            if R2 % 19 == 0: continue
            n2 += 1; cv = cover(R2, L2, C2)
            if cv is None: left2.setdefault(R, []).append(R2 % 19)
            else: badw += not witness_ok(first_prime(R2, L2), cv)
    chk('second cover (mod 19 M, c in %s): 72 lifts, 62 covered, left: %s' % (C2, {R: sorted(v) for R, v in left2.items()}), (n2, sum(len(v) for v in left2.values()), {R: sorted(v) for R, v in left2.items()}, badw),
        (72, 10, {1554001: [1, 17], 2995441: [1, 17], 3956401: [1, 13, 17], 5397841: [1, 13, 17]}, 0))
    # 3c. the two tables
    def fail_multisets(mod, fixed, targets, prod_want, maxsize):
        units = [a for a in range(2, mod) if math.gcd(a, mod) == 1]; out = []
        for k in range(0, maxsize + 1):
            for ms in itertools.combinations_with_replacement(units, k):
                pr = 1
                for a in ms: pr = pr * a % mod
                if pr != prod_want: continue
                S = {1}
                for a in fixed + list(ms): S = {x * y % mod for x in S for y in (1, a, a * a % mod)}
                if not (S & targets): out.append(ms)
        return out
    # Y: c = 39, X_39 = 10 Y, Y = 7 (mod 39), targets 29 (Type I) and 8 (Type II, p = 7 mod 39)
    chk('X_39 = 10Y, Y = 7 (mod 39): both types fail iff the prime factors of Y that are not 1 (mod 39) are exactly one prime = 7 (multisets up to 5 primes)', fail_multisets(39, [2, 5], {29, (-7 * pow(4, -1, 39)) % 39}, 7, 5), [(7,)])
    for r19, want in ((1, [(3,), (9, 13), (3, 3, 13)]), (13, [(), (3, 13)]), (17, [(13,)])):
        Wm = (r19 * pow(260, -1, 19)) % 19
        got = fail_multisets(19, [5, 13], {14, (-r19 * pow(4, -1, 19)) % 19}, Wm, 6)
        chk('X_19 = 65W, p = %d (mod 19) (W = %d): failing multisets of prime residues other than 1 (up to 6 primes): %s' % (r19, Wm, want), sorted(got), sorted(want))
    chk('2Y - 13W = 1 with Y = (p+39)/40, W = (p+19)/260', all(2 * ((p + 39) // 40) - 13 * ((p + 19) // 260) == 1 for p in cls([40, 260], [1, 241], 1000)), True)
    # 3d. the two examples
    def in10(p): return (p % M, p % 19) in {(R, s) for R, v in left2.items() for s in v}
    p = 12794334001; Y = (p + 39) // 40; W = (p + 19) // 260
    chk('p=12,794,334,001: prime, in one of the 10 classes, Y = 319,858,351 prime, W = 269*182933, residues mod 19 other than 1: (3)', (bool(sympy.isprime(p)), in10(p), Y, bool(sympy.isprime(Y)), sympy.factorint(W), sorted(r % 19 for r in sympy.factorint(W) if r % 19 != 1)), (True, True, 319858351, True, {269: 1, 182933: 1}, [3]))
    chk('root 5,229 lower sources and child Y 2 lower sources all fail; c = 3, 7, 11, 15, 19, 23, 31 all fail', (all_fail(p, 39), nr(Y, p), all_fail(p, A(Y)), [source(p, c) for c in (3, 7, 11, 15, 19, 23, 31)]), ((5229, 0, 0), True, (2, 0, 0), [(False, False)] * 7))
    X = (p + 27) // 4
    chk('c = 27: X = 7*17^2*29*54521, e = 7*17^3, 4e+1 = 27*5095, three fractions', (sympy.factorint(X), 4 * 7 * 17**3 + 1, typeI_ok(p, 27, 7 * 17**3) and fracI(p, 27, 7 * 17**3)), ({7: 1, 17: 2, 29: 1, 54521: 1}, 27 * 5095, True))
    p = 945697201; Y = (p + 39) // 40; W = (p + 19) // 260
    print('    p=945,697,201: p mod 19 = %d, W = %s (mod 19: %s), Y = %s' % (p % 19, sympy.factorint(W), sorted(r % 19 for r in sympy.factorint(W)), sympy.factorint(Y)))
    chk('p=945,697,201: prime, in one of the 10 classes, Y = 23,642,431 prime; root 1,422 and child 2 lower sources all fail; (19) fails', (bool(sympy.isprime(p)), in10(p), Y, bool(sympy.isprime(Y)), all_fail(p, 39), all_fail(p, A(Y)), source(p, 19)), (True, True, 23642431, True, (1422, 0, 0), (2, 0, 0), (False, False)))
    X = (p + 27) // 4
    chk('X_27 = 7*67*504103 fails in both types; c = 15, e = 1706 solves (three fractions)', (sympy.factorint(X), source(p, 27), typeI_ok(p, 15, 1706) and fracI(p, 15, 1706)), ({7: 1, 67: 1, 504103: 1}, (False, False), True))
    print('   %.0f s' % (time.time() - t0), flush=True)
print('\n%d OK / %d DIFF   (%.0f s)' % (OK, DIFF, time.time() - t0))
