# -*- coding: utf-8 -*-
"""Contract-free quick check, 2026-11-29, of >>175 (thread 80c02e64, post 58564dc8).  Everything is recomputed here.
Vertices: non-residue primes b with b^3 <= p; c = b (b = 3 mod 4) or 3b (b = 1 mod 4); multiplier-1 denominator X = (p+c)/4.
A real divisor d | X^2 is written d/X = s/t in lowest terms; "product" = s t.   Type I: c | 4d+1.  Type II: c | 4d+p.
Sections: A the example p = 507,455,701,201; B the lemma on s/t; C the criterion for d = 5X/4; D the two further examples;
E the control of 1,268 inputs; F the table of the 46 classes and the constants of Bach-Sorenson quoted in >>175.
usage: python check175-quick.py [sections, default ABCDEF]"""
import sys, math, time, json
from fractions import Fraction
import sympy
sys.stdout.reconfigure(encoding='utf-8')
t0 = time.time()
SECT = sys.argv[1] if len(sys.argv) > 1 else 'ABCDEF'
M = 7207200; L = 17 * 19 * M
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
def all_fail(p, a):
    t = 1; n = nI = nII = 0
    while 3 * a * t * t < p:
        i, ii = source(p, a * t * t); n += 1; nI += i; nII += ii; t += 2
    return n, nI, nII
def fracI(p, c, e):
    x = (p + c) // 4
    if (x * x) % e or (4 * e + 1) % c: return False
    m = (4 * e + 1) // c; y = m * (x * x // e) - x; z = p * (m * x - e)
    return y > 0 and z > 0 and Fraction(4, p) == Fraction(1, x) + Fraction(1, y) + Fraction(1, z)
PR = list(sympy.primerange(5, 20000))
def window(p):
    lim = icbrt(p)
    return [b for b in PR if b <= lim and nr(b, p)]
def successes(p, b):
    """all (product, s, t, type) over the divisors d of X^2 that succeed at the multiplier-1 source of b"""
    c = A(b); X = (p + c) // 4; out = []
    ds = [1]
    for r, e in sympy.factorint(X).items(): ds = [a * r**i for a in ds for i in range(2 * e + 1)]
    for d in ds:
        ty = 'I' if (4 * d + 1) % c == 0 else ('II' if (4 * d + p) % c == 0 else None)
        if ty:
            g = math.gcd(d, X); out.append(((d // g) * (X // g), d // g, X // g, ty))
    return sorted(out)
def budget_solutions(p, W, B):
    """(product, b, s, t, type) with s t <= B by the lemma: s t | X, Type I iff c | p s + t, Type II iff c | s + t"""
    out = []
    for b in W:
        c = A(b); X = (p + c) // 4; pm = p % c
        for s in range(1, B + 1):
            t = (-pm * s) % c
            if 0 < t and s * t <= B and math.gcd(s, t) == 1 and X % (s * t) == 0: out.append((s * t, b, s, t, 'I'))
        if c <= B + 1:
            for s in range(1, c):
                t = c - s
                if s * t <= B and math.gcd(s, t) == 1 and X % (s * t) == 0: out.append((s * t, b, s, t, 'II'))
    return sorted(out)
def edges_from_root(W):
    root = W[0]
    direct = {b for b in W if b != root and J(-A(root), b) == -1}
    return root, direct
def dist(W, direct, b):
    if b == W[0]: return 0
    if b in direct: return 1
    if any(c != b and J(-A(c), b) == -1 for c in direct): return 2
    return 3

if 'A' in SECT:
    print('=== A. p = 507,455,701,201')
    p = 507455701201; Y = (p + 39) // 40
    chk('(p mod M, mod 19, mod 17) = (3956401, 1, 13); p prime; Y = 12,686,392,531 prime; only Y a non-residue among the prime factors of 10Y', (p % M, p % 19, p % 17, bool(sympy.isprime(p)), Y, bool(sympy.isprime(Y)), [r for r in (2, 5, Y) if nr(r, p)]), (3956401, 1, 13, True, 12686392531, True, [Y]))
    chk('root 32,929 lower sources and child Y 2 lower sources all fail', (all_fail(p, 39), all_fail(p, A(Y))), ((32929, 0, 0), (2, 0, 0)))
    W = window(p); root, direct = edges_from_root(W)
    chk('cube root 7976, 499 non-residue vertices in the window, 241 of them one edge from the root 13', (icbrt(p), len(W), root, len(direct)), (7976, 499, 13, 241))
    B = math.ceil(math.log2(p)); allsucc = {b: successes(p, b) for b in W}
    small = sorted((b, Fraction(s, t), ty) for b in W for (pr, s, t, ty) in allsucc[b] if pr <= B)
    chk('budget ceil(log2 p) = 39; the successes with product <= 39 over all divisors are exactly (83, 7), (373, 5/7), (863, 4), (6599, 5), all Type I', (B, small), (39, [(83, Fraction(7), 'I'), (373, Fraction(5, 7), 'I'), (863, Fraction(4), 'I'), (6599, Fraction(5), 'I')]))
    chk('the same four by the lemma (s t | X, c | p s + t or c | s + t)', sorted((b, Fraction(s, t), ty) for pr, b, s, t, ty in budget_solutions(p, W, B)), small)
    chk('none of the four is one edge from the root', [b for b, f, ty in small if b in direct], [])
    md = min((allsucc[b][0][0], b, Fraction(allsucc[b][0][1], allsucc[b][0][2])) for b in direct if allsucc[b])
    chk('smallest product at the vertices one edge from the root: 77, at b = 5711 with d = 11X/7', md, (77, 5711, Fraction(11, 7)))
    X = (p + 83) // 4
    chk('13 -17-> 31 -53-> 83: 31 | (p + 39*17^2)/4, 83 | (p + 31*53^2)/4, both multipliers allowed; X = 126,863,925,321, d = 7X, 83 | 4d+1, three fractions',
        (((p + 39 * 289) // 4) % 31, (p + 39 * 289) % 4, ((p + 31 * 2809) // 4) % 83, (p + 31 * 2809) % 4, 39 * 289 < 3 * p and 31 * 2809 < 3 * p, nr(31, p), nr(83, p), X, (4 * 7 * X + 1) % 83, fracI(p, 83, 7 * X)),
        (0, 0, 0, 0, True, True, True, 126863925321, 0, True))
    print('    distances (edges from the root inside the window) of the four: %s;  vertices with any multiplier-1 success: %d, of these one edge from the root: %d' % (
        [(b, dist(W, direct, b)) for b, f, ty in small], sum(1 for b in W if allsucc[b]), sum(1 for b in direct if allsucc[b])))
    print('   %.0f s' % (time.time() - t0), flush=True)

if 'B' in SECT:
    print('=== B. the lemma on s/t')
    bad = 0; n = 0
    for p in (507455701201, 185531698801, 205710897841, 12794334001, 945697201):
        for b in window(p)[:60]:
            c = A(b); X = (p + c) // 4
            assert math.gcd(c, X) == 1
            ds = [1]
            for r, e in sympy.factorint(X).items(): ds = [a * r**i for a in ds for i in range(2 * e + 1)]
            for d in ds:
                g = math.gcd(d, X); s = d // g; t = X // g; n += 1
                bad += (X % (s * t) != 0) or (((4 * d + 1) % c == 0) != ((p * s + t) % c == 0)) or (((4 * d + p) % c == 0) != ((s + t) % c == 0))
    chk('for every divisor d of X^2: s t | X, Type I iff c | p s + t, Type II iff c | s + t (%d divisors, 5 primes, 60 vertices each)' % n, bad, 0)
    bad = 0; n = 0
    for X in range(2, 4000):
        dv = set(sympy.divisors(X * X))
        for s in range(1, 13):
            for t in range(1, 13):
                if math.gcd(s, t) > 1: continue
                n += 1; isdiv = (X * s) % t == 0 and (X * s // t) in dv
                bad += (isdiv != (X % (s * t) == 0))
    chk('X s/t (lowest terms) is a divisor of X^2 iff s t | X (X < 4000, s, t <= 12; %d cases)' % n, bad, 0)

if 'C' in SECT:
    print('=== C. the criterion for d = 5X/4')
    chk('inverses: -1/h mod 80 for h = 1, 3, 13, 39 is 79, 53, 43, 41', [(-pow(h, -1, 80)) % 80 for h in (1, 3, 13, 39)], [79, 53, 43, 41])
    C46 = json.load(open('cover-46.json'))['classes']
    bad = 0; n = 0; nyes = 0
    for R in C46:
        for j in range(60):
            p = R + j * L
            assert p % 80 == 1 and p % 13 == 7 and p % 3 == 1 and (5 * p + 4) % 39 == 0
            Jv = (5 * p + 4) // 39
            crit = any(v % 80 in (41, 43, 53, 79) for v in sympy.divisors(Jv))
            direct = False
            for c in sympy.divisors(5 * p + 4):
                if c % 4 != 3 or (p + c) % 80: continue
                X = (p + c) // 4; d = 5 * X // 4
                if (X * X) % d == 0 and (4 * d + 1) % c == 0: direct = True; break
            n += 1; nyes += crit; bad += (crit != direct)
    chk('46 classes, 60 integers each: some denominator admits the Type I divisor d = 5X/4  iff  J = (5p+4)/39 has a divisor = 41, 43, 53, 79 (mod 80) (%d integers, %d with)' % (n, nyes), bad, 0)

if 'D' in SECT:
    print('=== D. two further examples')
    p = 185531698801; Y = (p + 39) // 40; W = window(p); root, direct = edges_from_root(W)
    chk('p=185,531,698,801: prime, in the 46 classes, Y prime; root 19,911 and child 2 lower sources all fail', (bool(sympy.isprime(p)), p % L in set(json.load(open('cover-46.json'))['classes']), bool(sympy.isprime(Y)), all_fail(p, 39), all_fail(p, A(Y))), (True, True, True, (19911, 0, 0), (2, 0, 0)))
    bad = 0
    for b in W:
        c = A(b); X = (p + c) // 4
        for m in range(1, 32):
            if X % m: continue
            for d in (m * X, X // m): bad += ((4 * d + 1) % c == 0 or (4 * d + p) % c == 0)
    chk('no window vertex succeeds at multiplier 1 with d = mX or X/m, 1 <= m <= 31 (%d vertices)' % len(W), bad, 0)
    Jv = (5 * p + 4) // 39; X = (p + 159) // 4; d = 5 * X // 4
    chk('J = 3*53*149598209; 53 a non-residue in the window, 13 -35-> 53; X = 46,382,924,740, d = 5X/4 = 57,978,655,925, 4d+1 = 159*1,458,582,539; three fractions',
        (sympy.factorint(Jv), nr(53, p), 53**3 <= p, ((p + 39 * 35 * 35) // 4) % 53, (p + 39 * 35 * 35) % 4, X, d, 4 * d + 1, fracI(p, 159, d)),
        ({3: 1, 53: 1, 149598209: 1}, True, True, 0, 0, 46382924740, 57978655925, 159 * 1458582539, True))
    p = 205710897841; Y = (p + 39) // 40; Jv = (5 * p + 4) // 39; W = (p + 19) // 260
    chk('p=205,710,897,841: prime, in the 46 classes, Y prime; root 20,966 and child 2 lower sources all fail', (bool(sympy.isprime(p)), p % L in set(json.load(open('cover-46.json'))['classes']), bool(sympy.isprime(Y)), all_fail(p, 39), all_fail(p, A(Y))), (True, True, True, (20966, 0, 0), (2, 0, 0)))
    chk('(p+1)/2 = 102,855,448,921 prime = 1 (mod 4); J = 26,373,192,031 prime = 31 (mod 80); 3J = 100W - 7', ((p + 1) // 2, bool(sympy.isprime((p + 1) // 2)), ((p + 1) // 2) % 4, Jv, bool(sympy.isprime(Jv)), Jv % 80, 3 * Jv - 100 * W), (102855448921, True, 1, 26373192031, True, 31, -7))
    X = (p + 327) // 4
    chk('13 -15-> 109 (window, non-residue); c = 327, d = 2X is a Type I witness with the three fractions', (((p + 39 * 225) // 4) % 109, (p + 39 * 225) % 4, nr(109, p), 109**3 <= p, fracI(p, 327, 2 * X)), (0, 0, True, True, True))
    print('   %.0f s' % (time.time() - t0), flush=True)

if 'E' in SECT:
    print('=== E. the control: p = R + jL, 0 <= j < 1600, p and Y prime, W in the failure table of >>173')
    FAILW = {1: [(3,), (9, 13), (3, 3, 13)], 13: [(), (3, 13)], 17: [(13,)]}
    C46 = sorted(json.load(open('cover-46.json'))['classes'])
    inputs = []
    for R in C46:
        for j in range(1600):
            p = R + j * L
            if not sympy.isprime(p): continue
            Y = (p + 39) // 40
            if not sympy.isprime(Y): continue
            Wv = (p + 19) // 260
            ms = tuple(sorted(r % 19 for r, e in sympy.factorint(Wv).items() for _ in range(e) if r % 19 != 1))
            if ms in FAILW[p % 19]: inputs.append(p)
    chk('number of inputs', len(inputs), 1268)
    print('   %.0f s' % (time.time() - t0), flush=True)
    mins = []; nosol = []; d1 = d2 = d3 = 0; cnt = []
    for p in inputs:
        W = window(p); B = math.ceil(math.log2(p)); sols = budget_solutions(p, W, B)
        cnt.append(len(sols))
        if not sols: nosol.append(p); continue
        mins.append(sols[0][0])
        root, direct = edges_from_root(W)
        dd = min(dist(W, direct, b) for pr, b, s, t, ty in sols)
        d1 += dd <= 1; d2 += dd == 2; d3 += dd >= 3
    print('   inputs with a window vertex succeeding at multiplier 1 with product <= ceil(log2 p): %d of %d; without: %s' % (len(inputs) - len(nosol), len(inputs), nosol[:10]))
    hist = {}
    for m in mins: hist[m] = hist.get(m, 0) + 1
    print('   smallest product per input: %s' % sorted(hist.items()))
    print('   number of budget solutions per input: min %d, median %d, max %d' % (min(cnt), sorted(cnt)[len(cnt) // 2], max(cnt)))
    print('   nearest budget solution from the root 13 inside the window: at most one edge %d, two edges %d, more %d' % (d1, d2, d3))
    chk('every input has a window solution and the largest smallest product is 19', (len(nosol), max(mins)), (0, 19))
    json.dump(inputs, open('check175-control-inputs.json', 'w'))
    print('   %.0f s' % (time.time() - t0), flush=True)

if 'F' in SECT:
    print('=== F. the table of the 46 classes and the quoted constants')
    C46 = json.load(open('cover-46.json'))['classes']
    T = {(1554001, 1): [1, 4, 8, 9, 13, 16], (1554001, 17): [1, 4, 8, 13, 16], (2995441, 1): [4, 8, 9, 13, 16], (2995441, 17): [4, 8, 13, 16],
         (3956401, 1): [1, 4, 8, 9, 13], (3956401, 13): [1, 4, 8, 13], (3956401, 17): [1, 4, 8, 13], (5397841, 1): [1, 4, 8, 9, 13], (5397841, 13): [1, 4, 8, 13], (5397841, 17): [1, 4, 8, 13]}
    mine = {}
    for R in C46: mine.setdefault((R % M, R % 19), []).append(R % 17)
    chk('the 46 classes of >>175 (p mod M, p mod 19, p mod 17) are the 46 classes left here', ({k: sorted(v) for k, v in mine.items()}, len(C46)), (T, 46))
    rows = [(1.629, 0.11, 6.1), (1.178, 0.37, 9.5), (1.046, 0.56, 17.3), (1.012, 0, 37.8)]
    chk('quoted rows (A, B, C): max A = 1.629, max 8B + C = 37.8', (max(a for a, b, c in rows), round(max(8 * b + c for a, b, c in rows), 2), [round(8 * b + c, 2) for a, b, c in rows]), (1.629, 37.8, [6.98, 12.46, 21.78, 37.8]))
print('\n%d OK / %d DIFF   (%.0f s)' % (OK, DIFF, time.time() - t0))
