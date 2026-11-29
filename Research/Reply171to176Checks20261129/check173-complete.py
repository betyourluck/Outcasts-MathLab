# -*- coding: utf-8 -*-
"""Contract-free, 2026-11-29.  The classes left by the cover of >>173, tested against ALL seven modular equations of
Salez (arXiv:1406.6307, Proposition 3) at the same modulus, and then lifted by further primes.
A class R mod L is solved by a polynomial identity with constant parameters iff one of (14a)-(15d) holds with every
modulus that constrains p dividing L.  Relations:  (1) 4ABCD = A + B + pC  ->  4/p = 1/(ABD) + 1/(pBCD) + 1/(pACD)
                                                   (2) 4ABCD = p(A+B) + C  ->  4/p = 1/(BCD) + 1/(ACD) + 1/(pABD)
(14a) f = 4BCD-1 | L,  B + RC = 0 (f)              A = (B+pC)/f                                   (1)
(14b) 4AB | L, E | A+B, R = -E (4AB)                D = (p+E)/(4AB), C = (A+B)/E                   (1)
(14c) 4BDE | L, R + E + 4B^2 D = 0 (4BDE)           A = (p+E)/(4BD), C = (p+E+4B^2D)/(4BDE)        (1)
(15a) 4AB | L, E | A+B, RE = -1 (4AB)               D = (pE+1)/(4AB), C = (A+B)/E                  (2)
(15b) 4BC | L, F | L, R = -F (4BC), RB + C = 0 (F)  D = (p+F)/(4BC), A = (pB+C)/F                  (2)
(15c) 4BD | L, F | 4B^2D+1, R = -F (4BD)            C = (p+F)/(4BD), E = (4B^2D+1)/F, A = CE - B   (2)
(15d) 4CD | L, F | L, (F,4CD)=1, R = -F (4CD), R^2 + 4C^2 D = 0 (F)   B = (p+F)/(4CD), A = (pB+C)/F   (2)
Every identity found is checked on a prime of the class with exact fractions.
usage: python check173-complete.py [primes to lift by, default 17,23]"""
import sys, math, time, itertools
from fractions import Fraction
import sympy
from sympy.ntheory.modular import crt
sys.stdout.reconfigure(encoding='utf-8')
t0 = time.time()
LIFT = [int(x) for x in sys.argv[1].split(',')] if len(sys.argv) > 1 else [17, 23]
M = 2**5 * 3**2 * 5**2 * 7 * 11 * 13
FOUR = [1554001, 2995441, 3956401, 5397841]
TEN = {1554001: [1, 17], 2995441: [1, 17], 3956401: [1, 13, 17], 5397841: [1, 13, 17]}
DIV = {}
def dv(n):
    d = DIV.get(n)
    if d is None: d = DIV[n] = sympy.divisors(n)
    return d
class Tables:
    """parameter lists that depend only on L"""
    def __init__(self, L):
        self.L = L; Q = L // 4; dQ = dv(Q)
        self.pairs = [(a, b) for a in dQ for b in dv(Q // a)]                      # 4ab | L
        self.triples = [(a, b, c) for a in dQ for b in dv(Q // a) for c in dv(Q // (a * b))]   # 4abc | L
        self.fdiv = [f for f in dv(L) if f % 4 == 3]
        self.odd = [f for f in dv(L) if f % 2 == 1]
def solve(R, T):
    """first identity (name, constants) among the seven equations that holds on the class R mod T.L, or None"""
    L = T.L
    for f in T.fdiv:                                             # (14a)
        n = (f + 1) // 4
        for B in dv(n):
            for C in dv(n // B):
                if (B + R * C) % f == 0: return '14a', (B, C, n // (B * C))
    for A, B in T.pairs:                                         # (14b), (15a)
        m = 4 * A * B
        for E in dv(A + B):
            if (R + E) % m == 0: return '14b', (A, B, E)
            if (R * E + 1) % m == 0: return '15a', (A, B, E)
    for B, D, E in T.triples:                                    # (14c)
        if (R + E + 4 * B * B * D) % (4 * B * D * E) == 0: return '14c', (B, D, E)
    for B, C in T.pairs:                                         # (15b)
        m = 4 * B * C
        for F in T.odd:
            if (R + F) % m == 0 and (R * B + C) % F == 0: return '15b', (B, C, F)
    for B, D in T.pairs:                                         # (15c)
        m = 4 * B * D
        for F in dv(4 * B * B * D + 1):
            if (R + F) % m == 0: return '15c', (B, D, F)
    for C, D in T.pairs:                                         # (15d)
        m = 4 * C * D
        for F in T.odd:
            if math.gcd(F, m) == 1 and (R + F) % m == 0 and (R * R + 4 * C * C * D) % F == 0: return '15d', (C, D, F)
    return None
def check(p, sol):
    name, k = sol
    def q(a, b):
        if a % b: raise ValueError
        return a // b
    try:
        if name == '14a': B, C, D = k; A = q(B + p * C, 4 * B * C * D - 1); rel = 1
        elif name == '14b': A, B, E = k; D = q(p + E, 4 * A * B); C = q(A + B, E); rel = 1
        elif name == '14c': B, D, E = k; A = q(p + E, 4 * B * D); C = q(p + E + 4 * B * B * D, 4 * B * D * E); rel = 1
        elif name == '15a': A, B, E = k; D = q(p * E + 1, 4 * A * B); C = q(A + B, E); rel = 2
        elif name == '15b': B, C, F = k; D = q(p + F, 4 * B * C); A = q(p * B + C, F); rel = 2
        elif name == '15c': B, D, F = k; C = q(p + F, 4 * B * D); E = q(4 * B * B * D + 1, F); A = C * E - B; rel = 2
        elif name == '15d': C, D, F = k; B = q(p + F, 4 * C * D); A = q(p * B + C, F); rel = 2
    except ValueError: return False
    if min(A, B, C, D) <= 0: return False
    if rel == 1: return 4 * A * B * C * D == A + B + p * C and Fraction(4, p) == Fraction(1, A * B * D) + Fraction(1, p * B * C * D) + Fraction(1, p * A * C * D)
    return 4 * A * B * C * D == p * (A + B) + C and Fraction(4, p) == Fraction(1, B * C * D) + Fraction(1, A * C * D) + Fraction(1, p * A * B * D)
def first_prime(R, L, lo=10**7):
    p = R + ((lo - R) // L + 1) * L
    while not sympy.isprime(p): p += L
    return p
def run(classes, L, label):
    T = Tables(L); left = []; by = {}; bad = 0
    for R in classes:
        s = solve(R, T)
        if s is None: left.append(R); continue
        by[s[0]] = by.get(s[0], 0) + 1; bad += not check(first_prime(R, L), s)
    print('%s: modulus %d (%d pairs, %d triples); classes %d, solved %d %s, left %d; identities failing the check on a prime: %d   %.0f s' % (
        label, L, len(T.pairs), len(T.triples), len(classes), len(classes) - len(left), sorted(by.items()), len(left), bad, time.time() - t0), flush=True)
    return left

# sanity: the whole root-13 family at modulus M must leave exactly the four classes if >>173's rows and the 479 identity are complete there
allc = []
for a in range(1, 288, 24):
    for b in [r for r in range(25) if r % 5 in (1, 4)]:
        for c7 in (1, 2, 4):
            for c11 in (1, 3, 4, 5, 9):
                for c13 in (2, 5, 6, 7, 8, 11):
                    allc.append(int(crt([288, 25, 7, 11, 13], [a, b, c7, c11, c13])[0]))
left = run(sorted(allc), M, 'all 10,800 root-13 classes')
print('   left at modulus M: %s   (the four of >>173: %s)' % (left, left == FOUR))
ten = [R + j * M for R in FOUR for j in range(19) if (R + j * M) % 19 in TEN[R]]
assert len(ten) == 10
lifts19 = [R + j * M for R in left for j in range(19) if (R + j * M) % 19]
left19 = run(lifts19, 19 * M, 'the lifts of what is left to modulus 19M')
print('   left at modulus 19M: %s' % sorted((R % M, R % 19) for R in left19))
print('   the ten of >>173 all left: %s; left but not among the ten: %s' % (all(R in left19 for R in ten), sorted((R % M, R % 19) for R in left19 if R not in ten)))
cur = left19; L = 19 * M
for ell in LIFT:
    nxt = [R + j * L for R in cur for j in range(ell) if (R + j * L) % ell]
    L2 = L * ell
    lf = run(nxt, L2, 'lift by %d' % ell)
    res = {}
    for R in lf: res[R % ell] = res.get(R % ell, 0) + 1
    qr = sorted(a for a in range(1, ell) if pow(a, (ell - 1) // 2, ell) == 1)
    print('   left by residue mod %d: %s;  of these in quadratic-residue classes mod %d: %d of %d' % (ell, sorted(res.items()), ell, sum(v for a, v in res.items() if a in qr), len(lf)), flush=True)
    cur = lf; L = L2
print('%.0f s' % (time.time() - t0))
