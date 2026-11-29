# -*- coding: utf-8 -*-
"""Seven-equation cover of residue classes for the Erdos-Straus equation 4/p = 1/x + 1/y + 1/z  (2026-11-29).

A class R mod L (R a unit, R = 1 mod 4) is "covered" when one of the seven modular equations of Salez
(arXiv:1406.6307, Proposition 3) holds on the whole class with constant parameters, i.e. every modulus that
constrains p divides L.  Relations:
   (1) 4ABCD = A + B + pC   ->  4/p = 1/(ABD) + 1/(pBCD) + 1/(pACD)
   (2) 4ABCD = p(A+B) + C   ->  4/p = 1/(BCD) + 1/(ACD) + 1/(pABD)
(14a) f = 4BCD-1 | L,  B + RC = 0 (f)                          A = (B+pC)/f                               (1)
(14b) 4AB | L, E | A+B, R = -E (4AB)                            D = (p+E)/(4AB), C = (A+B)/E               (1)
(14c) 4BDE | L, R + E + 4B^2 D = 0 (4BDE)                       A = (p+E)/(4BD), C = (p+E+4B^2D)/(4BDE)    (1)
(15a) 4AB | L, E | A+B, RE = -1 (4AB)                           D = (pE+1)/(4AB), C = (A+B)/E              (2)
(15b) 4BC | L, F | L, R = -F (4BC), RB + C = 0 (F)              D = (p+F)/(4BC), A = (pB+C)/F              (2)
(15c) 4BD | L, F | 4B^2D+1, R = -F (4BD)                        C = (p+F)/(4BD), E = (4B^2D+1)/F, A = CE-B (2)
(15d) 4CD | L, F | L, R = -F (4CD), R^2 + 4C^2 D = 0 (F)        B = (p+F)/(4CD), A = (pB+C)/F              (2)
No coprimality normalisation is imposed beyond what the congruences force on a unit R; the parameter sets are
therefore supersets of the normalised ones, and every certificate is checked by `class_holds` and `fractions_hold`.

The search is organised by identities, not by classes: candidates are indexed by their residues modulo the
divisors of L, so that each parameter tuple costs one dictionary lookup.  (15c) needs no factoring: with m = 4BD,
r = -R mod m and N = 4B^2D + 1 = B m + 1, a divisor F = r (mod m) of N is either r itself or N / (r^-1 mod m).
"""
import math, itertools
from fractions import Fraction
import sympy

def _pp(n):
    return sorted(sympy.factorint(n).items())

class Engine:
    def __init__(self, L, fcap=None, norm=False):
        """norm=True adds the coprimality conditions printed with Proposition 3 of Salez, as used in >>176:
        (14a) (B,C) = (C,D) = 1;  (14b), (15a) (A,B) = 1;  (15b) (B,C) = 1;  (15d) (C,D) = 1"""
        assert L % 8 == 0
        self.L = L; self.fcap = fcap; self.norm = norm
        self.Q = L // 4
        self.fQ = _pp(self.Q)                         # prime powers of L/4
        self.dL = sympy.divisors(L)
    # ---- parameter generators (prime by prime) ----
    def pairs(self):
        """(a, b) with 4ab | L"""
        opts = []
        for r, e in self.fQ:
            opts.append([(r**i, r**j) for i in range(e + 1) for j in range(e + 1 - i)])
        for combo in itertools.product(*opts):
            a = b = 1
            for x, y in combo: a *= x; b *= y
            yield a, b
    def triples_odd3(self):
        """(a, b, f) with 4ab | L, f odd, f | L, gcd(f, ab) = 1"""
        opts = []
        for r, e in self.fQ:
            o = [(r**i, r**j, 1) for i in range(e + 1) for j in range(e + 1 - i)]
            if r != 2: o += [(1, 1, r**k) for k in range(1, e + 1)]
            opts.append(o)
        for combo in itertools.product(*opts):
            a = b = f = 1
            for x, y, z in combo: a *= x; b *= y; f *= z
            yield a, b, f
    # ---- the search ----
    def cover(self, classes, order=('14a', '14b15a', '14c', '15b', '15d', '15c'), progress=None):
        """returns dict R -> (name, constants) for the covered classes"""
        L = self.L
        sol = {}
        left = list(classes)
        def index(mods_needed=None):
            return {}
        for fam in order:
            if not left: break
            idx = {}
            def at(m, r, _idx=idx, _left=left):
                d = _idx.get(m)
                if d is None:
                    d = {}
                    for R in _left: d.setdefault(R % m, []).append(R)
                    _idx[m] = d
                return d.get(r % m)
            if fam == '14a':
                for f in self.dL:
                    if f % 4 != 3: continue
                    n = (f + 1) // 4
                    for B in sympy.divisors(n):
                        for C in sympy.divisors(n // B):
                            if self.norm and (math.gcd(B, C) > 1 or math.gcd(C, n // (B * C)) > 1): continue
                            hit = at(f, -B * pow(C, -1, f))
                            if hit:
                                for R in hit: sol.setdefault(R, ('14a', (B, C, n // (B * C))))
            elif fam == '14b15a':
                for A, B in self.pairs():
                    if A > B: continue
                    if self.norm and math.gcd(A, B) > 1: continue
                    m = 4 * A * B
                    for E in sympy.divisors(A + B):
                        if E % 2 == 0 or math.gcd(E, m) > 1: continue
                        hit = at(m, -E)
                        if hit:
                            for R in hit: sol.setdefault(R, ('14b', (A, B, E)))
                        hit = at(m, -pow(E, -1, m))
                        if hit:
                            for R in hit: sol.setdefault(R, ('15a', (A, B, E)))
            elif fam == '14c':
                for B, D, E in self.triples_odd3():
                    m = 4 * B * D * E
                    hit = at(m, -(E + 4 * B * B * D))
                    if hit:
                        for R in hit: sol.setdefault(R, ('14c', (B, D, E)))
            elif fam == '15b':
                for B, C, F in self.triples_odd3():
                    if F == 1: continue
                    if self.norm and math.gcd(B, C) > 1: continue
                    hit = at(4 * B * C, -F)
                    if hit:
                        for R in hit:
                            if (R * B + C) % F == 0: sol.setdefault(R, ('15b', (B, C, F)))
            elif fam == '15d':
                for C, D, F in self.triples_odd3():
                    if F == 1 or (self.fcap and F > self.fcap): continue
                    if self.norm and math.gcd(C, D) > 1: continue
                    hit = at(4 * C * D, -F)
                    if hit:
                        k = 4 * C * C * D
                        for R in hit:
                            if (R * R + k) % F == 0: sol.setdefault(R, ('15d', (C, D, F)))
            elif fam == '15c':
                for m4 in sympy.divisors(self.Q):
                    m = 4 * m4
                    for R in left:
                        if R in sol: continue
                        r = (-R) % m
                        if r < 3: continue
                        for f, direct in ((r, True), (pow(r, -1, m), False)):
                            if f < 2: continue
                            B = (-pow(m, -1, f)) % f
                            if B == 0: B = f
                            while B <= m4:
                                if m4 % B == 0:
                                    D = m4 // B; N = 4 * B * B * D + 1
                                    assert N % f == 0
                                    F = f if direct else N // f
                                    if (R + F) % m == 0: sol.setdefault(R, ('15c', (B, D, F)))
                                    break
                                B += f
                            if R in sol: break
            left = [R for R in left if R not in sol]
            if progress: progress(fam, len(left))
        return sol

def class_holds(R, L, sol):
    """the congruences that make the identity hold for every p = R (mod L)"""
    name, k = sol
    if name == '14a': B, C, D = k; f = 4 * B * C * D - 1; return L % f == 0 and (B + R * C) % f == 0
    if name == '14b': A, B, E = k; m = 4 * A * B; return L % m == 0 and (A + B) % E == 0 and (R + E) % m == 0
    if name == '14c': B, D, E = k; m = 4 * B * D * E; return L % m == 0 and (R + E + 4 * B * B * D) % m == 0
    if name == '15a': A, B, E = k; m = 4 * A * B; return L % m == 0 and (A + B) % E == 0 and (R * E + 1) % m == 0
    if name == '15b': B, C, F = k; m = 4 * B * C; return L % m == 0 and L % F == 0 and (R + F) % m == 0 and (R * B + C) % F == 0
    if name == '15c': B, D, F = k; m = 4 * B * D; return L % m == 0 and (4 * B * B * D + 1) % F == 0 and (R + F) % m == 0
    if name == '15d': C, D, F = k; m = 4 * C * D; return L % m == 0 and L % F == 0 and math.gcd(F, m) == 1 and (R + F) % m == 0 and (R * R + 4 * C * C * D) % F == 0
    return False

def solution(p, sol):
    """(x, y, z) from the certificate, or None"""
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
        else: return None
    except ValueError: return None
    if min(A, B, C, D) <= 0: return None
    if rel == 1:
        if 4 * A * B * C * D != A + B + p * C: return None
        return A * B * D, p * B * C * D, p * A * C * D
    if 4 * A * B * C * D != p * (A + B) + C: return None
    return B * C * D, A * C * D, p * A * B * D

def fractions_hold(p, sol):
    t = solution(p, sol)
    return t is not None and Fraction(4, p) == Fraction(1, t[0]) + Fraction(1, t[1]) + Fraction(1, t[2])

def first_prime(R, L, lo=10**7):
    p = R + ((lo - R) // L + 1) * L
    while not sympy.isprime(p): p += L
    return p
