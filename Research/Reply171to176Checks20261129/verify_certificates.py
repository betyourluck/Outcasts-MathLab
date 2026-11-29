# -*- coding: utf-8 -*-
"""Stand-alone verifier for cover-certificates.jsonl (no import from the search code).
Each line is {"stage", "L", "R", "eq", "k"}: the class p = R (mod L) and one of the seven modular equations of
Salez (arXiv:1406.6307, Proposition 3) with its constant parameters k.
Relations:  (1) 4ABCD = A + B + pC   ->  4/p = 1/(ABD) + 1/(pBCD) + 1/(pACD)
            (2) 4ABCD = p(A+B) + C   ->  4/p = 1/(BCD) + 1/(ACD) + 1/(pABD)
For every certificate this script checks
  (i)  the congruences that make the identity hold for EVERY p = R (mod L): all moduli divide L and R satisfies them;
  (ii) exact fractions 4/p = 1/x + 1/y + 1/z on the first NP primes of the class above 10^7 (default NP = 3),
       and on NC further members of the class that need not be prime (default NC = 3; the identities do not use primality).
It also checks that the classes are units mod L and that the "left" classes of cover-left.json carry no certificate.
usage: python verify_certificates.py [cover-certificates.jsonl] [NP] [NC]"""
import sys, json, math, time
from fractions import Fraction
import sympy
sys.stdout.reconfigure(encoding='utf-8')
t0 = time.time()
FN = sys.argv[1] if len(sys.argv) > 1 else 'cover-certificates.jsonl'
NP = int(sys.argv[2]) if len(sys.argv) > 2 else 3
NC = int(sys.argv[3]) if len(sys.argv) > 3 else 3
def on_class(R, L, eq, k):
    if eq == '14a': B, C, D = k; f = 4 * B * C * D - 1; return L % f == 0 and (B + R * C) % f == 0
    if eq == '14b': A, B, E = k; m = 4 * A * B; return L % m == 0 and (A + B) % E == 0 and (R + E) % m == 0
    if eq == '14c': B, D, E = k; m = 4 * B * D * E; return L % m == 0 and (R + E + 4 * B * B * D) % m == 0
    if eq == '15a': A, B, E = k; m = 4 * A * B; return L % m == 0 and (A + B) % E == 0 and (R * E + 1) % m == 0
    if eq == '15b': B, C, F = k; m = 4 * B * C; return L % m == 0 and L % F == 0 and (R + F) % m == 0 and (R * B + C) % F == 0
    if eq == '15c': B, D, F = k; m = 4 * B * D; return L % m == 0 and (4 * B * B * D + 1) % F == 0 and (R + F) % m == 0
    if eq == '15d': C, D, F = k; m = 4 * C * D; return L % m == 0 and L % F == 0 and math.gcd(F, m) == 1 and (R + F) % m == 0 and (R * R + 4 * C * C * D) % F == 0
    return False
def xyz(p, eq, k):
    def q(a, b):
        if a % b: raise ValueError('%d / %d' % (a, b))
        return a // b
    if eq == '14a': B, C, D = k; A = q(B + p * C, 4 * B * C * D - 1); rel = 1
    elif eq == '14b': A, B, E = k; D = q(p + E, 4 * A * B); C = q(A + B, E); rel = 1
    elif eq == '14c': B, D, E = k; A = q(p + E, 4 * B * D); C = q(p + E + 4 * B * B * D, 4 * B * D * E); rel = 1
    elif eq == '15a': A, B, E = k; D = q(p * E + 1, 4 * A * B); C = q(A + B, E); rel = 2
    elif eq == '15b': B, C, F = k; D = q(p + F, 4 * B * C); A = q(p * B + C, F); rel = 2
    elif eq == '15c': B, D, F = k; C = q(p + F, 4 * B * D); E = q(4 * B * B * D + 1, F); A = C * E - B; rel = 2
    elif eq == '15d': C, D, F = k; B = q(p + F, 4 * C * D); A = q(p * B + C, F); rel = 2
    else: raise ValueError(eq)
    if min(A, B, C, D) <= 0: raise ValueError('non-positive')
    return (A * B * D, p * B * C * D, p * A * C * D) if rel == 1 else (B * C * D, A * C * D, p * A * B * D)
def good(p, eq, k):
    try: x, y, z = xyz(p, eq, k)
    except ValueError: return False
    return Fraction(4, p) == Fraction(1, x) + Fraction(1, y) + Fraction(1, z)
n = 0; bad_class = 0; bad_frac = 0; bad_unit = 0; stages = {}; seen = set(); dup = 0
for line in open(FN, encoding='utf-8'):
    c = json.loads(line); R, L, eq, k = c['R'], c['L'], c['eq'], c['k']
    n += 1; st = stages.setdefault(c['stage'], {'L': L, 'n': 0, 'eq': {}})
    st['n'] += 1; st['eq'][eq] = st['eq'].get(eq, 0) + 1
    if (L, R) in seen: dup += 1
    seen.add((L, R))
    if math.gcd(R, L) != 1 or R % 4 != 1: bad_unit += 1
    if not on_class(R, L, eq, k): bad_class += 1
    p = R + ((10**7 - R) // L + 1) * L; got = 0; tested = []
    while got < NP:
        if sympy.isprime(p): got += 1; tested.append(p)
        p += L
    tested += [R + j * L for j in range(1, NC + 1)]
    if not all(good(q, eq, k) for q in tested): bad_frac += 1
print('certificates: %d (duplicates %d)' % (n, dup))
for name, st in stages.items(): print('   stage %s: modulus %d, %d classes, by equation %s' % (name, st['L'], st['n'], sorted(st['eq'].items())))
print('classes that are not units = 1 (mod 4): %d' % bad_unit)
print('certificates whose congruences do not hold on the whole class: %d' % bad_class)
print('certificates failing the exact fractions on %d primes and %d further members of the class: %d' % (NP, NC, bad_frac))
try:
    left = json.load(open('cover-left.json'))
    clash = sum(1 for name, v in left.items() for R in v['left'] if (v['L'], R) in seen)
    print('classes left, by stage: %s; of these carrying a certificate: %d' % ({name: len(v['left']) for name, v in left.items()}, clash))
except FileNotFoundError:
    print('cover-left.json not found: the lists of classes left were not checked')
print('%s   (%.0f s)' % ('ALL CHECKS PASSED' if bad_unit + bad_class + bad_frac + dup == 0 else 'FAILURES', time.time() - t0))
