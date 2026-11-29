# -*- coding: utf-8 -*-
"""Contract-free, 2026-11-29.  Validation of the seven-equation search of check173-complete.py against the filters
printed in Salez, arXiv:1406.6307, section 3:  S_m = residues r mod m such that the class n = 1 (mod 24), n = r (mod m)
is solved by a polynomial identity (modulus lcm(m, 24)).  Only residues prime to m are compared (the printed sets also
contain residues with a common factor, which are solved through a divisor of n)."""
import sys, math, importlib.util
sys.stdout.reconfigure(encoding='utf-8')
sys.argv = [sys.argv[0], '']          # no lifting when the module below is loaded
src = open('check173-complete.py', encoding='utf-8').read().split('# sanity:')[0]
ns = {}
exec(compile(src.replace("LIFT = [int(x) for x in sys.argv[1].split(',')] if len(sys.argv) > 1 else [17, 23]", "LIFT = []"), 'check173-complete-head', 'exec'), ns)
solve, Tables, check, first_prime = ns['solve'], ns['Tables'], ns['check'], ns['first_prime']
from sympy.ntheory.modular import crt
SALEZ = {5: {0, 2, 3}, 7: {0, 3, 5, 6}, 11: {0, 7, 8, 10}, 13: {0, 5, 6, 8, 11}, 17: {0, 10, 11, 12, 14}, 19: {0, 8, 12, 14, 15, 18},
         23: {0, 7, 10, 11, 15, 17, 19, 20, 21, 22}, 29: {0, 14, 18, 19, 21, 26, 27}, 31: {0, 15, 22, 23, 24, 27, 29, 30}, 37: {0, 5, 15, 18, 22, 23, 29, 32, 35},
         15: {7, 10, 13}}
STAR = {55: {24, 39}, 65: {54, 59}, 77: {46, 72}, 85: {54, 74}, 95: {29, 59, 79, 89}, 99: {61, 79, 94}, 117: {85, 106}, 119: {23, 39, 57, 58, 71, 88, 107, 109}}
def S(m):
    L = m * 24 // math.gcd(m, 24); T = Tables(L); out = set(); bad = 0
    for r in range(1, m):
        if math.gcd(r, m) > 1: continue
        g = math.gcd(m, 24)
        if (r - 1) % g: continue
        R = int(crt([24, m // g if g > 1 else m], [1, r % (m // g if g > 1 else m)])[0]) if g == 1 else next(x for x in range(1, L, 24) if x % m == r)
        s = solve(R, T)
        if s is not None:
            out.add(r); bad += not check(first_prime(R, L, 10**5), s)
    return out, bad
ok = True
for m, want in SALEZ.items():
    got, bad = S(m); w = {r for r in want if math.gcd(r, m) == 1}
    print('S_%d: computed (residues prime to m) %s; printed %s; equal %s; identities failing on a prime %d' % (m, sorted(got), sorted(w), got == w, bad)); ok &= (got == w and bad == 0)
SM = {}
def Sfull(m):
    if m not in SM: SM[m] = S(m)[0]
    return SM[m]
for m, want in STAR.items():
    got = Sfull(m)
    star = {r for r in got if all(not ((r % q) in Sfull(q) or ((r % q) == 0)) for q in range(3, m) if m % q == 0 and q % 2 == 1)}
    w = {r for r in want if math.gcd(r, m) == 1}
    print('S*_%d: computed %s; printed %s; equal %s' % (m, sorted(star), sorted(w), star == w)); ok &= (star == w)
print('all equal: %s' % ok)
