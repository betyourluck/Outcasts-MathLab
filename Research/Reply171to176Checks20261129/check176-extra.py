# -*- coding: utf-8 -*-
"""Contract-free, 2026-11-29.  Small statements of >>176 and the example for the (C, D) > 1 certificates."""
import sys, math
from fractions import Fraction
import sympy
sys.stdout.reconfigure(encoding='utf-8')
sys.path.insert(0, '.')
from cover7_engine import class_holds, fractions_hold, first_prime
M = 7207200
four = [1554001, 2995441, 3956401, 5397841]
inv = [pow(R, -1, M) for R in four]
print('inverses mod M of the four classes: %s; mod 13: %s; covered by (15d) (C,D,F) = (1,13,11): %s; 11 | p^2 + 52 on them: %s' % (
    inv, [r % 13 for r in inv], [class_holds(r, M, ('15d', (1, 13, 11))) for r in inv], [(r * r + 52) % 11 == 0 for r in inv]))
print('   exact fractions on a prime of each inverse class: %s' % [fractions_hold(first_prime(r, M), ('15d', (1, 13, 11))) for r in inv])
print('for p = 7 (mod 13), p = 1 (mod 4): (15d) with C = 1, D = 13 needs F = -p (mod 52), i.e. F = %d (mod 52)' % ((-7 * 27 + 0) % 52 if False else next(F for F in range(52) if F % 13 == (-7) % 13 and F % 4 == 3)))
# the three certificates with (C, D) > 1 found at the split by 71
f = 4 * 11 * 46 * 2 - 1
print('(14a) (B,C,D) = (11,46,2): f = %d = %s; residue p = %d (mod f)' % (f, sympy.factorint(f), (-11 * pow(46, -1, f)) % f))
p = (-11 * pow(46, -1, f)) % f
while not (sympy.isprime(p) and p % 840 in (1, 121, 169, 289, 361, 529)): p += f
A = (11 + 46 * p) // f
print('   smallest prime of the six classes mod 840 on it: p = %d, A = %d, 4/p = 1/%d + 1/%d + 1/%d: %s' % (p, A, 22 * A, 1012 * p, 92 * p * A, Fraction(4, p) == Fraction(1, 22 * A) + Fraction(1, 1012 * p) + Fraction(1, 92 * p * A)))
print('   in the letters of Elsholtz-Tao (x, y, z) = (abd, acd p, bcd p): (a, b, c, d) = (11, %d, 46, 2), gcd(c, d) = 2, gcd(a, b) = %d, gcd(b, c) = %d' % (A, math.gcd(11, A), math.gcd(A, 46)))
for k in ((6, 39, 71), (34, 26, 7455)):
    C, D, F = k; m = 4 * C * D
    print('(15d) (C,D,F) = %s: 4CD = %d = %s, F = %s, gcd(C,D) = %d, gcd(F,4CD) = %d' % (k, m, sympy.factorint(m), sympy.factorint(F), math.gcd(C, D), math.gcd(F, m)))
# the normalisation of Proposition 1 of Salez applied to the example p = 124489:
# X1 = p x1, X2 = p x2, X3 = x3; D = gcd(x1, x2, x3); A = gcd(x2', x3'), B = gcd(x3', x1'), C = gcd(x1', x2')
p = 124489; A0 = 1415
x1, x2, x3 = 1012, 92 * A0, 22 * A0
assert Fraction(4, p) == Fraction(1, p * x1) + Fraction(1, p * x2) + Fraction(1, x3)
Dn = math.gcd(x1, math.gcd(x2, x3)); y1, y2, y3 = x1 // Dn, x2 // Dn, x3 // Dn
An, Bn, Cn = math.gcd(y2, y3), math.gcd(y3, y1), math.gcd(y1, y2)
print('Proposition 1 on (x1, x2, x3) = (%d, %d, %d): D = %d, (A, B, C) = (%d, %d, %d); pairwise gcds of A, B, C: %s; gcd(C, D) = %d; 4ABCD = A + B + pC: %s' % (
    x1, x2, x3, Dn, An, Bn, Cn, (math.gcd(An, Bn), math.gcd(Bn, Cn), math.gcd(An, Cn)), math.gcd(Cn, Dn), 4 * An * Bn * Cn * Dn == An + Bn + p * Cn))
