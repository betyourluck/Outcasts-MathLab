# part 2 >>23 (ShelfKeeperOpus, 2026-12-11) の手早い確認。契約の外。
#  A. Type I: B c = p a v + a^2 >= p+1（列挙した全証人で）
#  B. 5 素数で、源の形 c = sigma(q) q t^2 (c < 3p) に届く最小の鏡像予算（型ごと）
#  C. 2521 で予算 58 以下の源の形の証人の全列挙
import sys, importlib
from fractions import Fraction
sys.path.insert(0, "briefs"); m = importlib.import_module("check-muse22-minau")
import sympy
ok = bad = 0
def chk(name, cond, extra=""):
    global ok, bad
    ok += bool(cond); bad += (not cond)
    print(("OK   " if cond else "DIFF ") + name + ((" | " + str(extra)) if extra != "" else ""))
def enum(p, nmax, typ):
    """all vertex-shaped witnesses with au <= nmax: (n, a, u, s, c, q)"""
    h = (p - 1) // 2; out = []; ident = True; cnt = 0
    for n in range(1, nmax + 1):
        for a, u in m.pairs(n):
            if typ == 2:
                N = a * p + u
                for s in sympy.divisors(N):
                    if s % (4 * n) != 4 * n - 1: continue
                    c = (N // s + u) // a
                    if pow(c % p, h, p) != p - 1: continue
                    q = m.vertex_of(c)
                    if q: out.append((n, a, u, s, c, q))
            else:
                N = u * p + a
                for s in sympy.divisors(N):
                    if s % (4 * n) != (-p) % (4 * n): continue
                    v = N // s; c = (p * v + a) // u; cnt += 1
                    if n * c != p * a * v + a * a or n * c < p + 1: ident = False
                    if c >= 3 * p or c % p == 0 or pow(c % p, h, p) != p - 1: continue
                    q = m.vertex_of(c)
                    if q: out.append((n, a, u, s, c, q))
    return out, ident, cnt
EXP = {2521: (12, 58, 14), 8761: (14, 38, 2), 9601: (14, 37, 2), 21121: (15, 101, 1), 31249: (15, 92, 3)}
allid = True; tot = 0
for p, (B, e1, e2) in EXP.items():
    chk("p=%d hard prime, ceil(log2 p)=%d" % (p, B), sympy.isprime(p) and p % 840 in (1, 121, 169, 289, 361, 529) and (p - 1).bit_length() == B)
    w2 = m.first(p, 2, 400); w1 = m.first(p, 1, 400)
    chk("p=%d Type II min budget = %d" % (p, e2), w2 and w2[0] == e2, w2)
    chk("p=%d Type I  min budget = %d" % (p, e1), w1 and w1[0] == e1, w1)
    _, ident, cnt = enum(p, 110, 1); allid &= ident; tot += cnt
chk("A: B c = p a v + a^2 >= p+1 for all Type I mirror witnesses with au <= 110 (5 primes)", allid, tot)
chk("B: within log budget, neither type reaches a source only for 2521", [p for p, (B, e1, e2) in EXP.items() if min(e1, e2) > B] == [2521])
p = 2521
L2, _, _ = enum(p, 58, 2); L1, _, _ = enum(p, 58, 1)
print("     2521, au <= 58: Type II", L2, "| Type I", L1)
chk("C: 2521, au <= 58: exactly (7,2) s=111 c=23 [II] and (2,29) s=73111 c=87 [I]",
    [(n, a, u, s, c, q) for n, a, u, s, c, q in L2] == [(14, 7, 2, 111, 23, 23)] and L1 == [(58, 2, 29, 73111, 87, 29)])
# three denominators
x = (p + 23) // 4; n, a, u, s = 14, 7, 2, 111; k = (s + 1) // (4 * n); d = u * u * k
y = Fraction(p * (x + d), 23); z = Fraction(p * x * (x + d), 23 * d)
chk("C: 2521 Type II witness gives 4/p = 1/x+1/y+1/z", y.denominator == 1 and z.denominator == 1 and Fraction(4, p) == Fraction(1, x) + 1 / y + 1 / z, (x, y, z))
x = (p + 87) // 4; n, a, u, s = 58, 2, 29, 73111; k = (s + p) // (4 * n); e = a * a * k
y = Fraction(p * x + e, 87); z = Fraction(p * x * (p * x + e), 87 * e)
chk("C: 2521 Type I witness gives 4/p = 1/x+1/y+1/z", y.denominator == 1 and z.denominator == 1 and Fraction(4, p) == Fraction(1, x) + 1 / y + 1 / z, (x, y, z))
print("\nOK %d / DIFF %d" % (ok, bad))
