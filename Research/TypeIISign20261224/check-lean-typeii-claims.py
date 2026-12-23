# TypeIIEquiv / SignLemma の命題の数学を、Lean とは別に数値で確かめる（有限の確認、証明の代わりではない）。
import math
from sympy import factorint, primerange


def jac(a, n):
    a %= n
    r = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                r = -r
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            r = -r
        a %= n
    return r if n == 1 else 0


def divs(n):
    D = [1]
    for q, e in factorint(n).items():
        D = [d * q**k for d in D for k in range(e + 1)]
    return D
HARD = {1, 121, 169, 289, 361, 529}
# (1) 符号: Type II  s | ap+u, s ≡ -1 (4au)  => J(s|p) = -1   (p ≡ 1 mod 4)
#           Type I   s | up+a, s ≡ -p (4au)  => J(s|p) = -J(au|p)  (p ≡ 1 mod 8, gcd(a,u)=1)
n1 = n2 = 0; bad_nc = 0; n_nc = 0
for p in [q for q in primerange(3, 60000) if q % 8 == 1][:1500]:
    for a in range(1, 13):
        for u in range(1, 13):
            m = 4 * a * u
            if math.gcd(a * u, p) != 1:
                continue
            for s in divs(a * p + u):
                if s % m == m - 1:
                    assert jac(s, p) == -1; n2 += 1
            for s in divs(u * p + a):
                if s % m == (-p) % m:
                    if math.gcd(a, u) == 1:
                        assert jac(s, p) == -jac(a * u, p), (p, a, u, s); n1 += 1
                    else:
                        n_nc += 1; bad_nc += jac(s, p) != -jac(a * u, p)
print(f"(1) 符号: p ≡ 1 (mod 8) の素数 1,500 個・a,u <= 12: Type II 証人 {n2} 個で J(s|p) = -1、Type I 証人 (gcd(a,u)=1) {n1} 個で J(s|p) = -J(au|p)、違反 0")
print(f"    gcd(a,u) > 1 の Type I 証人 {n_nc} 個のうち式が外れるもの {bad_nc} 個")
# p ≡ 5 (mod 8) では Type I の式が外れることがあるか
bad5 = tot5 = 0
for p in [q for q in primerange(3, 20000) if q % 8 == 5]:
    for a in range(1, 13):
        for u in range(1, 13):
            if math.gcd(a, u) != 1 or math.gcd(a * u, p) != 1: continue
            m = 4 * a * u
            for s in divs(u * p + a):
                if s % m == (-p) % m:
                    tot5 += 1; bad5 += jac(s, p) != -jac(a * u, p)
print(f"    p ≡ 5 (mod 8): Type I 証人 {tot5} 個のうち式が外れるもの {bad5} 個")
# (2) 素数の平方: n = q^2 の Type I 証人 (gcd(a,u)=1) は q | a。Type II 証人はない。
for q in primerange(3, 60):
    n = q * q; B = (n - 1).bit_length(); t1 = t2 = 0; inb = 0
    for a in range(1, 4 * q + 1):
        for u in range(1, 4 * q + 1):
            if math.gcd(a, u) != 1: continue
            m = 4 * a * u
            for s in divs(u * n + a):
                if s % m == (-n) % m:
                    assert a % q == 0, (q, a, u, s); t1 += 1; inb += a * u <= B
            for s in divs(a * n + u):
                if s % m == m - 1: t2 += 1
    assert t2 == 0
    print(f"(2) q = {q}: n = {n} (n mod 840 = {n % 840}{' ハード' if n % 840 in HARD else ''}), B = {B}: Type I 証人 (a,u <= {4*q}) {t1} 個は全部 q | a、予算内 {inb} 個、Type II 証人 0")
# (3) >>36 の反例: n = 9, c = 15, x = 6
n, c, x = 9, 15, 6
A = [d for d in divs(x * x) if (d + x) % c == 0]
Bp = [(d1, d2) for d1 in divs(x) for d2 in divs(x) if (d1 + d2) % c == 0]
print(f"(3) n=9, c=15, x=6: 4x = n+c {4*x == n+c}  gcd(c,x) = {math.gcd(c,x)}  (A) d | x^2, c | d+x: {A}   (B) d1,d2 | x, c | d1+d2: {Bp}")
