# -*- coding: utf-8 -*-
"""Contract-free, 2026-11-29.  The cover of the root-13 classes by the seven equations (cover7_engine.py):
0. validation against the filter sets printed by Salez (section 3);
1. the chain of >>173 / >>174:  10,800 classes mod M -> 4 -> (x19) 10 -> (x17) 46, with one certificate per covered class;
2. the lifts of >>176: the 46 classes split by 23, by 29, by 71 (with and without the cap F <= 5000 in (15d)), and 23 then 29.
Every certificate is checked twice: the congruences on the class, and exact fractions on a prime of the class.
Output: cover-certificates.jsonl (one line per covered class), cover-left.json (the classes left at every stage).
usage: python check176-cover.py [stages, default 012]"""
import sys, json, math, time
import sympy
from sympy.ntheory.modular import crt
sys.stdout.reconfigure(encoding='utf-8')
sys.path.insert(0, '.')
from cover7_engine import Engine, class_holds, fractions_hold, first_prime
t0 = time.time()
ST = sys.argv[1] if len(sys.argv) > 1 else '012'
M = 2**5 * 3**2 * 5**2 * 7 * 11 * 13
CERT = []; LEFT = {}
def stage(label, classes, L, fcap=None, keep=True):
    eng = Engine(L, fcap=fcap)
    sol = eng.cover(classes)
    left = sorted(R for R in classes if R not in sol)
    by = {}; bad = 0
    for R, s in sol.items():
        by[s[0]] = by.get(s[0], 0) + 1
        ok = class_holds(R, L, s) and fractions_hold(first_prime(R, L), s)
        bad += not ok
        if keep: CERT.append({'stage': label, 'L': L, 'R': R, 'eq': s[0], 'k': list(s[1])})
    if keep: LEFT[label] = {'L': L, 'left': left}
    print('%s: modulus %d, classes %d, covered %d %s, left %d; certificates failing a check: %d   %.0f s' % (label, L, len(classes), len(sol), sorted(by.items()), len(left), bad, time.time() - t0), flush=True)
    return left
def lift(classes, L, P):
    return [R + j * L for R in classes for j in range(P) if (R + j * L) % P]
if '0' in ST:
    SALEZ = {5: {2, 3}, 7: {3, 5, 6}, 11: {7, 8, 10}, 13: {5, 6, 8, 11}, 17: {10, 11, 12, 14}, 19: {8, 12, 14, 15, 18}, 23: {7, 10, 11, 15, 17, 19, 20, 21, 22},
             29: {14, 18, 19, 21, 26, 27}, 31: {15, 22, 23, 24, 27, 29, 30}, 37: {5, 15, 18, 22, 23, 29, 32, 35}, 15: {7, 13}}
    STAR = {55: {24, 39}, 65: {54, 59}, 77: {46, 72}, 85: {54, 74}, 95: {29, 59, 79, 89}, 99: {61, 79, 94}, 117: {85, 106}, 119: {23, 39, 57, 58, 71, 88, 107, 109}}
    SM = {}
    def S(m):
        if m in SM: return SM[m]
        L = m * 24 // math.gcd(m, 24)
        cls = {}
        for R in range(1, L, 24):
            if math.gcd(R, L) == 1: cls[R] = R % m
        sol = Engine(L).cover(list(cls))
        assert all(class_holds(R, L, s) and fractions_hold(first_prime(R, L, 10**5), s) for R, s in sol.items())
        SM[m] = {cls[R] for R in sol}
        return SM[m]
    ok = True
    for m, want in SALEZ.items(): ok &= (S(m) == want)
    for m, want in STAR.items():
        star = {r for r in S(m) if all(not ((r % q) in S(q) or (r % q) == 0) for q in range(3, m) if m % q == 0 and q % 2 == 1)}
        ok &= (star == want)
    print('0. the engine reproduces the 19 printed sets S_5..S_37, S_15, S*_55..S*_119 (residues prime to m): %s   %.0f s' % (ok, time.time() - t0), flush=True)
if '1' in ST or '2' in ST:
    allc = []
    for a in range(1, 288, 24):
        for b in [r for r in range(25) if r % 5 in (1, 4)]:
            for c7 in (1, 2, 4):
                for c11 in (1, 3, 4, 5, 9):
                    for c13 in (2, 5, 6, 7, 8, 11):
                        allc.append(int(crt([288, 25, 7, 11, 13], [a, b, c7, c11, c13])[0]))
    l4 = stage('M', sorted(allc), M)
    l10 = stage('19M', lift(l4, M, 19), 19 * M)
    L46 = 17 * 19 * M
    l46 = stage('17*19M', lift(l10, 19 * M, 17), L46)
    tab = {}
    for R in l46: tab.setdefault((R % M, R % 19), []).append(R % 17)
    print('   the 46 classes, as (p mod M, p mod 19): residues mod 17')
    for k in sorted(tab): print('      %s: %s' % (k, sorted(tab[k])))
    json.dump({'M': M, 'L': L46, 'classes': l46}, open('cover-46.json', 'w'))
if '2' in ST:
    def qr(a, P): return pow(a, (P - 1) // 2, P) == 1
    l23 = stage('23*17*19M', lift(l46, L46, 23), 23 * L46)
    print('   left after 23: %d, of these quadratic residues mod 23: %d' % (len(l23), sum(1 for R in l23 if qr(R % 23, 23))), flush=True)
    l29 = stage('29*17*19M', lift(l46, L46, 29), 29 * L46)
    print('   left after 29: %d, of these quadratic residues mod 29: %d' % (len(l29), sum(1 for R in l29 if qr(R % 29, 29))), flush=True)
    l71 = stage('71*17*19M', lift(l46, L46, 71), 71 * L46)
    l71c = stage('71*17*19M with F <= 5000 in (15d)', lift(l46, L46, 71), 71 * L46, fcap=5000, keep=False)
    print('   left after 71: %d without a cap, %d with the cap; quadratic residues mod 71 among the uncapped: %d' % (len(l71), len(l71c), sum(1 for R in l71 if qr(R % 71, 71))), flush=True)
    extra = sorted(set(l71c) - set(l71))
    if extra:
        e = Engine(71 * L46); s = e.cover(extra)
        print('   the %d classes covered only without the cap: certificates %s' % (len(extra), sorted({(v[0], v[1]) for v in s.values()})), flush=True)
    l2329 = stage('29*23*17*19M', lift(l23, 23 * L46, 29), 29 * 23 * L46)
    print('   23 then 29: %d classes in all (%d lifts of the %d left after 23), left %d = %.1f%% covered' % (len(l46) * 22 * 28, len(l23) * 28, len(l23), len(l2329), 100 * (1 - len(l2329) / (len(l46) * 22 * 28))), flush=True)
with open('cover-certificates.jsonl', 'w', newline='\n') as f:
    for c in CERT: f.write(json.dumps(c) + '\n')
json.dump(LEFT, open('cover-left.json', 'w'))
print('certificates written: %d; stages: %s   %.0f s' % (len(CERT), list(LEFT), time.time() - t0))
