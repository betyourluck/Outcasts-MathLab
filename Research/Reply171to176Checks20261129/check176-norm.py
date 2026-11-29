# -*- coding: utf-8 -*-
"""Contract-free, 2026-11-29.  The lifts of >>176 with and without the coprimality conditions listed there
(norm=True in cover7_engine.py), to locate the difference at the split by 71.
usage: python check176-norm.py"""
import sys, json, time, math
sys.stdout.reconfigure(encoding='utf-8')
sys.path.insert(0, '.')
from cover7_engine import Engine, class_holds, fractions_hold, first_prime
t0 = time.time()
d = json.load(open('cover-46.json')); L46 = d['L']; c46 = d['classes']
def lift(classes, L, P): return [R + j * L for R in classes for j in range(P) if (R + j * L) % P]
def run(label, classes, L, **kw):
    sol = Engine(L, **kw).cover(classes)
    bad = sum(1 for R, s in sol.items() if not (class_holds(R, L, s) and fractions_hold(first_prime(R, L), s)))
    left = sorted(R for R in classes if R not in sol)
    print('%s: classes %d, left %d, certificates failing a check %d   %.0f s' % (label, len(classes), len(left), bad, time.time() - t0), flush=True)
    return left, sol
out = {}
for P in (23, 29, 71):
    cl = lift(c46, L46, P); L = P * L46
    a, sa = run('split by %d, as here' % P, cl, L)
    b, sb = run('split by %d, with the coprimality conditions of >>176' % P, cl, L, norm=True)
    out[P] = (a, b)
    if P == 71:
        c, sc = run('split by 71, coprimality conditions and F <= 5000 in (15d)', cl, L, norm=True, fcap=5000)
        only = sorted(set(b) - set(a))
        kinds = {}
        for R in only:
            s = sa[R]; kinds[s[0]] = kinds.get(s[0], 0) + 1
        print('   classes covered here but left under the coprimality conditions: %d, by equation %s' % (len(only), sorted(kinds.items())))
        ex = {}
        for R in only: ex.setdefault(sa[R], []).append(R)
        for s, Rs in sorted(ex.items(), key=lambda kv: -len(kv[1]))[:8]:
            name, k = s
            g = {'14a': math.gcd(k[0], k[1]) * math.gcd(k[1], k[2]), '14b': math.gcd(k[0], k[1]), '15a': math.gcd(k[0], k[1]), '15b': math.gcd(k[0], k[1]), '15d': math.gcd(k[0], k[1])}.get(name, 1)
            p = first_prime(Rs[0], L)
            print('      %s %s (gcd %d): %d classes, e.g. R = %d, first prime %d, fractions %s' % (name, k, g, len(Rs), Rs[0], p, fractions_hold(p, s)))
        capped_only = sorted(set(c) - set(b))
        print('   left only because of the cap (with the coprimality conditions): %d, certificates %s' % (len(capped_only), sorted({sb[R] for R in capped_only})))
a23, b23 = out[23]
l2, s2 = run('23 then 29, as here', lift(a23, 23 * L46, 29), 29 * 23 * L46)
l2n, s2n = run('23 then 29, with the coprimality conditions', lift(b23, 23 * L46, 29), 29 * 23 * L46, norm=True)
print('%.0f s' % (time.time() - t0))
