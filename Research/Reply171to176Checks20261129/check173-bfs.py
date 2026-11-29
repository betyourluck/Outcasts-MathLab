# -*- coding: utf-8 -*-
"""Contract-free, 2026-11-29.  The graph search of >>86 section 4 for the small examples of >>173:
start at the least non-residue prime, every odd t with A(q) t^2 < 3p, every divisor of x^2 in both types;
a failing source passes every non-residue prime factor of x to the queue.  Reports the first success by depth.
usage: python check173-bfs.py p [p ...]"""
import sys, time
from fractions import Fraction
import sympy
sys.stdout.reconfigure(encoding='utf-8')
def A(q): return q if q % 4 == 3 else 3 * q
def nr(q, p): return pow(q, (p - 1) // 2, p) == p - 1
def source(p, c):
    x = (p + c) // 4; inv4 = pow(4, -1, c); f = sympy.factorint(x)
    tI = (-inv4) % c; tII = (-p * inv4) % c
    ds = [(1, 1)]
    for r, e in f.items():
        ds = [(a * pow(r, i, c) % c, b * r**i) for a, b in ds for i in range(2 * e + 1)]
    wI = next((b for a, b in ds if a == tI), None); wII = next((b for a, b in ds if a == tII), None)
    return f, wI, wII
def bfs(p, maxdepth=6):
    root = next(q for q in sympy.primerange(3, 1000) if nr(q, p))
    seen = {root: (0, None)}; layer = [root]; depth = 0; nsrc = 0
    while layer and depth <= maxdepth:
        nxt = []; found = []
        for q in layer:
            a = A(q); t = 1
            while a * t * t < 3 * p:
                c = a * t * t; f, wI, wII = source(p, c); nsrc += 1
                if wI is not None or wII is not None: found.append((q, t, 'I' if wI is not None else 'II', wI if wI is not None else wII, 3 * c < p))
                else:
                    for r in f:
                        if r not in seen and r != p and nr(r, p): seen[r] = (depth + 1, (q, t)); nxt.append(r)
                t += 2
        if found:
            return root, depth, found, len(seen), nsrc, seen
        layer = nxt; depth += 1
    return root, None, [], len(seen), nsrc, seen
for arg in sys.argv[1:]:
    p = int(arg); t0 = time.time()
    root, depth, found, nv, ns, seen = bfs(p)
    print('p=%d: root %d; first success at depth %s; vertices seen %d, sources tried %d   %.1f s' % (p, root, depth, nv, ns, time.time() - t0))
    for q, t, ty, w, lower in found[:6]:
        path = [q]; cur = q
        while seen[cur][1] is not None: cur = seen[cur][1][0]; path.append(cur)
        c = A(q) * t * t; x = (p + c) // 4
        if ty == 'I': m = (4 * w + 1) // c; y = m * (x * x // w) - x; z = p * (m * x - w)
        else: y = p * (x + w) // c; z = p * (x + x * x // w) // c
        ok = Fraction(4, p) == Fraction(1, x) + Fraction(1, y) + Fraction(1, z)
        print('   vertex %d, multiplier %d, Type %s witness %d, %s source, path from the root %s, three fractions %s' % (q, t, ty, w, 'lower' if lower else 'upper', path[::-1], ok))
