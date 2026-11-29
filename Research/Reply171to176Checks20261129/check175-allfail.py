# -*- coding: utf-8 -*-
"""Contract-free, 2026-11-29.  The question of >>175 with its hypothesis imposed.
Inputs: the control of >>175 (check175-control-inputs.json: 46 classes, p and Y prime, W in the failure table), smallest p first.
For each input the root 13 is scanned over ALL lower sources (3*39*t^2 < p) and the child Y over its lower sources;
the inputs where every one fails are kept, and for those the window vertices succeeding at multiplier 1 with product
s t <= ceil(log2 p) are listed with their distance from the root (edges inside the window).
usage: python check175-allfail.py [N inputs, default 250]"""
import sys, json, math, time
import sympy
sys.stdout.reconfigure(encoding='utf-8')
t0 = time.time()
N = int(sys.argv[1]) if len(sys.argv) > 1 else 250
def A(q): return q if q % 4 == 3 else 3 * q
def nr(q, p): return pow(q, (p - 1) // 2, p) == p - 1
def J(a, n):
    a %= n; r = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5): r = -r
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3: r = -r
        a %= n
    return r if n == 1 else 0
def icbrt(n):
    r = int(round(n ** (1 / 3)))
    while (r + 1) ** 3 <= n: r += 1
    while r ** 3 > n: r -= 1
    return r
def source(p, c):
    x = (p + c) // 4; inv4 = pow(4, -1, c)
    tI = (-inv4) % c; tII = (-p * inv4) % c
    ds = [1]
    for r, e in sympy.factorint(x).items():
        pw = [1]; rc = r % c
        for _ in range(2 * e): pw.append(pw[-1] * rc % c)
        ds = [a * b % c for a in ds for b in pw]
    s = set(ds)
    return tI in s or tII in s
def first_success(p, a):
    t = 1; n = 0
    while 3 * a * t * t < p:
        n += 1
        if source(p, a * t * t): return t, n
        t += 2
    return None, n
PR = list(sympy.primerange(5, 20000))
def budget_solutions(p, W, B):
    out = []
    for b in W:
        c = A(b); X = (p + c) // 4; pm = p % c
        for s in range(1, B + 1):
            t = (-pm * s) % c
            if 0 < t and s * t <= B and math.gcd(s, t) == 1 and X % (s * t) == 0: out.append((s * t, b, s, t, 'I'))
        if c <= B + 1:
            for s in range(1, c):
                t = c - s
                if s * t <= B and math.gcd(s, t) == 1 and X % (s * t) == 0: out.append((s * t, b, s, t, 'II'))
    return sorted(out)
inputs = sorted(json.load(open('check175-control-inputs.json')))[:N]
print('inputs: %d, p from %d to %d' % (len(inputs), inputs[0], inputs[-1]), flush=True)
kept = []; firsts = []
for i, p in enumerate(inputs):
    Y = (p + 39) // 40
    t, n = first_success(p, 39)
    if t is not None: firsts.append(t); continue
    ty, ny = first_success(p, A(Y))
    if ty is not None: continue
    W = [b for b in PR if b <= icbrt(p) and nr(b, p)]; B = math.ceil(math.log2(p))
    direct = {b for b in W if b != 13 and J(-39, b) == -1}
    sols = budget_solutions(p, W, B)
    def dist(b):
        if b in direct: return 1
        if any(c != b and J(-A(c), b) == -1 for c in direct): return 2
        return 3
    dd = sorted({dist(b) for pr, b, s, t2, ty2 in sols})
    kept.append({'p': p, 'root_sources': n, 'child_sources': ny, 'budget': B, 'solutions': [(pr, b, '%d/%d' % (s, t2), ty2, dist(b)) for pr, b, s, t2, ty2 in sols]})
    print('   all fail: p=%d (root %d sources, child %d); budget %d; solutions (product, vertex, s/t, type, edges): %s   %.0f s' % (p, n, ny, B, kept[-1]['solutions'], time.time() - t0), flush=True)
fs = sorted(firsts)
print('inputs %d; root succeeds at some lower source: %d (first success: median t %d, largest t %d); root and child fail everywhere: %d' % (len(inputs), len(firsts), fs[len(fs) // 2], fs[-1], len(kept)))
nos = [k['p'] for k in kept if not k['solutions']]
mn = [k['solutions'][0][0] for k in kept if k['solutions']]
d1 = sum(1 for k in kept if k['solutions'] and min(s[4] for s in k['solutions']) == 1)
d2 = sum(1 for k in kept if k['solutions'] and min(s[4] for s in k['solutions']) == 2)
print('of the %d: without a budget solution in the window: %s; smallest products %s; nearest budget solution one edge from the root: %d, two edges: %d' % (len(kept), nos, sorted(mn), d1, d2))
json.dump(kept, open('check175-allfail.json', 'w'))
print('%.0f s' % (time.time() - t0))
