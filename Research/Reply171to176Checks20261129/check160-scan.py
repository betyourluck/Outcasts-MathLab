# -*- coding: utf-8 -*-
"""Contract-free re-run of the scan of >>160, 2026-11-25.
Exceptional branch of >>156: p in a hard class, least non-residue prime 13, p = 9 (mod 32), p = 2 (mod 13),
the source (13, t=1) fails in both types, m = (p+39)/16 has a prime factor q = 7 (mod 156).
Counted: pairs (p,q) below LIMIT; pairs where the root 13 and q have every LOWER source (3c < p) failing;
for those, U (non-residue primes b with b^3 <= p), S (root and its direct children in U), T_K, P_K of >>158 for K = 1, 13.
usage: python check160-scan.py [LIMIT]   (default 2*10^10)
"""
import sys, time, math, json
import sympy
from sympy.ntheory.modular import crt
sys.stdout.reconfigure(encoding='utf-8')
t0=time.time()
LIMIT=int(float(sys.argv[1])) if len(sys.argv)>1 else 2*10**10
HARD=[1,121,169,289,361,529]
def A(q): return q if q%4==3 else 3*q
def nr(q,p): return pow(q,(p-1)//2,p)==p-1
FAC={}
def fac(x):
    f=FAC.get(x)
    if f is None: f=FAC[x]=sympy.factorint(x)
    return f
def dsq(f):
    out=[1]
    for r,e in f.items(): out=[a*r**k for a in out for k in range(2*e+1)]
    return out
def succ(p,q,t):
    c=A(q)*t*t; x=(p+c)//4
    for d in dsq(sympy.factorint(x)):
        if (d+p*x)%c==0 or (d+x)%c==0: return True
    return False
def lower_all_fail(p,q):
    a=A(q); t=1
    while 3*a*t*t<p:
        if succ(p,q,t): return False
        t+=2
    return True
def edge(p,a,b):
    Aa=A(a)
    for t in range(1,b,2):
        if Aa*t*t>=3*p: break
        if (p+Aa*t*t)%b==0: return t
    return None
SMALL=list(sympy.primerange(3,3000))
def window(p): return [b for b in SMALL if b**3<=p and nr(b,p)]
SQF=[1,2,3,5,6,7,10,11,13]
def typeII_k(p,b,K):
    x=(p+b)//4
    for k in SQF:
        if k>K: break
        if x%k: continue
        y=x//k; divs=[1]
        for r,e in fac(y).items(): divs=[a*r**i for a in divs for i in range(e+1)]
        for s in sorted(divs):
            if s*s>y: break
            if (s+y//s)%b==0: return (k,s,y//s)
    return None
M=105*32*13
res=sorted(int(crt([105,32,13],[r%105,9,2])[0]) for r in HARD)
assert LIMIT<=2999**3
nprime=0; nfail=0; pairs=[]; rows=[]
kmax=LIMIT//M+1
for k in range(kmax):
    if k%100000==0 and k: print('   ... k=%d/%d  pairs so far %d, both-fail %d   %.0f s'%(k,kmax,len(pairs),len(rows),time.time()-t0),flush=True)
    for r in res:
        p=k*M+r
        if p>=LIMIT or p<1000 or not sympy.isprime(p) or nr(11,p): continue
        nprime+=1
        if succ(p,13,1): continue
        nfail+=1
        m=(p+39)//16
        qs=[q for q in sympy.factorint(m) if q%156==7]
        for q in qs:
            pairs.append((p,q))
            if not lower_all_fail(p,13) or not lower_all_fail(p,q): continue
            FAC.clear()
            U=window(p); assert 13 in U
            S={13}|{b for b in U if b!=13 and edge(p,13,b) is not None}
            row={'p':p,'q':q,'U':len(U),'S':len(S)}
            for K in (1,13):
                T={b for b in U if b%4==3 and typeII_k(p,b,K) is not None}
                P=set(T)|{a for a in U if any(a!=b and edge(p,a,b) is not None for b in T)}
                row['T%d'%K]=len(T); row['P%d'%K]=len(P); row['SP%d'%K]=len(S&P)
            rows.append(row)
print('limit %d: primes in the classes %d, source (13,1) fails %d'%(LIMIT,nprime,nfail))
print('exceptional pairs (p,q): %d  (primes: %d)'%(len(pairs),len({p for p,q in pairs})))
print('pairs with root and q failing at every lower source: %d  (primes: %d)'%(len(rows),len({r['p'] for r in rows})))
for K in (1,13):
    print('K=%d: pairs with S & P_K empty: %d;  min |S & P_K| = %s;  pairs with |S|+|P_K| > |U|: %d;  pairs with T_K empty: %d'%(
        K,sum(r['SP%d'%K]==0 for r in rows),min((r['SP%d'%K] for r in rows),default=None),
        sum(r['S']+r['P%d'%K]>r['U'] for r in rows),sum(r['T%d'%K]==0 for r in rows)))
below=[r for r in rows if r['p']<10**8]
print('below 10^8:',below)
print('rows where the counting bound fails for K=1:',[r for r in rows if r['S']+r['P1']<=r['U']])
print('distribution of |T_1|:',sorted({r['T1']:sum(1 for s in rows if s['T1']==r['T1']) for r in rows}.items()))
json.dump({'limit':LIMIT,'nprime':nprime,'nfail':nfail,'pairs':pairs,'rows':rows},open('briefs/check160-scan-%d.json'%LIMIT,'w'))
print('%.0f s'%(time.time()-t0))
