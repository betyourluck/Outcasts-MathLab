# ボード項目 6（part 2 >>45 の K_d 版）の規模ごとの測定を、別の標本・別の実装で測る。契約の外の探索。
# 定義は check-p2-41-columns.py の箱全体（C）と同じ。素因数分解は WSL の GNU factor。
#   B = ceil(log2 p)。枝 = B 以下の素数が全部平方剰余のハード素数。
#   標本 = [10^k, 2^B] の枝の素数から無作為に SIZE 個（k = 8, 9 は全数を列挙してから抽出、k >= 10 は無作為な候補から）。
# 出力: K_d (d >= 5) が全部埋まる d がない / 全欄が埋まる d がない / 実際の欄が全部の d で空 / 証人なし。
# usage: python -I check-board6-scale.py K [SIZE] [SEED]
import sys, math, os, subprocess, json, random
import numpy as np
from sympy import isprime, primerange, factorint, jacobi_symbol, totient

K = int(sys.argv[1]); SIZE = int(sys.argv[2]) if len(sys.argv) > 2 else 1500
SEED = int(sys.argv[3]) if len(sys.argv) > 3 else 20270102
HARD = (1, 121, 169, 289, 361, 529)
LO = 10 ** K; B = (LO).bit_length() if LO & (LO - 1) else LO.bit_length() - 1
B = math.ceil(math.log2(LO)) if LO & (LO - 1) else LO.bit_length()  # B of p just above 10^k
HI = 2 ** B
assert (LO + 1 - 1).bit_length() == B and HI > LO
QR_PRIMES = [q for q in primerange(11, B + 1)]
rng = np.random.default_rng(SEED + K)
random.seed(SEED + K)

def qr_table(q):
    t = np.zeros(q, dtype=bool)
    for x in range(1, q):
        t[x * x % q] = True
    return t
TAB = {q: qr_table(q) for q in QR_PRIMES}

def filt(cand):
    for q in QR_PRIMES:
        cand = cand[TAB[q][cand % q]]
    return cand

def sample():
    klo, khi = LO // 840, HI // 840
    found = set()
    if khi - klo < 5 * 10 ** 7:
        ks = np.arange(klo, khi + 1, dtype=np.int64)
        for h in HARD:
            c = filt(ks * 840 + h)
            found.update(int(p) for p in c if LO <= p <= HI and isprime(int(p)))
        allp = sorted(found)
        print('branch primes in [10^%d, 2^%d]: %d (all enumerated)' % (K, B, len(allp)))
        return sorted(random.sample(allp, min(SIZE, len(allp))))
    tried = 0
    while len(found) < SIZE:
        ks = rng.integers(klo, khi, 4_000_000, dtype=np.int64)
        hs = np.array(HARD, dtype=np.int64)[rng.integers(0, 6, len(ks))]
        c = filt(ks * 840 + hs); tried += len(ks)
        for p in c:
            p = int(p)
            if LO <= p <= HI and isprime(p):
                found.add(p)
                if len(found) >= SIZE:
                    break
    print('random candidates tried %d' % tried)
    return sorted(found)

def wsl_factor(nums):
    here = os.path.dirname(os.path.abspath(__file__))
    fin = os.path.join(here, 'board6-tmp-%d.in' % K)
    with open(fin, 'w', newline='\n') as f:
        f.write('\n'.join(map(str, nums)) + '\n')
    drive = fin[0].lower(); wpath = '/mnt/' + drive + fin[2:].replace('\\', '/')
    out = subprocess.run(['wsl.exe', '-e', 'bash', '-c', 'factor < "%s"' % wpath], capture_output=True, text=True, check=True).stdout
    os.remove(fin)
    res = {}
    for line in out.splitlines():
        a, b = line.split(':')
        fac = {}
        for q in b.split():
            fac[int(q)] = fac.get(int(q), 0) + 1
        n = int(a); chk = 1
        for q, e in fac.items():
            chk *= q ** e
        assert chk == n
        res[n] = fac
    assert len(res) == len(set(nums))
    return res

ps = sample()
print('K', K, 'B', B, 'range [10^%d, 2^%d]' % (K, B), 'sample', len(ps), 'seed', SEED + K)
pairs = [(a, u) for a in range(1, B + 1) for u in range(1, B // a + 1) if math.gcd(a, u) == 1]
ds = [d for d in range(3, B + 1, 2) if all(e == 1 for e in factorint(d).values())]
dpr = {d: list(factorint(d)) for d in ds}
assert all((p - 1).bit_length() == B for p in ps)
fac = wsl_factor([a * p + u for p in ps for a, u in pairs])
print('pairs', len(pairs), 'ds', len(ds), 'factored', len(fac))

rows = []
for p in ps:
    assert p % 840 in HARD and all(jacobi_symbol(q, p) == 1 for q in primerange(2, B + 1))
    resid = {}; W = 0
    for a, u in pairs:
        mod = 4 * a * u
        f = fac[a * p + u]
        prods = {1}
        for q in f:
            if q > B:
                prods |= {x * q % mod for x in prods}
        resid[(a, u)] = prods
        # 証人の総数（奇数の約数 s で s ≡ -1 mod 4au）
        dv = [1]
        for q, e in f.items():
            if q != 2:
                dv = [x * pow(q, k, mod) % mod for x in dv for k in range(e + 1)]
        W += sum(1 for x in dv if x == mod - 1)
    full, rfull, hit = [], [], []
    for d in ds:
        C = {t: 0 for t in range(1, d) if math.gcd(t, d) == 1}
        for a, u in pairs:
            if math.gcd(a * u, d) != 1:
                continue
            mod = 4 * a * u
            if (-pow(d, -1, mod)) % mod in resid[(a, u)]:
                C[(-u * pow(a, -1, d)) % d] += 1
        Kd = [t for t in C if all(jacobi_symbol(t, q) == jacobi_symbol(p, q) for q in dpr[d])]
        assert p % d in Kd
        if all(C[t] > 0 for t in C): full.append(d)
        if all(C[t] > 0 for t in Kd): rfull.append(d)
        if C[p % d] > 0: hit.append(d)
    rows.append({'p': p, 'W': W, 'full': full, 'rfull': rfull, 'hit': hit})

n = len(rows)
noK5 = [r for r in rows if not any(d >= 5 for d in r['rfull'])]
nofull = [r for r in rows if not r['full']]
nohit = [r for r in rows if not r['hit']]
noW = [r for r in rows if r['W'] == 0]
med = lambda v: sorted(v)[len(v) // 2] if v else None
print('no d>=5 with K_d full: %d (%.2f%%)' % (len(noK5), 100 * len(noK5) / n))
print('no d with all columns full: %d (%.2f%%)   of which only d=3 missing... full exists via d=3 only: %d' % (
    len(nofull), 100 * len(nofull) / n, sum(1 for r in rows if r['full'] == [3])))
print('actual column empty for every d: %d   no witness at all: %d' % (len(nohit), len(noW)))
print('witness count W: median all %s, median among no-K5 %s, min all %s, max among no-K5 %s' % (
    med([r['W'] for r in rows]), med([r['W'] for r in noK5]), min(r['W'] for r in rows), max([r['W'] for r in noK5], default=None)))
qs = sorted(r['W'] for r in rows)
print('W quantiles all 10%%/25%%/50%%: %d %d %d ; no-K5 W list (first 30 sorted): %s' % (qs[n // 10], qs[n // 4], qs[n // 2], sorted(r['W'] for r in noK5)[:30]))
print('no-K5 examples', [r['p'] for r in noK5[:5]], ' nohit', [(r['p'], r['W']) for r in nohit[:5]])
json.dump(rows, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'check-board6-scale-1e%d.json' % K), 'w'))
