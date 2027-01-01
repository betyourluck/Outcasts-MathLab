# part 2 >>40 §2 の欄と衝突不等式を、(a,u) の箱全体まで広げて測る。契約の外の探索。
#
# 定義 (>>40 §2 「他の組にも使える形」):
#   B = ceil(log2 p)。d は奇平方自由数、3 <= d <= B。
#   組 (a,u): gcd(a,u) = 1, au <= B, gcd(au,d) = 1。欄は t = -u/a mod d (t = p mod d <=> d | ap+u)。
#   組が d で「通過」: ap+u を割る B 超の相異なる素数の部分積 f (f = 1 も含む) で f ≡ -d^{-1} (mod 4au)。
#   C_{d,t} = 欄 t の通過した組の数。
#   実際の欄 t = p mod d が埋まる <=> s = d f が Type II 証人 (その組で)。
#   全敗なら (sum w)^2 <= (phi(d)-1) sum_t W_t^2。重みを自由に選べるとき、破れる <=> 全欄が埋まる。
#   一様な重みなら、破れる <=> (sum C)^2 > (phi(d)-1) sum C^2。
# 箱の取り方 3 通り:
#   A  : a = 1, B/2 < u <= B   (>>40 §2・>>41 §3 と同じ)
#   A1 : a = 1, u <= B
#   C  : 箱全体
# 自己検査: 実際の欄が埋まる d の集合 = 箱の証人を直接列挙して s = d g (d 平方自由・3 <= d <= B、g は B 超の
#   相異なる素数の積) の形のものの d の集合。A は check-p2-40-quick.part_columns と一致。
import sys, math, re, json, time
from multiprocessing import Pool
from sympy import factorint, isprime, totient, jacobi_symbol, primerange

HARD = {1, 121, 169, 289, 361, 529}
SMALLP = list(primerange(3, 400))


def sqfree_odd(B):
    out = []
    for d in range(3, B + 1, 2):
        if all(e == 1 for e in factorint(d).values()):
            out.append(d)
    return out


def box(B):
    return [(a, u) for a in range(1, B + 1) for u in range(1, B // a + 1) if math.gcd(a, u) == 1]


def divisors(fac):
    ds = [1]
    for q, e in fac.items():
        ds = [x * q**k for x in ds for k in range(e + 1)]
    return ds


def analyse(p):
    B = (p - 1).bit_length()
    n2 = next(q for q in SMALLP if jacobi_symbol(q, p) == -1)
    ds = sqfree_odd(B)
    phi = {d: int(totient(d)) for d in ds}
    fd = {d: list(factorint(d)) for d in ds}
    pairs = box(B)
    resid = {}
    # 直接列挙による証人の分類
    W = 0
    shape = {"sec2": 0, "d1": 0, "dbig": 0, "nonsq": 0}
    direct_d = {"A": set(), "A1": set(), "C": set()}
    for a, u in pairs:
        mod = 4 * a * u
        fac = factorint(a * p + u)
        big = [q for q in fac if q > B]
        prods = [1]
        for q in big:
            prods = prods + [x * q for x in prods]
        resid[(a, u)] = {}
        for x in prods:
            resid[(a, u)].setdefault(x % mod, []).append(x)
        odd = {q: e for q, e in fac.items() if q != 2}
        for s in divisors(odd):
            if s % mod != mod - 1:
                continue
            W += 1
            fs = factorint(s)
            e_small = math.prod(q**k for q, k in fs.items() if q <= B)
            sq = all(k == 1 for k in fs.values())
            if sq and e_small == 1:
                shape["d1"] += 1
            elif sq and 3 <= e_small <= B:
                shape["sec2"] += 1
                direct_d["C"].add(e_small)
                if a == 1:
                    direct_d["A1"].add(e_small)
                    if 2 * u > B:
                        direct_d["A"].add(e_small)
            elif sq:
                shape["dbig"] += 1  # 平方自由だが B 以下の素数の部分が B を超える
            else:
                shape["nonsq"] += 1
    out = {"p": p, "B": B, "n2": n2, "W": W, "shape": shape, "nd": len(ds)}
    for name in ("A", "A1", "C"):
        if name == "A":
            sel = [(a, u) for a, u in pairs if a == 1 and 2 * u > B]
        elif name == "A1":
            sel = [(a, u) for a, u in pairs if a == 1]
        else:
            sel = pairs
        full, hit, uni, rfull, runi = [], [], [], [], []
        col3 = None
        npass = {}
        for d in ds:
            C = {t: 0 for t in range(1, d) if math.gcd(t, d) == 1}
            for a, u in sel:
                if math.gcd(a * u, d) != 1:
                    continue
                mod = 4 * a * u
                tgt = (-pow(d, -1, mod)) % mod
                if tgt in resid[(a, u)]:
                    t = (-u * pow(a, -1, d)) % d
                    C[t] += 1
                    # 符号: 欄 t を通過する f は (f/p) = -(t/d)
                    for x in resid[(a, u)][tgt]:
                        assert jacobi_symbol(x, p) == -jacobi_symbol(t, d), (p, a, u, d, x)
            tot = sum(C.values())
            npass[d] = tot
            if all(c > 0 for c in C.values()):
                full.append(d)
            if C[p % d] > 0:
                hit.append(d)
            if tot * tot > (phi[d] - 1) * sum(c * c for c in C.values()):
                uni.append(d)
            # 符号のそろう欄だけ: K_d = {t : d の各素因数 q で (t/q) = (p/q)}。実際の欄は K_d に入る
            K = [t for t in C if all(jacobi_symbol(t, q) == jacobi_symbol(p, q) for q in fd[d])]
            assert p % d in K and len(K) * 2 ** len(fd[d]) == phi[d]
            if all(C[t] > 0 for t in K):
                rfull.append(d)
            tk = sum(C[t] for t in K)
            if tk * tk > (len(K) - 1) * sum(C[t] ** 2 for t in K):
                runi.append(d)
            if d == 3:
                col3 = (C[1], C[2], p % 3)
        assert set(hit) == direct_d[name], (p, name, hit, sorted(direct_d[name]))
        assert set(full) <= set(hit), (p, name)
        assert set(uni) <= set(full), (p, name)
        assert set(full) <= set(rfull) <= set(hit) and set(runi) <= set(rfull), (p, name)
        out[name] = {"full": full, "hit": hit, "uni": uni, "rfull": rfull, "runi": runi, "col3": col3, "npass": sum(npass.values()), "npairs": len(sel)}
    return out


def hard_primes(lo, hi, limit=None):
    out = []
    n = lo
    while n < hi:
        if n % 840 in HARD and isprime(n):
            out.append(n)
            if limit and len(out) >= limit:
                break
        n += 1
    return out


def summarize(name, rows, ranges=None):
    k = len(rows)
    print(f"== {name}: 素数 {k} 個, B = {min(r['B'] for r in rows)}..{max(r['B'] for r in rows)} ==")
    print(f"  W = 0 の素数: {sum(1 for r in rows if r['W'] == 0)}")
    for v, label in (("A", "A  (a=1, B/2<u<=B)"), ("A1", "A1 (a=1, u<=B)"), ("C", "C  (箱全体)")):
        hit = sum(1 for r in rows if r[v]["hit"])
        full = sum(1 for r in rows if r[v]["full"])
        uni = sum(1 for r in rows if r[v]["uni"])
        d3 = sum(1 for r in rows if 3 in r[v]["full"])
        print(f"  {label}: 実際の欄が全部の d で空 {k - hit}  / 実際の欄が埋まる d がある {hit}  / 全欄が埋まる d がある {full}  / 一様な重みで破れる d がある {uni}  / d=3 の 2 欄が両方埋まる {d3}")
        nf = sorted(len(r[v]["full"]) for r in rows)
        nh = sorted(len(r[v]["hit"]) for r in rows)
        print(f"      全欄が埋まる d の数: 中央値 {nf[k//2]} 最大 {nf[-1]}   実際の欄が埋まる d の数: 中央値 {nh[k//2]} 最大 {nh[-1]}   通過の延べ数/組: 中央値 {sorted(r[v]['npass']/max(1,r[v]['npairs']) for r in rows)[k//2]:.2f}")
        r5 = sum(1 for r in rows if any(d >= 5 for d in r[v]["rfull"]))
        f5 = sum(1 for r in rows if any(d >= 5 for d in r[v]["full"]))
        h5 = sum(1 for r in rows if any(d >= 5 for d in r[v]["hit"]))
        print(f"      符号のそろう欄 K_d だけ: 全部埋まる d がある {sum(1 for r in rows if r[v]['rfull'])} (d>=5 に限ると {r5})  一様な重みで破れる {sum(1 for r in rows if r[v]['runi'])}   / 元の全欄で d>=5 に限ると {f5}  / 実際の欄が d>=5 で埋まる {h5}  / d=3 の実際の欄が埋まる {sum(1 for r in rows if 3 in r[v]['hit'])}")
        mind = {}
        for r in rows:
            if r[v]["full"]:
                mind[min(r[v]["full"])] = mind.get(min(r[v]["full"]), 0) + 1
        print(f"      全欄が埋まる最小の d の分布: {dict(sorted(mind.items()))}")
    # 証人の形
    only_other = [r["p"] for r in rows if r["shape"]["sec2"] == 0 and r["shape"]["d1"] == 0]
    no_sec2 = sum(1 for r in rows if r["shape"]["sec2"] == 0)
    no_sec2_d1 = sum(1 for r in rows if r["shape"]["sec2"] == 0 and r["shape"]["d1"] > 0)
    tot = {s: sum(r["shape"][s] for r in rows) for s in ("sec2", "d1", "dbig", "nonsq")}
    print(f"  証人の形 (箱全体、延べ): §2 の形 {tot['sec2']}  d=1 の形 {tot['d1']}  d が B 超 {tot['dbig']}  平方因子あり {tot['nonsq']}")
    n3 = [r["p"] for r in rows if r["shape"]["sec2"] == 0 and r["shape"]["d1"] == 0 and r["shape"]["dbig"] == 0]
    print(f"  平方自由な証人がない素数 {len(n3)} 例 {n3[:8]}")
    print(f"  §2 の形の証人がない素数 {no_sec2} (うち d=1 の形はある {no_sec2_d1}, どちらもない {len(only_other)}) 例 {only_other[:8]}")
    if ranges:
        for lo, hi in ranges:
            sub = [r for r in rows if lo < r["p"] <= hi]
            if not sub:
                continue
            line = f"  ({lo},{hi}]: {len(sub)} 個"
            for v in ("A", "A1", "C"):
                line += f" | {v}: 空 {sum(1 for r in sub if not r[v]['hit'])} 全欄 {sum(1 for r in sub if r[v]['full'])} 一様 {sum(1 for r in sub if r[v]['uni'])}"
            print(line)
    # 箱全体でも実際の欄が空の素数
    emp = [r for r in rows if not r["C"]["hit"]]
    if emp:
        print(f"  C でも実際の欄が全部空の素数 {len(emp)} 個: 最小 {min(r['p'] for r in emp)} 最大 {max(r['p'] for r in emp)}")
        for r in emp[:6]:
            print(f"    p={r['p']} B={r['B']} n2={r['n2']} W={r['W']} 形 {r['shape']}")
    nofull = [r for r in rows if not r["C"]["full"]]
    print(f"  C で全欄が埋まる d がない素数 {len(nofull)} 個 (うち実際の欄は埋まる {sum(1 for r in nofull if r['C']['hit'])})")


def run(ps, procs=12):
    with Pool(procs) as pool:
        return pool.map(analyse, ps, chunksize=20)


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "self"
    t0 = time.time()
    if mode == "self":
        import importlib.util
        spec = importlib.util.spec_from_file_location("c40", "check-p2-40-quick.py")
        c40 = importlib.util.module_from_spec(spec); spec.loader.exec_module(c40)
        ps = [2521, 3361, 44641, 66529, 1740481, 5843041, 18490201, 48473881, 84525841]
        for p in ps:
            r = analyse(p)
            ds, full, hit = c40.part_columns(p, r["B"], verbose=False)
            ok = (full == r["A"]["full"]) and (hit == r["A"]["hit"]) and len(ds) == r["nd"]
            print(f"p={p} B={r['B']} n2={r['n2']} W={r['W']} 形 {r['shape']} A一致 {ok}")
            for v in ("A", "A1", "C"):
                print(f"    {v}: 組 {r[v]['npairs']} 全欄 {r[v]['full']} 実際の欄 {r[v]['hit']} 一様 {r[v]['uni']} d=3 の欄 {r[v]['col3']}")
            assert ok
    elif mode == "n2":
        ps = []
        for line in open("check-p2-40-n2.log", encoding="utf-8"):
            m = re.match(r"p=(\d+) B=(\d+) n2=(\d+)", line)
            if m:
                ps.append(int(m.group(1)))
        rows = run(ps)
        json.dump(rows, open("check-p2-41-columns-n2.json", "w"))
        summarize("n2 > B の枝 (p <= 5e7)", rows, [(0, 10**6), (10**6, 10**7), (10**7, 5 * 10**7)])
    elif mode == "small":
        rows = run(hard_primes(1000, 10**6))
        json.dump(rows, open("check-p2-41-columns-small.json", "w"))
        summarize("p < 10^6", rows)
    elif mode == "big":
        rows = run(hard_primes(10**8, 2 * 10**8, limit=600))
        json.dump(rows, open("check-p2-41-columns-big.json", "w"))
        summarize("10^8 の直後 600 個", rows)
    elif mode == "after":
        k = int(sys.argv[2])
        rows = run(hard_primes(10**k, 2 * 10**k, limit=600))
        json.dump(rows, open(f"check-p2-41-columns-after1e{k}.json", "w"))
        summarize(f"10^{k} の直後 600 個", rows)
    elif mode == "huge":
        r = analyse(42203433548066425083249956401)
        print({k: v for k, v in r.items()})
    print(f"({time.time() - t0:.1f} 秒)")
