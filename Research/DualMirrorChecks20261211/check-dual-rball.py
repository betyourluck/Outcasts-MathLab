# 根全敗の全素数（p <= 5e7、7,209 個）で、最初の成功の深さ・型・鏡像の予算 au を集計する。契約の外の探索。
# 1 素数の解析は check-dual-rb20.analyse（根から BFS、初めて成功頂点が出る深さの成功を全部列挙して鏡像に直す）。
import sys, json, importlib, time
from collections import Counter
from multiprocessing import Pool
sys.path.insert(0, "briefs"); R = importlib.import_module("check-dual-rb20")
def one(arg):
    p, ell = arg
    depth, nfront, succ, B = R.analyse(p, ell)
    allw = [(w, q) for q, ws in succ for w in ws]
    b2 = min(((w, q) for w, q in allw if w[1] == "II"), default=None); b1 = min(((w, q) for w, q in allw if w[1] == "I"), default=None)
    f = lambda b: None if b is None else [b[0][0], b[1], b[0][2], b[0][3], b[0][4], b[0][5], b[0][6]]   # au, q, t, d, a, u, k
    return {"p": p, "ell": ell, "B": B, "depth": depth, "layer": nfront, "nsucc": len(succ),
            "nII": sum(any(w[1] == "II" for w in ws) for q, ws in succ), "nI": sum(any(w[1] == "I" for w in ws) for q, ws in succ), "II": f(b2), "I": f(b1)}
if __name__ == "__main__":
    t0 = time.time()
    rows = json.load(open("briefs/check-dual-layers-typeI-50000000.json"))
    T = [(r["p"], r["ell"]) for r in rows if r["rb"]]; empty = {r["p"] for r in rows if r["rb"] and r["nv"] == 0}
    with Pool(10) as pool: out = pool.map(one, T, chunksize=8)
    json.dump(out, open("briefs/check-dual-rball.json", "w"))
    N = len(out); print("root all-fail primes", N, "seconds %.0f" % (time.time() - t0))
    print("depth of first success:", sorted(Counter(r["depth"] for r in out).items()), "| depth>=2:", [r["p"] for r in out if r["depth"] >= 2])
    au2 = lambda r: r["II"][0] if r["II"] else 10 ** 18
    au1 = lambda r: r["I"][0] if r["I"] else 10 ** 18
    print("first depth has Type II success:", sum(r["II"] is not None for r in out), "| Type I success:", sum(r["I"] is not None for r in out),
          "| only Type I:", sum(r["II"] is None for r in out), [r["p"] for r in out if r["II"] is None][:30], "| only Type II:", sum(r["I"] is None for r in out))
    print("type of min au: II", sum(au2(r) <= au1(r) for r in out), "| I", sum(au1(r) < au2(r) for r in out))
    inb = [r for r in out if min(au2(r), au1(r)) <= r["B"]]
    print("min au <= B:", len(inb), "| > B:", N - len(inb), "| of the > B, layer (c) empty in the budget scan:", sum(r["p"] in empty for r in out if min(au2(r), au1(r)) > r["B"]),
          "| layer (c) empty but <= B here (must be 0):", sum(r["p"] in empty for r in inb))
    print("Type II min au <= B:", sum(au2(r) <= r["B"] for r in out), "| Type I min au <= B:", sum(au1(r) <= r["B"] for r in out), "| Type I <= B and Type II > B:", sum(au1(r) <= r["B"] < au2(r) for r in out))
    m = [min(au2(r), au1(r)) for r in out]; print("min au overall: hist", sorted(Counter(min(x, 30) for x in m).items()), "(30 = 30 or more) | max", max(zip(m, [r["p"] for r in out])))
    ratio = sorted(min(au2(r), au1(r)) / r["B"] for r in out); print("au/B quantiles 50/90/99/max: %.2f %.2f %.2f %.2f" % (ratio[N // 2], ratio[N * 9 // 10], ratio[N * 99 // 100], ratio[-1]))
    best = [(r["II"] if au2(r) <= au1(r) else r["I"]) for r in out]
    print("t of the min-au witness:", sorted(Counter(b[2] for b in best).items())[:10], "| t=1 share %.3f" % (sum(b[2] == 1 for b in best) / N))
    print("success vertices at first depth: mean %.2f, with II %.2f, with I %.2f | layer size mean %.1f" % (sum(r["nsucc"] for r in out) / N, sum(r["nII"] for r in out) / N, sum(r["nI"] for r in out) / N, sum(r["layer"] for r in out) / N))
    I1 = sorted(au1(r) for r in out if r["I"]); print("Type I min au quantiles 10/50/90: ", I1[len(I1) // 10], I1[len(I1) // 2], I1[len(I1) * 9 // 10])
    I2 = sorted(au2(r) for r in out if r["II"]); print("Type II min au quantiles 10/50/90:", I2[len(I2) // 10], I2[len(I2) // 2], I2[len(I2) * 9 // 10])
    for i in range(3):
        seg = out[i * N // 3:(i + 1) * N // 3]; print("  third", i, "p<=%d" % seg[-1]["p"], "min au <= B: %.4f" % (sum(min(au2(r), au1(r)) <= r["B"] for r in seg) / len(seg)))
