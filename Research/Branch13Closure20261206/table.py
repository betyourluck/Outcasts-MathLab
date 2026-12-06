# 根 13 の枝（p ≡ 9 mod 32、p ≡ 1 mod 3、p ≡ 4 mod 5）で、頂点 b = 23, 31, 71 の倍率 1 の源 c = b について
# 非剰余の類 p mod b ごとに、固定約数 d | g^2（g | X = (p+b)/4 が保証される）で
# Type II: b | d + X、Type I: b | d + pX を満たすものを探す。
from math import gcd
def divs(n): return [d for d in range(1, n + 1) if n % d == 0]
out = {}
for b, g in ((23, 24), (31, 10), (71, 60)):
    qr = {a * a % b for a in range(1, b)}
    rows = []
    for r in range(1, b):
        if r in qr: continue
        X = r * pow(4, -1, b) % b          # 4X = p + b ≡ r
        t2 = [d for d in divs(g * g) if (d + X) % b == 0]
        t1 = [d for d in divs(g * g) if (d + r * X) % b == 0]
        rows.append((r, X, min(t2) if t2 else None, min(t1) if t1 else None))
    out[b] = rows
    print(b, g, "classes", len(rows), "II", sum(x[2] is not None for x in rows), "I-only", sum(x[2] is None and x[3] is not None for x in rows), "none", [x[0] for x in rows if x[2] is None and x[3] is None])
    for x in rows: print("  ", x)
