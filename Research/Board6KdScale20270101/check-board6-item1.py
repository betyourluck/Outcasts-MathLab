# ボード項目 6 の項目 1（p <= 5e7 の枝）を、check-p2-41-columns.py n2 の結果から数え直す。
# usage: python -I check-board6-item1.py
import json, os
from collections import Counter
here = os.path.dirname(os.path.abspath(__file__))
rows = json.load(open(os.path.join(here, 'check-p2-41-columns-n2.json')))
print('branch primes (n2 > B, p <= 5e7):', len(rows), ' max p', max(r['p'] for r in rows))
nofull = [r for r in rows if not r['C']['full']]
emp = [r for r in rows if not r['C']['hit']]
print('no d with all columns full:', len(nofull))
print('actual column empty for every d:', len(emp), sorted(r['p'] for r in emp))
nh = [r for r in nofull if r['C']['hit']]
print('  of the no-full primes, actual column filled for some d:', len(nh), ' least such d:', dict(sorted(Counter(min(r['C']['hit']) for r in nh).items())))
print('  of the no-full primes, no d >= 5 with K_d full:', sum(1 for r in nofull if not any(d >= 5 for d in r['C']['rfull'])))
print('all branch primes: no d >= 5 with K_d full:', sum(1 for r in rows if not any(d >= 5 for d in r['C']['rfull'])))
print('some d with all columns full:', len(rows) - len(nofull), ' of which d = 3 is full:', sum(1 for r in rows if 3 in r['C']['full']))
print('witness counts of the primes with empty actual columns:', [(r['p'], r['W']) for r in emp])
