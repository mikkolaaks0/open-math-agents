"""Replay the eight integer inequalities in the logarithmic endpoint proof."""
from math import isqrt

ranges = [(3,5,2,2), (6,13,4,3), (14,29,7,4), (30,55,11,5),
          (56,127,17,5), (128,359,32,6), (360,660,73,7), (661,3274,121,9)]
a = 3
for lo, hi, m, k in ranges:
    assert lo == a
    assert m == 1+sum(all(n % d for d in range(2, isqrt(n)+1)) for n in range(2, lo))
    assert hi*3**k <= 8**k and (hi+2)*k < 2*m*(m+2)
    a = hi+1
    print(f'| {lo} | {hi} | {m} | {k} | {(hi+2)*k} | {2*m*(m+2)} |')
assert a == 3275
