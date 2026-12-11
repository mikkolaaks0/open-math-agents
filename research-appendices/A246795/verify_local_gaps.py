"""Verify a sparse prime cover from 3275 through 2^20 without external packages."""
import json
from math import isqrt
from pathlib import Path

root = Path(__file__).resolve().parent
start = 3275
stop = 2**20


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def valid(a, b, k):
    return (a < b and k > 0 and b**16 * 500**k <= 1359**k
            and 2*k*k*(b-a) <= 256*a)


def verify(rows):
    a = start
    for b, k in rows:
        assert prime(b) and valid(a, b, k), (a, b, k)
        a = b
    assert a >= stop
    print(f'Verified {len(rows)} intervals from {start} through {a}, covering {stop}.')


if __name__ == '__main__':
    verify(json.loads((root/'local-gaps.json').read_text(encoding='ascii')))
