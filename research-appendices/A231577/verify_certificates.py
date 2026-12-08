"""Independently verify all the A231577 certificates with Python 3.8+."""
import json
from functools import lru_cache
from math import gcd, isqrt
from pathlib import Path


def add(p, a, point, other):
    if point is None or other is None:
        return other if point is None else point
    x, y = point
    u, v = other
    if x == u and (y+v) % p == 0:
        return None
    if x == u:
        assert y == v
        slope = (3*x*x+a)*pow(2*y, -1, p) % p
    else:
        slope = (v-y)*pow(u-x, -1, p) % p
    nx = (slope*slope-x-u) % p
    return nx, (slope*(x-nx)-y) % p


def multiply(p, a, point, scalar):
    acc = None
    while scalar:
        if scalar % 2:
            acc = add(p, a, acc, point)
        scalar //= 2
        if scalar:
            point = add(p, a, point, point)
    return acc


def verify(path):
    data = json.loads(path.read_text())
    pratt = data['pratt']
    ecpp = {str(p): (a,x,y,q) for p,a,x,y,q in data['elliptic']}

    @lru_cache(None)
    def prime(p):
        assert p > 1
        if p < 10000:
            return all(p % d for d in range(2, isqrt(p)+1))
        if str(p) in pratt:
            a, factors = pratt[str(p)]
            product = 1
            for q, k in factors:
                assert 1 < q < p and k > 0 and prime(q)
                product *= q**k
                assert pow(a, (p-1)//q, p) != 1
            assert product == p-1 and pow(a, p-1, p) == 1
            return True
        a, x, y, q = ecpp[str(p)]
        assert 3 < p and gcd(p,6)==1
        assert 0 <= x < p and 0 <= y < p
        assert 2*isqrt(p)+1 < q < p and prime(q)
        b = (y*y - x*x*x - a*x) % p
        assert gcd(4*a**3+27*b*b, p)==1
        assert multiply(p, a, (x,y), q) is None
        return True

    witnesses = data['witnesses']
    assert len(witnesses)==3873-481+1
    for n, x in enumerate(witnesses, start=481):
        assert 1 <= x < n
        assert prime(2**x+(n-x)*(n-x+1)//2)
    print('Verified all 3393 inputs for 481 <= n <= 3873.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run this verifier without Python optimization.')
    verify(Path(__file__).with_name('certificates.json'))
