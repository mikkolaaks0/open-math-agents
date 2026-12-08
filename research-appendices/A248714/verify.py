"""Check 50 exact A248714 values with Python's standard library."""

import json
from functools import cache
from math import gcd, isqrt, prod
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def trial_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def point_add(n, a, point, other):
    if point is None:
        return other
    if other is None:
        return point
    x, y = point
    u, v = other
    if x == u:
        if (y + v) % n == 0:
            return None
        require(y == v, 'inconsistent tangent')
        slope = (3*x*x + a) * pow(2*y, -1, n) % n
    else:
        slope = (v - y) * pow(u - x, -1, n) % n
    z = (slope*slope - x - u) % n
    return z, (slope*(x - z) - y) % n


def scalar_mul(n, a, point, scalar):
    result = None
    for bit in bin(scalar)[2:]:
        result = point_add(n, a, result, result)
        if bit == '1':
            result = point_add(n, a, result, point)
    return result


def composite(n):
    # A returned witness is a nontrivial gcd or a failure of a necessary
    # strong probable-prime test. The loop may reject an insufficient witness set.
    for a in range(2, min(n, 100)):
        if gcd(a, n) > 1:
            return True
        d = n - 1
        while d % 2 == 0:
            d //= 2
        y = pow(a, d, n)
        if y == 1 or y == n - 1:
            continue
        while 2*d < n - 1:
            y = y*y % n
            d *= 2
            if y == n - 1:
                break
        else:
            return True
    return False


def main():
    data = json.loads(Path(__file__).with_name('certificates.json').read_text(encoding='utf8'))
    certified = data['lucas']

    @cache
    def prime_by_lucas(p):
        if p < 10000:
            require(trial_prime(p), f'failed trial primality for {p}')
            return
        g, factors = certified[str(p)]
        require(all(2 <= q < p and e > 0 for q, e in factors), 'bad prime factor bounds')
        require(prod(q**e for q, e in factors) == p - 1, 'incomplete factorization')
        for q, _ in factors:
            prime_by_lucas(q)
        require(pow(g, p-1, p) == 1, 'failed full-order witness')
        require(all(pow(g, (p-1)//q, p) != 1 for q, _ in factors), 'failed order divisor')

    primes = [p for p in range(2, 234) if trial_prime(p)]
    require(len(data['cases']) == 50 and len(primes) == 51, 'incorrect domain')
    ell_count = earlier_count = 0
    offsets = []
    for index, (offset, chain) in enumerate(data['cases'], start=1):
        m = prod(primes[:index])
        n = m*m + offset
        require(1 < offset < primes[index]**2 and trial_prime(offset), 'invalid offset')
        for d in range(2, offset):
            require(composite(m*m+d), f'unconfirmed earlier composite at index {index}, offset {d}')
            earlier_count += 1
        # A prime child proves its parent prime. The terminal child is proved below.
        for a, x, y, child in chain:
            require(n > 3 and gcd(n, 6) == 1, 'invalid elliptic modulus')
            require(all(0 <= v < n for v in (a, x, y)), 'noncanonical curve data')
            require(2*isqrt(n) + 1 < child < n, 'child outside elliptic bound')
            b = (y*y - x**3 - a*x) % n
            require(gcd(4*a**3 + 27*b*b, n) == 1, 'singular reduction')
            require(scalar_mul(n, a, (x, y), child) is None, 'point order check failed')
            n = child
            ell_count += 1
        prime_by_lucas(n)
        offsets.append(offset)
    print(f'Verified {len(offsets)} exact offsets for A248714, indices 1 through 50.')
    print(f'Checked {ell_count} elliptic steps and {earlier_count} earlier composite candidates.')
    print('Offsets in index order:')
    print(', '.join(map(str, offsets)))


if __name__ == '__main__':
    main()
