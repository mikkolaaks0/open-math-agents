"""Evaluate the center widths from the statement and exhibit one factorization at every interior point."""
from math import isqrt


def width(n):
    length = (isqrt(8 * n + 1) - 1) // 2
    return sum(
        (1 if n % j == 0 else 0)
        if j % 2
        else (-1 if (n - j // 2) % j == 0 else 0)
        for j in range(1, length + 1)
    )


def witness(n):
    power = n & -n
    odd = n // power
    for a in range(1, isqrt(odd) + 1, 2):
        b, rem = divmod(odd, a)
        if rem == 0 and b < 2 * power * a:
            return power, a, b
    return None


for length, start in [(14, 5591723860), (13, 11890646440)]:
    for i in range(-1, length + 1):
        n = start + i
        w = width(n)
        factors = witness(n)
        assert (w > 0) == (factors is not None) == (0 <= i < length)
        print(n, w, factors)
