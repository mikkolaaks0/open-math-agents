"""Reproduce the local fixed-division examples using Python's standard library."""
from math import gcd, isqrt, prod


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def example(length):
    small = [p for p in range(2, length + 1) if prime(p)]
    P = prod(small)
    factors = []
    q = length + 1
    while len(factors) < length:
        if prime(q):
            factors.append(q)
        q += 1
    M, S = 1, P
    for h, q in enumerate(factors, 1):
        M += S * ((h - M) * pow(S, -1, q) % q)
        S *= q
    M += S * (1 + (prod(factors) + length) // S)
    T = M * S
    assert all(T % p == 0 and T % (p*p) != 0 for p in small)
    G = 1
    # The paper proves all k. These concrete tests exercise the construction.
    for h, q in enumerate(factors, 1):
        G *= q
        assert G*S < T
        for k in range(100):
            y = 1 + (k+1)*S
            assert gcd(G*y, M*y - h) == q
            assert G*y // q == (G//q)*y
            assert gcd(y, M*y) == y > 1
    return M, S, T, factors


if __name__ == "__main__":
    for L in (2, 4, 8, 16, 32):
        M, S, T, factors = example(L)
        print(f"L={L}, digits(T)={len(str(T))}, last fixed divisor={factors[-1]}, checked")
