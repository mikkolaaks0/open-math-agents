"""Check the finite parts of the A187054 reduction with the prime definition."""
from itertools import combinations_with_replacement, product


def powerful(n):
    if n == 0:
        return False
    d = 2
    while d * d <= n:
        exponent = 0
        while n % d == 0:
            n //= d
            exponent += 1
        if exponent == 1:
            return False
        d += 1
    return n == 1


def witnesses(bound):
    numbers = [i for i in range(1, bound + 1) if powerful(i)]
    triples = {}
    for a, b, c in combinations_with_replacement(numbers, 3):
        if a + b + c <= bound:
            triples.setdefault(a + b + c, (a, b, c))
    return triples


def residues(modulus, weights, target):
    squares = sorted({x*x % modulus for x in range(modulus)})
    return sorted({s for s in product(squares, repeat=3)
                   if sum(a*b for a, b in zip(s, weights)) % modulus == target})


def main():
    triples = witnesses(520)
    exceptions = [n for n in range(1, 521) if n not in triples]
    assert exceptions == [1, 2, 4, 5, 7, 8, 15, 23, 31, 87, 111, 119]
    print("Positive three-summand exceptions up to 520:", exceptions)
    print("Consecutive finite base cases 120..520:", sum(1 for n in range(120, 521) if n in triples))
    assert {tuple(sorted(s)) for s in residues(16, (1,1,1), 14)} == {(1,4,9)}
    assert {tuple(sorted(s)) for s in residues(8, (1,1,1), 2)} == {(0,1,1)}
    assert {tuple(sorted(s)) for s in residues(8, (1,1,1), 6)} == {(1,1,4)}
    assert residues(8, (1,1,1), 3) == [(1,1,1)]
    assert residues(8, (1,1,5), 7) == [(1,1,1)]
    assert residues(8, (1,1,3), 7) == [(0,4,1), (4,0,1)]
    print("All six residue-pattern assertions passed.")
    assert all(powerful(i) for i in (1,4,8,9,25,27,81,125))


if __name__ == "__main__":
    main()
