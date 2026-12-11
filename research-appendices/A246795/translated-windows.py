"""Verify the translated-window test at all 84 noninitial published records."""
from fractions import Fraction
import json
from math import floor, isqrt
from pathlib import Path
from runpy import run_path

from verify_record_values import LOG2, log_unit, width

here = Path(__file__).resolve().parent
width_tools = run_path(str(here / "record-widths.py"))
indexed_width = width_tools["indexed_width"]
table = width_tools["table"]


def prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def neighbor(p, step):
    p += step
    while not prime(p):
        p += step
    return p


def verify():
    starts = table("record-starts.txt")
    indices = table("record-indices.txt")
    indices.update({83: 477141032543986017, 84: 1524717378371224128,
                    85: 2251483061895611799})
    assert set(starts) == set(indices) == set(range(1, 86))
    assert 128 * 21**5 < 10**9 < Fraction(27, 10)**21
    assert 32 * 19**5 < 10**8 < Fraction(27, 10)**19
    assert sum(Fraction(1, d) for d in (1, 1, 2, 6, 24, 120)) > Fraction(27, 10)

    by_distance = []
    direct = []
    differences = []
    parity_additions = []
    for rank in range(2, 86):
        r, n = starts[rank], indices[rank]
        lo, hi = indexed_width(r, n)
        f = floor(lo)
        assert floor(hi) == f
        s = r.bit_length() - 1
        _, h = log_unit(Fraction(r, 2**s))
        delta = 32 * (s * LOG2[1] + h)**5 / r
        even_f = 2 * floor(lo / 2)
        parity_test = r >= 10**8 and delta < min(lo - even_f, even_f + 2 - hi)
        if r >= 10**9 and delta < min(lo - f, f + 1 - hi):
            assert parity_test
            by_distance.append(rank)
            continue
        if parity_test:
            parity_additions.append(rank)

        assert prime(r)
        following = neighbor(r, 1)
        q = r
        exact, translated = [], []
        for m in range(1, n):
            q = neighbor(q, -1)
            assert (q == 2) == (n - m == 1)
            lower, upper = ((2, 2) if q == 2 else indexed_width(q, n - m))
            if r - q < lower and upper <= following - q:
                exact.append(m)
            else:
                assert upper <= r - q or following - q < lower
            if r - f <= q < min(r, following - f):
                translated.append(m)
            if upper <= r - q and q < r - f:
                break  # both intervals have ended, by endpoint monotonicity
        direct.append(rank)
        if exact != translated:
            differences.append((rank, exact, translated))
    print("Distance-certified ranks:", by_distance)
    print("Directly checked ranks:", direct)
    print("Differences (rank, exact indices m, translated indices m):", differences)
    assert by_distance == [32, *range(34, 86)]
    assert direct == [*range(2, 32), 33]
    assert differences == [(3, [1], [1, 2]), (5, [2, 3], [3, 4])]
    assert parity_additions == [26, 27, 28, 30]
    print("Additional ranks from the even-integer distance test:", parity_additions)

    # Independent high-end check, using analytic bounds and the previously
    # certified prime ladders, without the published prime indices.
    margin = run_path(str(here / "record-margins.py"))["margin"]
    regions = json.loads((here / "record-values.json").read_text())["regions"]
    assert [rank for rank, *_ in regions] == list(range(75, 86))
    for rank, r, following, backwards in regions:
        f = margin(r, following) + following - r
        assert backwards[-1] < r - f
        for q in backwards:
            low, high = width(q)
            inside = r - q < low and high <= following - q
            assert inside or high <= r - q or following - q < low
            assert inside == (r - f <= q < min(r, following - f))
    print("Ranks 75 through 85 independently matched without prime indices.")


if __name__ == "__main__":
    verify()
