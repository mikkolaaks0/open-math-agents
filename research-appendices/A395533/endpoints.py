"""Check A395533's two decisive runs against the divisor formula for A237271."""

from math import isqrt


def number_of_parts(n):
    """Amiram Eldar's sorted-divisor formula in OEIS A237271 (2024-12-22)."""
    divisors = []
    for d in range(1, isqrt(n) + 1):
        if n % d == 0:
            divisors.append(d)
            if d * d != n:
                divisors.append(n // d)
    divisors.sort()
    return 1 + sum(b % 2 == 1 and b >= 2 * a for a, b in zip(divisors, divisors[1:]))


def original_widths(n):
    """Reconstruct the left half of the row, tracking its parts and terminal width."""
    width = 0
    runs = 0
    for j in range(1, (isqrt(8 * n + 1) - 1) // 2 + 1):
        previous = width
        if j % 2:
            width += int(n % j == 0)
        else:
            width -= int((n - j // 2) % j == 0)
        if previous == 0 and width != 0:
            runs += 1
    return 2 * runs - int(width != 0), width


if __name__ == "__main__":
    for length, start in [(12, 2477402378), (13, 11890646440), (14, 5591723860)]:
        parts = []
        widths = []
        for offset in range(-1, length + 1):
            n = start + offset
            independent = number_of_parts(n)
            reconstructed, width = original_widths(n)
            assert independent == reconstructed, (n, independent, reconstructed)
            assert independent % 2 == int(0 <= offset < length), (n, offset, independent)
            parts.append(independent)
            widths.append(width)
        print(f"length={length}  first={start}  interval=[{start-1}, {start+length}]")
        print("parts: ", *parts)
        print("widths:", *widths)
