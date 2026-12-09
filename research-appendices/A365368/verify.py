"""Certify first integer return times in OEIS A365368 by exact residue lifting."""

import argparse
from collections import Counter


MAX_STEPS = 256


def brute_force(limit):
    histogram = Counter()
    for seed in range(1, limit + 1):
        value = seed
        for time in range(1, MAX_STEPS + 1):
            if value % 3 == 0:
                histogram[time] += 1
                break
            value = (5 * value + 1) // 3
        else:
            raise RuntimeError(f"no verified return for {seed}")
    return histogram


def verify(limit):
    histogram = Counter()
    least_seed = {}
    visited = 0

    def record(time, first, count):
        histogram[time] += count
        least_seed[time] = min(first, least_seed.get(time, first))

    def visit(residue, modulus, power5, value, depth):
        nonlocal visited
        visited += 1
        if modulus > limit:
            if not (1 <= residue <= limit):
                raise RuntimeError("leaf is not a positive input in the requested interval")
            for time in range(depth + 1, MAX_STEPS + 1):
                if value % 3 == 0:
                    record(time, residue, 1)
                    return
                value = (5 * value + 1) // 3
            raise RuntimeError(f"no verified return for {residue}")

        next_modulus = 3 * modulus
        next_power5 = 5 * power5
        for digit in range(3):
            lift = residue + digit * modulus
            if lift > limit:
                break
            next_value = value + digit * power5
            if next_value % 3 == 0:
                first = lift if lift else next_modulus
                if first <= limit:
                    record(depth + 1, first, 1 + (limit - first) // next_modulus)
            else:
                visit(lift, next_modulus, next_power5, (5 * next_value + 1) // 3, depth + 1)

    visit(0, 1, 1, 0, 0)
    if sum(histogram.values()) != limit:
        raise RuntimeError("residue classes did not account for the entire interval")
    longest = max(histogram)
    return histogram, visited, longest, least_seed[longest]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int, nargs="?", default=10**12)
    args = parser.parse_args()
    if args.limit < 1:
        parser.error("limit must be positive")
    histogram, visited, longest, first = verify(args.limit)
    if args.limit <= 10**6 and histogram != brute_force(args.limit):
        raise RuntimeError("residue-tree histogram disagrees with literal simulation")
    print(f"verified positive starts: {sum(histogram.values())}")
    print(f"surviving tree nodes visited: {visited}")
    print(f"maximum first-return time: {longest}")
    print(f"least start with that time: {first}")
    print("time,count")
    for time in range(1, longest + 1):
        print(f"{time},{histogram[time]}")


if __name__ == "__main__":
    main()
