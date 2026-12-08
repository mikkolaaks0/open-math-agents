"""Emit the Lean certificate. Python's sieve chooses witnesses; Lean checks every one."""
import argparse
import hashlib
import math
from pathlib import Path


def joined(terms, operation):
    if len(terms) == 1:
        return terms[0]
    middle = len(terms) // 2
    return f"({operation} {joined(terms[:middle], operation)}\n    {joined(terms[middle:], operation)})"


def prime_sieve(last):
    prime = bytearray(b"\x01") * (last + 1)
    prime[:2] = b"\0\0"
    for divisor in range(2, math.isqrt(last) + 1):
        if prime[divisor]:
            start = divisor * divisor
            prime[start::divisor] = bytes((last - start) // divisor + 1)
    return [p for p, flag in enumerate(prime) if flag]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--last", type=int, default=100000)
    parser.add_argument("--output", default="SquarePrimeWitness.lean")
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    primes = prime_sieve(100000)
    prime_set = set(primes)
    lcm = 1
    for p in primes:
        power = p
        while power * p <= 100000:
            power *= p
        lcm *= power

    def is_prime(x):
        if x <= 100000:
            return x in prime_set
        # Deterministic trial division for the generator is unnecessary: the
        # same coprimality certificate quickly chooses a correct offset.
        return math.gcd(x, lcm) == 1

    offsets = []
    for n in range(20001, args.last+1):
        start = 1 if n % 2 == 0 else 2
        d = next(k for k in range(start, 226, 2) if is_prime(n*n+k))
        offsets.append(d)

    factors = []
    for lo in range(1, 100001, 200):
        factors.append(f"(factorBlock {lo} 200 (by decide +kernel))")
    blocks = []
    for j in range(0, len(offsets), 128):
        ds = offsets[j:j+128]
        code = 0
        for d in reversed(ds):
            code = 225 * code + d - 1
        blocks.append(f"(leaf {20001+j} {len(ds)} {hex(code)} (by decide) (by decide) (by decide +kernel))")
    source = (here / "SquarePrimeWitness.lean.in").read_text(encoding="utf-8")
    source = source.replace("SMALL_FACTORS", hex(lcm)).replace("FACTOR_COVERAGE", joined(factors, "factorJoin"))
    source = source.replace("SQUARE_COVERAGE", joined(blocks, "join")).replace("END_EXCLUSIVE", str(args.last+1)).replace("END_INCLUSIVE", str(args.last))
    data = source.encode()
    (here / args.output).write_bytes(data)
    print(f"{args.output}: {len(data)} bytes; SHA256 {hashlib.sha256(data).hexdigest()}; {len(offsets)} squares; largest offset {max(offsets)}")


if __name__ == "__main__":
    main()
