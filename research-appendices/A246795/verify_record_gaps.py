"""Reproduce the finite radical comparison and the 85 tabulated prime checks.

The default verifier uses only the Python standard library. The optional generator
finds Lucas primality certificates. Its probable-prime test merely selects candidates.
"""
import argparse
import json
from math import gcd, isqrt, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def small_primes(bound):
    a = bytearray(b"\x01") * (bound + 1)
    a[:2] = b"\x00\x00"
    for d in range(2, isqrt(bound) + 1):
        if a[d]:
            a[d*d::d] = bytes((bound - d*d)//d + 1)
    return [p for p in range(bound + 1) if a[p]]


def floor_scaled_width(p, j, scale):
    """Return floor(scale*(p**(1+1/j)-p)) by exact integer comparisons."""
    target = p * pow(scale * p, j)
    low, high = 0, scale * p + 1  # x_j <= p^2; enlarge until upper is strict
    while pow(scale * p + high, j) <= target:
        high *= 2
    while high - low > 1:
        mid = (low + high)//2
        if pow(scale * p + mid, j) <= target:
            low = mid
        else:
            high = mid
    return low


def finite_geometry():
    primes = small_primes(3300)
    last = next(i for i, p in enumerate(primes) if p >= 3275)
    primes = primes[:last + 1]
    ws = [floor_scaled_width(p,j,100) for j,p in enumerate(primes,1)]
    offenders = []
    for j in range(1,len(primes)):
        p, q = primes[j-1:j+1]
        lo, hi = ws[j]-ws[j-1]-1, ws[j]-ws[j-1]+1
        assert 100*(q-p)+lo >= 0  # strict lower bound for x_(j+1)-x_j
        if hi > 200:
            offenders.append(j)
        if j >= 31:
            assert hi <= 200
    assert offenders == [4,9,30]
    assert 100*primes[30]+ws[30]+1 < 20000

    largest_gap = 0
    small_records = []
    for n in range(1,len(primes)-1):
        p=primes[n-1]
        if p > 200:
            break
        g=primes[n]-p
        if g <= largest_gap:
            continue
        largest_gap=g
        if n == 1:
            continue
        indexed=[j for j in range(1,n)
                 if p**j < primes[j-1]**(j+1) <= primes[n]**j]
        assert indexed and p**(n-1) < primes[n-2]**n
        small_records.append((n,p,n-indexed[-1]))
    print(f"Finite geometry: {len(primes)-1} increments, cutoff prime {primes[-1]},"
          f" exceptional increments {offenders}.")
    print("Record (index, prime, witness m) for 2 < p <= 200:",small_records)


def strong_probable_prime(n, a):
    if n < 2:
        return False
    if n == 2 or a % n == 0:
        return True
    if n % 2 == 0:
        return False
    u = n-1
    while u%2 == 0:
        u //= 2
    t = pow(a,u,n)
    if t == 1:
        return True
    while u < n-1:
        if t == n-1:
            return True
        u *= 2
        t=t*t%n
    return False


def probable(n):
    return n >= 2 and all(strong_probable_prime(n,a) for a in BASES)


def split(n):
    for p in BASES:
        if n%p == 0:
            return p
    c=1
    while True:
        x=y=2
        d=1
        while d==1:
            x=(x*x+c)%n
            y=(y*y+c)%n
            y=(y*y+c)%n
            d=gcd(x-y,n)
        if d<n:
            return d
        c+=1


def prime_factors(n):
    if n==1:
        return []
    if probable(n):
        return [n]
    d=split(n)
    return prime_factors(d)+prime_factors(n//d)


def generate(starts):
    certs={}
    previous={}
    def build(p):
        if p==2 or p in certs:
            return
        factors=sorted(prime_factors(p-1))
        for r in set(factors):
            build(r)
        for a in range(2,p):
            if pow(a,p-1,p)==1 and all(gcd(pow(a,(p-1)//r,p)-1,p)==1
                                       for r in set(factors)):
                certs[p]=[a,factors]
                return
        raise ValueError(f"No certificate for {p}")
    for _,p in starts:
        build(p)
        if p==2:
            continue
        q=p-1
        while not probable(q):
            q-=1
        build(q)
        previous[p]=q
    (HERE/"record-certificates.json").write_text(json.dumps(
        {"primes":certs,"previous":previous},sort_keys=True,separators=(",",":"))+"\n")


def verify_list(starts):
    data=json.loads((HERE/"record-certificates.json").read_text())
    verified={2}
    for n,(a,factors) in sorted((int(k),v) for k,v in data["primes"].items()):
        assert n>2 and factors and set(factors)<=verified and prod(factors)==n-1
        assert pow(a,n-1,n)==1
        assert all(gcd(pow(a,(n-1)//r,n)-1,n)==1 for r in set(factors))
        verified.add(n)  # Lucas' criterion using the complete factorization of n-1
    assert [r for r,_ in starts] == list(range(1,86))
    assert all(x<y for (_,x),(_,y) in zip(starts,starts[1:]))
    assert starts[0][1]==2 and starts[-1][1]==101412319996363309069
    count=0
    last=None
    for rank,p in starts[1:]:
        q=data["previous"][str(p)]
        assert p in verified and q in verified and 2<=q<p
        for u in range(q+1,p):
            assert any(not strong_probable_prime(u,a) for a in BASES)
        if p>200:
            assert 3*(p-q) < (q.bit_length()-1)**2
            count+=1
        last=(rank,p,q,p-q)
    print(f"Primality: {len(verified)} Lucas-certified primes including 2; 84 predecessors.")
    print(f"Large records satisfying 3g < floor(log2 q)^2: {count}; last {last}.")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate",action="store_true")
    args=parser.parse_args()
    starts=[tuple(map(int,l.split())) for l in (HERE/"record-starts.txt").read_text().splitlines()
            if l.strip() and not l.lstrip().startswith("#")]
    if args.generate:
        generate(starts)
    finite_geometry()
    verify_list(starts)
