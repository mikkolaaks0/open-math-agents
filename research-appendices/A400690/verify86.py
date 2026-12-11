"""Verify the complete finite arithmetic certificate using Python's standard library."""
from functools import cache
from math import isqrt, prod
from pathlib import Path
import json

d=json.loads(Path(__file__).with_name("span86.json").read_text())
a,b=d["start"],d["end"]
@cache
def prime(n):
    if n<2000: return n>1 and all(n%q for q in range(2,isqrt(n)+1))
    g,fs=d["certificates"][str(n)]
    return (all(1<q<n and e>0 and prime(q) for q,e in fs)
            and prod(q**e for q,e in fs)==n-1 and pow(g,n-1,n)==1
            and all(pow(g,(n-1)//q,n)!=1 for q,e in fs))
primes=d["primes"]
assert primes==sorted(set(primes)) and primes[0]==a and primes[-1]==b
assert all(prime(p) for p in primes)
assert max(y-x for x,y in zip(primes,primes[1:]))<=8
for n in range(a-8,b+9):
    if n in primes: continue
    c=d["composite"][str(n)]
    assert 1<c<n and n%c==0
assert len(primes)==21 and b-a==86
print(f"Verified maximal cluster {a}..{b}, span 86, {len(primes)} consecutive primes.")
