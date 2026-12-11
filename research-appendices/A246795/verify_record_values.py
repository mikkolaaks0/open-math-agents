"""Recover both endpoints of the A182134 witness block without knowing prime ranks."""
import argparse
from fractions import Fraction as F
import json
from math import gcd, prod

from verify_record_gaps import BASES, HERE, prime_factors, probable, strong_probable_prime


def log_unit(t):
    """Rational lower and upper bounds on log(t) for 1 <= t <= 2."""
    z=(t-1)/(t+1)
    assert 0<=z<=F(1,3)
    terms=15
    low=2*sum(z**(2*i+1)/(2*i+1) for i in range(terms))
    high=low+2*z**(2*terms+1)/((2*terms+1)*(1-z*z))
    scale=10**12
    return F(int(low*scale),scale),F(int(high*scale)+1,scale)


LOG2=log_unit(F(2))


def width(x):
    assert x>2953652287
    s=x.bit_length()-1
    a,b=log_unit(F(x,2**s))
    l=s*LOG2[0]+a
    h=s*LOG2[1]+b
    # Dusart (2010), Theorem 6.9, equation (6.7).
    jlo=x/h*(1+1/h+2/h**2)
    jhi=x/l*(1+1/l+F(2334,1000)/l**2)
    assert jlo>h>0
    return x*l/jhi,x*h/(jlo-h)


def nearby(n,direction):
    n+=direction
    while not probable(n):
        n+=direction
    return n


def generate(starts):
    regions=[]
    all_primes=set()
    for rank,start in starts:
        if rank<75:
            continue
        following=nearby(start,1)
        backwards=[start]
        while True:
            q=nearby(backwards[-1],-1)
            backwards.append(q)
            if width(q)[1]<start-q:
                break
        regions.append([rank,start,following,backwards[1:]])
        all_primes.update([following,*backwards])
    certs={}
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
    for p in sorted(all_primes):
        build(p)
    (HERE/"record-values.json").write_text(json.dumps(
        {"primes":certs,"regions":regions},sort_keys=True,separators=(",",":"))+"\n")


def verify(starts):
    data=json.loads((HERE/"record-values.json").read_text())
    verified={2}
    for n,(a,factors) in sorted((int(k),v) for k,v in data["primes"].items()):
        assert n>2 and factors and set(factors)<=verified and prod(factors)==n-1
        assert pow(a,n-1,n)==1
        assert all(gcd(pow(a,(n-1)//r,n)-1,n)==1 for r in set(factors))
        verified.add(n)
    assert [r[0] for r in data["regions"]]==list(range(75,86))
    for rank,start,following,backwards in data["regions"]:
        assert dict(starts)[rank]==start
        ladder=[following,start,*backwards]
        assert all(p in verified for p in ladder)
        for b,a in zip(ladder,ladder[1:]):
            assert a<b and all(any(not strong_probable_prime(u,t) for t in BASES)
                               for u in range(a+1,b))
        good=[]
        ambiguous=[]
        for m,q in enumerate(backwards,1):
            low,high=width(q)
            if start-q<low and high<=following-q:
                good.append(m)
            elif not (high<=start-q or following-q<low):
                ambiguous.append(m)
        assert width(backwards[-1])[1]<start-backwards[-1]
        assert not ambiguous, (rank, ambiguous)
        print(rank, start, good[0],good[-1],len(good))
        assert good==list(range(good[0],good[-1]+1))
    print(f"{len(verified)} Lucas-certified primes for the local prime ladders.")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate",action="store_true")
    args=parser.parse_args()
    starts=[tuple(map(int,l.split())) for l in (HERE/"record-starts.txt").read_text().splitlines()
            if l.strip() and not l.lstrip().startswith("#")]
    if args.generate:
        generate(starts)
    verify(starts)
