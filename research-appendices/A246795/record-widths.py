"""Verify strict increase of 85 record widths and recover A246789 values."""
from fractions import Fraction as F
from math import floor
from pathlib import Path

from verify_record_values import LOG2,log_unit

HERE=Path(__file__).resolve().parent


def indexed_width(p,j):
    s=p.bit_length()-1
    a,b=log_unit(F(p,2**s))
    l,h=(s*LOG2[0]+a)/j,(s*LOG2[1]+b)/j
    assert 0<l<=h<1
    # Truncate exp(u)-1 at degree 16 and dominate its positive tail by
    # a geometric series with common ratio h/18 after the 17th term.
    term_lo=term_hi=F(1)
    sum_lo=sum_hi=F(0)
    for k in range(1,17):
        term_lo*=l/k
        term_hi*=h/k
        sum_lo+=term_lo
        sum_hi+=term_hi
    return p*sum_lo,p*(sum_hi+term_hi*h/(17*(1-h/18)))


def table(filename):
    return dict(tuple(map(int,line.split()))
                for line in (HERE/filename).read_text().splitlines()
                if line.strip() and not line.startswith("#"))


if __name__=="__main__":
    primes=table("record-starts.txt")
    indices=table("record-indices.txt")
    assert set(indices)==set(range(1,83))
    # Rising Gap table entries after the end of the A005669 b-file.
    indices.update({83:477141032543986017,84:1524717378371224128,
                    85:2251483061895611799})
    assert set(primes)==set(indices)==set(range(1,86))
    bounds=[(F(2),F(2))]  # 2^(1+1/1)-2 is exactly 2
    assert primes[1]==2 and indices[1]==1
    for rank in range(2,86):
        bounds.append(indexed_width(primes[rank],indices[rank]))
    assert all(hi<lo_next for (_,hi),(lo_next,_) in zip(bounds,bounds[1:]))
    assert all(floor(lo)==floor(hi) for lo,hi in bounds)
    terms=[floor(lo) for lo,_ in bounds]
    print("All 84 adjacent comparisons strictly increasing; all floors determined.")
    print("Equal consecutive floors at ranks:",[i for i in range(1,85) if terms[i-1]==terms[i]])
    print("A246789, ranks 75 through 85:",terms[74:])
