"""Verify the finite part of the proof for Firoozbakht's OEIS A246780."""
from verify_record_gaps import small_primes


def integer_width(p, j):
    target = p**(j+1)
    low, high = 0, p*p
    while high-low>1:
        mid=(low+high)//2
        if (p+mid)**j <= target:
            low=mid
        else:
            high=mid
    assert (p+low)**j <= target < (p+low+1)**j
    return low


if __name__=="__main__":
    primes=small_primes(3299)
    assert len(primes)==463 and primes[-1]==3299
    widths=[integer_width(p,j) for j,p in enumerate(primes,1)]
    jumps=[j for j in range(1,len(widths)) if widths[j]-widths[j-1]>1]
    assert jumps==[4,6,9,30]
    records=[]
    for j,w in enumerate(widths[:31],1):
        if not records or w>records[-1][1]:
            records.append((j,w))
    assert records[-1]==(31,21) and len(records)==16
    missing = sorted(set(range(21)) - set(widths))
    assert missing == [0, 1, 5, 7, 10, 20]
    print("Record (first index, integer width) through index 31:", records)
    print("Upward steps larger than one before index 463:", jumps)
    print("Missing integer widths through 20:", missing)
