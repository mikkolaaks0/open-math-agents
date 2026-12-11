"""Extend A246777 using Axler's bounds and the supplied prime certificates."""
from fractions import Fraction as F
from math import floor
import json

from verify_record_values import LOG2, HERE, log_unit, verify, width

# Published pi(p) for ranks 75 through 85 in the Rising Gap table.
PUBLISHED_INDICES = [
    34952141021660495, 135962332505694894, 160332893561542066,
    360701908268316580, 408333670434942092, 423731791997205041,
    426181820436140029, 428472240920394477, 477141032543986017,
    1524717378371224128, 2251483061895611799,
]


def published_compare(p, j, target):
    """Compare p**(1+1/j) with integer target, using two elementary log bounds."""
    assert 0<j and target>=p
    s=p.bit_length()-1
    a,b=log_unit(F(p,2**s))
    l,h=s*LOG2[0]+a,s*LOG2[1]+b
    u=F(target-p,p)
    if j*u<l:
        return 1
    if j*(u-u*u/2)>h:
        return -1
    raise ArithmeticError((p,j,target))


def margin(p,q):
    assert 19027490297<=p<q
    s=p.bit_length()-1
    a,b=log_unit(F(p,2**s))
    l=s*LOG2[0]+a
    h=s*LOG2[1]+b
    # Axler (2018), INTEGERS 18 #A52, Propositions 3 and 5.
    coefficients_lo=[1,1,2,F("5.85"),F("23.85"),F("119.25"),F("715.5"),F("5008.5")]
    coefficients_hi=[1,1,2,F("6.15"),F("24.15"),F("120.75"),F("724.5"),6601]
    jlo=p*sum(c/h**k for k,c in enumerate(coefficients_lo,1))
    jhi=p*sum(c/l**k for k,c in enumerate(coefficients_hi,1))
    assert 0<l<=h<jlo<jhi
    low,high=p*l/jhi,p*h/(jlo-h)
    assert floor(low)==floor(high), (p, float(low),float(high))
    return floor(low)-(q-p)


if __name__=="__main__":
    starts=[tuple(map(int,l.split())) for l in (HERE/"record-starts.txt").read_text().splitlines()
            if l.strip() and not l.lstrip().startswith("#")]
    verify(starts)
    regions=json.loads((HERE/"record-values.json").read_text())["regions"]
    values=[(rank,margin(p,q)) for rank,p,q,_ in regions]
    print("A246777 (rank, margin)", values)
    assert values[0]==(75,228)
    for (rank,p,q,backwards),(rank2,v),j in zip(regions,values,PUBLISHED_INDICES,strict=True):
        assert rank==rank2
        assert published_compare(p,j,q+v)==1
        assert published_compare(p,j,q+v+1)==-1
        good=[m for m,r in enumerate(backwards,1)
              if published_compare(r,j-m,p)==1 and published_compare(r,j-m,q)==-1]
        analytic=[]
        for m,r in enumerate(backwards,1):
            low,high=width(r)
            if p-r<low and high<=q-r:
                analytic.append(m)
        assert analytic==good
        assert published_compare(backwards[-1],j-len(backwards),p)==-1
        assert good and good==list(range(good[0],good[-1]+1))
        print("Index-table check:",rank,good[0],good[-1],len(good),v)
