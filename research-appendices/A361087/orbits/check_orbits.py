"""Verify the stored hyperplane representatives using independent integer arithmetic."""
from collections import Counter
from fractions import Fraction
from math import factorial, gcd, prod
from pathlib import Path
import sys

def certify(path, expected, total):
    classes=set()
    optimum=Fraction(0)
    winners=[]
    actual=0
    for line in Path(path).read_text().splitlines():
        ws, ds=line.split(';')
        w=tuple(map(int,ws.split(',')))
        d=int(ds)
        n=len(w)
        assert w==tuple(sorted(w)) and w[0]>=0 and gcd(*w)==1 and 0<=2*d<=sum(w)
        assert (w,d) not in classes
        classes.add((w,d))
        # Taking the n+1st coordinate equal to 1 tests affine independence.
        values=[0]
        for z in w:
            values.extend([a+z for a in values])
        basis={}
        for m,t in enumerate(values):
            if t!=d: continue
            v=[(m>>j)&1 for j in range(n)]+[1]
            for j in range(n+1):
                if not v[j]: continue
                if j not in basis:
                    q=pow(v[j],-1,65521)
                    basis[j]=[k*q%65521 for k in v]
                    break
                k=v[j]
                for i in range(j,n+1): v[i]=(v[i]-k*basis[j][i])%65521
            if len(basis)==n: break
        assert len(basis)==n, (w,d)
        c=sum(w)-2*d
        orbit_size=factorial(n)*2**(n-w.count(0))//prod(factorial(t) for t in Counter(w).values())
        actual+=orbit_size if c else orbit_size//2
        if c:
            objective=Fraction(sum(z*z for z in w),c*c)
            if objective>optimum: optimum=objective; winners=[]
            if objective==optimum: winners.append((w,c))
    assert len(classes)==expected and actual==total,(len(classes),actual)
    print(f"n={n}, classes={len(classes)}, total hyperplanes={actual}, maximum={optimum}, maximizers={winners}")

if __name__=='__main__':
    certify(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
