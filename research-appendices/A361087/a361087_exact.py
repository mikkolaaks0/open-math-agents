"""Second search over normalized cube sections, using exact integer row elimination."""
from fractions import Fraction
from itertools import combinations_with_replacement
from functools import reduce
from math import gcd, lcm
from pathlib import Path
import json

HERE = Path(__file__).parent

def rref_null(rows, n):
    basis = {}
    for row in rows:
        row = list(row)
        for j in sorted(basis):
            b = basis[j]
            if row[j]:
                row = [b[j]*x - row[j]*y for x,y in zip(row, b)]
                g = reduce(gcd, row)
                if g > 1: row = [v//g for v in row]
        pivot = next((j for j in range(n) if row[j]), None)
        if pivot is not None: basis[pivot] = row
    if len(basis) == n: return None
    ans = [Fraction(0) for _ in range(n)]
    free = next(i for i in range(n) if i not in basis)
    ans[free] = Fraction(1)
    for j in sorted(basis, reverse=True):
        row = basis[j]
        ans[j] = -sum(row[k]*ans[k] for k in range(j+1,n))/row[j]
    multiplier = lcm(*(x.denominator for x in ans))
    result = tuple(int(x*multiplier) for x in ans)
    assert any(result) and all(sum(a*b for a,b in zip(result,r))==0 for r in rows)
    return result

def run(n,bound,K):
    vertices = [tuple(1 if mask>>j&1 else -1 for j in range(n)) for mask in range(2**n)]
    # Enumerate by signed sums independently; cache identical row sets for exact elimination.
    mask_for = lambda w,level: sum(1<<j for j,r in enumerate(vertices) if sum(v*x for v,x in zip(r,w))==level)
    sections = {}
    for w in combinations_with_replacement(range(bound+1),n):
        norm = sum(x*x for x in w)
        for c in range(1,3):
            if (sum(w)-c)%2 or norm < K*c*c:continue
            mask = mask_for(w,c)
            if mask not in sections:
                obstruction = rref_null([r for j,r in enumerate(vertices) if mask>>j&1],n)
                sections[mask] = obstruction
            if norm > K*c*c: assert sections[mask] is not None
    # Keep each distinct kernel vector and the bitmap of vertices it annihilates.
    pool = sorted(set(v for v in sections.values() if v is not None),key=lambda t:(sum(x*x for x in t),t))
    universe = set(mask for mask,cert in sections.items() if cert is not None)
    represented = [(v,mask_for(v,0)) for v in pool]
    # A short ordered cover lets the Lean checker find its own witness.
    keep=[]
    while universe:
        i=max(range(len(represented)),key=lambda j:sum(mask & ~represented[j][1] == 0 for mask in universe))
        v,alphabet=represented.pop(i)
        keep.append([v, str(alphabet)])
        universe={mask for mask in universe if mask & ~alphabet}
    out={'dimension':n,'distinctSections':len(sections),'distinctKernelVectors':len(pool),'cover':keep}
    (HERE/f'a361087-witness{n}.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
    print(n, len(sections),len(pool),len(keep),flush=True)

if __name__=='__main__':
    run(6,6,59)
    run(7,14,203)
