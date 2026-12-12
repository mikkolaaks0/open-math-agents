"""Rational verification of mass-weighted deletion for all odd n >= 9.

The supplied cuts file contains a tree in prefix order. A letter S, Z,
R or M followed by an integer j splits a box on that axis at j/8192.
The leaf codes em, en and re mean infeasible, energy and deletion.
Running this script also checks an independent longest-edge subdivision.
"""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from collections import Counter

GRID = 8192
ROOT = ((0, GRID), (0, GRID), (0, GRID), (0, 2 * GRID))
N = 9

def sqrt_lo(x):
    return F(isqrt((x.numerator * GRID**2) // x.denominator), GRID)

def sqrt_hi(x):
    lo = sqrt_lo(x)
    return lo if lo*lo == x else lo+F(1,GRID)

def select(box, margin=F(0)):
    (sl,sh),(zl,zh),(rl,rh),(ml,mh) = [(F(a,GRID), F(b,GRID)) for a,b in box]
    if zl > sh:
        return "empty"
    sl, zh = max(sl,zl), min(sh,zh)
    tl, th = rl*(2-rl), rh*(2-rh)
    g = max(0,zl+rl-1,1-zh-rh)
    ml = max(ml,F(1,15),1-sh**2,(2-rh)*(1-zh),tl+g*(2-g))
    if ml>mh:
        return "empty"
    ul,uh = max(0,ml-th),max(0,mh-tl)
    b = 2*ml*(1-ml/N)
    j = max(0,(1-th)*ml, min(tl*(1-tl), th*(1-th)) + min(ul*(1-ul),uh*(1-uh)))
    b1 = max(0,(1-2*mh)*b,2*(1-4*mh/N)*j)
    gain = F(2,3)*(675*b+291*b1-182*sh**2/N)/1000
    if gain >= 1-sl**2:
        return "energy"
    if uh<1 and zh+1-rl+uh<2:
        d=uh/(1+sqrt_lo(1-uh))
        rho=min(sh,(1-rl)*zh+sqrt_hi(th)*sqrt_hi(max(0,sh**2-zl**2)))
        if d + margin < F(3,8)*(1+sl**2-2*rho):
            return "removal"
    return None

def verify(margin=F(0)):
    counts=dict.fromkeys(("empty","energy","removal","split"),0)
    todo=[ROOT]
    while todo:
        box=todo.pop()
        kind=select(box, margin)
        if kind is not None:
            counts[kind]+=1
            continue
        axis=max(range(4),key=lambda j:box[j][1]-box[j][0])
        a,b=box[axis]
        m=(a+b)//2
        assert a<m<b
        todo.extend((box[:axis]+((a,m),)+box[axis+1:], box[:axis]+((m,b),)+box[axis+1:]))
        counts["split"]+=1
    assert sum(counts.values())==2*counts["split"]+1
    return counts


def verify_cuts(margin=F(0)):
    tokens = iter(Path(__file__).with_name("cuts.txt").read_text(encoding="ascii").split())
    counts = Counter()
    todo = [ROOT]
    while todo:
        box = todo.pop()
        token = next(tokens)
        if token in ("em","en","re"):
            kind = select(box, margin)
            assert kind is not None and kind[:2] == token, (token, box)
            counts[kind] += 1
        else:
            axis = "SZRM".index(token[0])
            split = int(token[1:])
            lo, hi = box[axis]
            assert lo < split < hi
            todo.append(box[:axis] + ((split, hi),) + box[axis+1:])
            todo.append(box[:axis] + ((lo, split),) + box[axis+1:])
            counts["split"] += 1
    assert next(tokens, None) is None
    assert sum(counts.values()) == 2*counts["split"] + 1
    return dict(counts)


def witness_identity():
    assert 20**31 < 2**134
    # The following polynomials in n are of degree at most four.
    # Agreement at five distinct integers proves equality everywhere.
    for n in range(9,14):
        d = 225*n*(n-1)-(52*n+23)
        v = 30*n-(n+40)
        t = n-9
        gap = 2*n*d*v - 2*n*(n-1)*v*2*(52*n+23) - (n-3)*d*(31*n+40)
        assert gap == 43*n**4 - 1870*n**3 + 31886*n**2 - 36299*n - 2760
        assert gap == 1172208 + 208627*t + t**2*(43*(t-4)**2 + 22*t + 1606)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that all predicates are checked")
    witness_identity()
    print("integer witness bounds and quartic identity verified")
    print("optimized cover", verify_cuts())
    strict = verify_cuts(F(1,1000000))
    assert strict == dict(empty=32, energy=228, removal=113, split=372)
    print("strict cover with 1/1000000 extra margin", strict)
    quantitative = verify(F(1,1000))
    print("quantitative cover with 1/1000 extra margin", quantitative)
