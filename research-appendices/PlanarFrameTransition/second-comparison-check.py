"""Verify the rational inequalities in second-comparison.md, using integers only."""
from math import isqrt

D = 1 << 14
K = 100000
A, E, B = 8005, 2670, 2515


def verify():
    # 2^(1/9) > 1.08005 and the constants in the energy estimate.
    h = 108005
    assert h**9 < 2 * K**9
    assert h-K >= A
    assert 77*h-81*K >= 81*E
    assert (8*243 + 30)*h >= 2187*(K-B)
    assert 6*A > 7*E
    # The five-vector competitor uses r=9/47 and b=19/47.
    V, W, L = 44705470, 5294351, 100000000
    assert 19**8 * L**9 < 47**8 * V**9
    assert 9**16 * L**9 < 47**16 * W**9
    assert 2*(V+W) < L
    # A cube is a tuple of three closed integer intervals, scaled by D.
    todo = [((0,D), (0,D), (0,D))]
    passed = skipped = split = 0
    maxdepth = 0
    while todo:
        box = todo.pop()
        (sl,sh), (zl,zh), (rl,rh) = box
        if zl > sh:
            skipped += 1
            continue
        zh = min(zh,sh)
        sl = max(sl,zl)
        m = isqrt(rl*(2*D-rl))
        w2 = sh*sh-zl*zl
        w = isqrt(w2)
        w += int(w*w < w2)
        mu = max((D*D-sh*sh)//D, (2*D-rh)*(D-zh)//D,
                 (6*rl*(2*D-rl) + max(0,m-w)**2)//(6*D),
                 (2*D*(6*D)**9)//(7*D+sh)**9)
        assert 0 <= mu <= 7*D//2
        lhs = 2*mu*(7*D-mu)*(A*D+E*max(0,D-2*mu))
        rhs = D*(K*D*D-(K-B)*sl*sl)
        if lhs >= rhs:
            passed += 1
            continue
        axis = max(range(3), key=lambda i: box[i][1]-box[i][0])
        a,b = box[axis]
        c = (a+b)//2
        assert a < c < b, box
        maxdepth = max(maxdepth, (D//(b-a)).bit_length())
        todo.append(box[:axis]+((a,c),)+box[axis+1:])
        todo.append(box[:axis]+((c,b),)+box[axis+1:])
        split += 1
    assert passed + skipped == split + 1
    return passed, skipped, split, maxdepth


if __name__ == "__main__":
    print("verified; passing boxes, empty boxes, subdivisions, maximum dyadic level:", *verify())
