"""Finite certificates for the genus argument on x²+y²+125z²."""
from itertools import product
from math import isqrt


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1],
            a[2] * b[0] - a[0] * b[2],
            a[0] * b[1] - a[1] * b[0])


def dot(a, b):
    return a[0]*b[0] + a[1]*b[1] + 5*a[2]*b[2]


def similarity_planes(p):
    """Third-coordinate zero planes supplied by norm-p² similarities of <1,1,5>."""
    vecs = []
    for z in range(-isqrt(p*p//5), isqrt(p*p//5) + 1):
        for x in range(-p, p+1):
            rem = p*p - x*x - 5*z*z
            if rem < 0:
                continue
            y = isqrt(rem)
            if y*y == rem:
                vecs.extend((x, s, z) for s in sorted({y, -y}))
    planes = {}
    for a, b in product(vecs, repeat=2):
        if dot(a,b) != 0:
            continue
        f, g, h = cross(a, b)
        if any(k % p for k in (5*f, 5*g, h)):
            continue
        c = 5*f//p, 5*g//p, h//p
        assert (dot(a,a),dot(b,b),dot(c,c)) == (p*p,p*p,5*p*p)
        assert (dot(a,b),dot(a,c),dot(b,c)) == (0,0,0)
        assert (c[2] % 5) != 0
        inv = pow(c[2], -1, 5)
        plane = -a[2]*inv % 5, -b[2]*inv % 5
        planes[plane] = (a, b, c)
    return planes


def sign_swap_orbit(x, y):
    return {(s*a % 5, t*b % 5)
            for a,b in ((x,y), (y,x)) for s,t in product((-1,1),repeat=2)}


def main():
    normals = list(product(range(5), repeat=2))
    for p in (3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        planes = similarity_planes(p)
        misses = [(x,y) for x,y in normals if (x,y)!=(0,0)
                  and not any((a*x+b*y)%5==1 for a,b in planes)]
        if p >= 11:
            assert not misses
        if p == 7:
            assert set(misses) == sign_swap_orbit(0,2)
        print(p, len(planes), "misses", [n for n in misses if n == min(sign_swap_orbit(*n))])
    populations = set()
    for x,y in normals[1:]:
        reachable = {u for a,b in normals if (a*x+b*y)%5==1
                     for u in sign_swap_orbit(a,b)}
        populations.add(len(reachable))
    assert populations == {16,24}
    print("Possible orbit-union sizes:", sorted(populations))


if __name__ == "__main__":
    main()
