# SPDX-License-Identifier: Apache-2.0
"""A parent-child inequality for the square lattice.
The rational projection routines and first set of directions below
are adapted from Ajaypal260, lefttosolve2/open-math-agents PR #283980,
under Apache-2.0. Modified to enumerate exceptional types and verify
a transfer potential over all their possible successor multisets.

Exact projected-simplex certificate for the square-lattice walk upper bound.

The direction matrices are suggestions for making enumeration inexpensive.
All valid cuts are recomputed from the rational vertices.
"""
import itertools
import json
import math
from fractions import Fraction as F
import sys

P = 105432502045487
Q = 39656386815908
LAM = F(P, Q)
H = 2**60


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def solve(rows, rhs):
    """Return the unique solution over Q, or None for a singular system."""
    n = len(rows)
    mat = [[F(t) for t in row] + [F(r)] for row, r in zip(rows, rhs, strict=True)]
    for j in range(n):
        i = next((k for k in range(j, n) if mat[k][j]), None)
        if i is None:
            return None
        mat[i], mat[j] = mat[j], mat[i]
        pivot = mat[j][j]
        mat[j] = [v / pivot for v in mat[j]]
        for i in range(n):
            if i != j and mat[i][j]:
                c = mat[i][j]
                mat[i] = [x-c*y for x, y in zip(mat[i], mat[j], strict=True)]
    return [row[-1] for row in mat]


def vertices(w, g, B, U):
    """Project the closed simplex to integer test directions."""
    n = len(w)
    out = [[F(0)]*(n+1)]
    for r in range(n+1):
        x = [F(B)]
        for j, weight in enumerate(w):
            d = (F(B, H*weight)*LAM**j if j == r else 0)
            x.append(LAM*x[-1] - d)
        x[0] /= g
        out.append([dot(row, x) for row in U])
    return out


def integer_rows(rows):
    D = math.lcm(*(v.denominator for row in rows for v in row))
    return D, [[int(D*v) for v in row] for row in rows]


def slabs(verts, k):
    """For the first k coordinates, propose normals with last entry > 0.

    The cut's lower and upper ends use every vertex, so any proposed
    normal works. Include the coordinate direction unconditionally.
    """
    v = [row[:k] for row in verts]
    D, V = integer_rows(v)
    normals = {(0,)*(k-1) + (1,)}
    for p, *others in itertools.combinations(v, k):
        rows = [[a-b for a, b in zip(x[:-1], p[:-1], strict=True)] for x in others]
        c = solve(rows, [p[-1]-x[-1] for x in others])
        if c is None:
            continue
        h = math.lcm(*(t.denominator for t in c))
        hvec = tuple(int(t*h) for t in c) + (h,)
        vals = [dot(hvec, row) for row in V]
        if vals.count(min(vals)) >= k or vals.count(max(vals)) >= k:
            normals.add(hvec)
    cuts = []
    for a in sorted(normals):
        vals = [dot(a, row) for row in V]
        cuts.append((-((-min(vals))//D), max(vals)//D, a[:-1], a[-1]))
    return cuts


def integer_points(verts):
    prefixes = [()]
    sizes = []
    for k in range(1, len(verts[0])+1):
        cuts = slabs(verts, k)
        children = []
        for p in prefixes:
            bounds = [(l-dot(a, p), h-dot(a, p), b) for l, h, a, b in cuts]
            lo = max(-((-l)//b) for l, h, b in bounds)
            hi = min(h//b for l, h, b in bounds)
            children.extend(p+(t,) for t in range(lo, hi+1))
        prefixes = children
        sizes.append(len(prefixes))
    print("prefix counts", sizes, file=sys.stderr)
    return prefixes



TESTS = [
    ([320, 410, 528, 515, 538, 442, 176, 186], [
        (128, 60, [
            [-373364, 3158, -1144, 191, -17, -1, 0, 0, 0],
            [487326, -924, 1323, -209, 34, -14, -9, -1, -1],
            [150851, 1335, -1062, 131, -129, 50, 3, -1, 0],
            [-516109, -61, 1240, -241, -9, 27, -9, 0, 0],
            [55450, -1953, 840, 32, 11, 27, -15, 2, -1],
            [333395, -208, 83, 25, 10, -59, 4, 3, 0],
            [844585, -1521, 229, 56, -182, 38, -6, 1, 0],
            [-334066, -518, -30, 390, -212, 34, 11, -1, 0],
            [502600, -1253, -1029, 626, -163, 29, -4, -2, 1],
        ]),
        (64, 59, [
            [186682, -3158, 1144, -191, 17, 1, 0, 0, 0],
            [-243663, 924, -1323, 209, -34, 14, 9, 1, 1],
            [27725, -1953, 840, 32, 11, 27, -15, 2, -1],
            [182629, -1274, -178, 110, 138, -77, 6, 1, 0],
            [-167033, -518, -30, 390, -212, 34, 11, -1, 0],
            [-22444, 1576, 325, 6, -208, 64, -15, 1, 0],
            [326829, 1408, 40, 170, -91, 3, -17, 3, -2],
            [278039, -2889, -179, 25, 16, 33, 5, -3, 0],
            [-308281, -981, 850, -608, 146, -14, 13, 3, 0],
        ]),
        (1, 58, [
            [107, 216, -117, -506, 282, -21, -2, -1, 0],
            [2207, 463, -880, 998, -358, 48, -2, -4, 0],
            [4884, 921, 325, 13, -175, 82, -19, -3, -1],
            [8167, -4130, 1134, 449, -118, 42, -28, -1, -1],
            [827, 4118, -1143, 283, 138, -93, -3, 0, -1],
            [-2623, -2613, 264, -393, 97, -29, 32, -5, 3],
            [-2691, 401, -29, 699, -258, 128, -41, -1, 0],
            [1826, 4047, -485, -416, -7, 3, -11, 0, 1],
            [-2733, -2013, 2469, -151, -107, 1, 6, -1, -1],
        ]),
    ]),

]


# New part. Work with scaled deficits D_j = P x_j - Q x_{j+1}.
WEIGHTS, GROUPS = TESTS[0]
T = F(33, 20)
AIM = F(6, 5)


def possible_sum(x, count):
    """Necessary conditions on a sum of at most 'count' weights."""
    if not 0 <= x <= count * H:
        return False
    for r in range(1, 8):
        if x >= (count - 1) * H + (1 << (52 + r)) and x % (1 << r):
            return False
    return True


def exceptional(g, exponent, U):
    """Include every state type with C < T x_0 in this dyadic stratum."""
    B = 1 << exponent
    n = len(WEIGHTS) + 1
    assert len(U) == n and all(len(row) == n for row in U)
    assert all(type(v) is int for row in U for v in row)
    cols = [solve(U, [int(i == j) for i in range(n)]) for j in range(n)]
    assert None not in cols
    inv = [[int(v) if v.denominator == 1 else v for v in row]
           for row in zip(*cols, strict=True)]
    poly = vertices([w / T for w in WEIGHTS], g, B, U)
    coef = [F(H * w, Q) / LAM**j for j, w in enumerate(WEIGHTS)]
    for point in integer_points(poly):
        y = [dot(row, point) for row in inv]
        if any(t.denominator != 1 for t in y):
            continue
        x = list(map(int, y))
        assert tuple(dot(row, x) for row in U) == point
        x[0] *= g
        if not (0 < x[0] <= B) or (g != 1 and x[0] <= B // 2):
            continue
        if not possible_sum(x[0], 1) or not possible_sum(x[1], 3):
            continue
        d = tuple(P * a - Q * b for a, b in zip(x[:-1], x[1:], strict=True))
        if min(d) < 0:
            continue
        cost = dot(coef, d)
        if cost < T * x[0]:
            yield x[0], x[1], d, cost


def options(parent, states):
    """Superset of the multisets of exceptional children of this parent."""
    _, total, d, _ = parent
    cap = d[1:]
    yield ()
    singles = []
    by_weight = {}
    for j, (v, _, dj, _) in enumerate(states):
        part = dj[:-1]
        if v <= total and all(a <= b for a, b in zip(part, cap, strict=True)):
            yield (j,)
            singles.append((j, v, part))
            by_weight.setdefault(v, []).append((j, part))
    for (j, v, p), (k, u, q) in itertools.combinations_with_replacement(singles, 2):
        rem = total - v - u
        if rem < 0 or any(a+b > c for a, b, c in zip(p, q, cap, strict=True)):
            continue
        yield (j, k)
        # Three exceptional children exhaust the row. All sums must be exact.
        for m, r in by_weight.get(rem, ()):
            if m >= k and all(a+b+c == e for a, b, c, e in zip(p, q, r, cap, strict=True)):
                yield (j, k, m)


def worst(row, p):
    return max(sum(p[j] for j in choice) for choice in row)


def verify():
    assert 0 < T - AIM and LAM > 0 and min(WEIGHTS) > 0
    assert [(g, e) for g, e, _ in GROUPS] == [(128, 60), (64, 59), (1, 58)]
    states = []
    for g, e, U in GROUPS:
        group = list(exceptional(g, e, U))
        print("stride", g, "exceptional types", len(group), file=sys.stderr)
        states.extend(group)
    assert len(set(states)) == len(states) > 0
    rows = [list(options(s, states)) for s in states]
    counts = [sum(len(h) == k for row in rows for h in row) for k in range(4)]
    print("multisets by size", counts, file=sys.stderr)

    # Find candidate integer potentials. The proof below does not assume
    # convergence, uniqueness or optimality of this search.
    p = [0] * len(states)
    for it in range(60):
        q = [max(0, math.ceil(AIM * v - cost + worst(row, p) / LAM))
             for (v, _, _, cost), row in zip(states, rows, strict=True)]
        if p == q:
            break
        p = q

    # Check every local inequality directly, including every retained choice.
    for i, ((v, _, _, cost), row) in enumerate(zip(states, rows, strict=True)):
        assert 0 <= p[i] <= (T - AIM) * v
        budget = (cost + p[i] - AIM * v) * LAM
        assert all(sum(p[j] for j in h) <= budget for h in row)
    print("iterations", it + 1, "positive potentials", sum(t > 0 for t in p),
          "max ratio", max(F(t, s[0]) for t, s in zip(p, states, strict=True)),
          file=sys.stderr)

    scale = H * sum(WEIGHTS)
    bound = LAM - AIM / (scale + (T - AIM) / LAM)
    unit = 10**32
    z = math.ceil(unit * bound)
    upper = f"{z // unit}.{z % unit:032d}"
    assert bound <= F(upper) < LAM - F(1, scale)
    assert F(upper) < F("2.65865124160008384951033471179834")
    print(json.dumps({"interval": ["2.6273856", upper]}))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    verify()
