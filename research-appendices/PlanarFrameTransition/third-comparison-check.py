"""Verify the rational interval certificate for the seven-to-nine comparison."""

from fractions import Fraction as Q
from itertools import product
from math import isqrt


N = 9
M = N - 1
QEXP = Q(1841, 2000)
ROOT_GRID = 1 << 20


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def negate(a):
    return -a[1], -a[0]


def subtract(a, b):
    return add(a, negate(b))


def multiply(a, b):
    terms = [x * y for x, y in product(a, b)]
    return min(terms), max(terms)


def scale(a, k):
    return multiply(a, (k, k))


def square(a):
    values = (a[0] ** 2, a[1] ** 2)
    low = 0 if a[0] <= 0 <= a[1] else min(values)
    return low, max(values)


def sqrt_floor(x):
    assert x >= 0
    return Q(isqrt((x * ROOT_GRID**2).numerator // (x * ROOT_GRID**2).denominator), ROOT_GRID)


def sqrt_range(a):
    lower = sqrt_floor(max(0, a[0]))
    hi = max(0, a[1])
    upper = sqrt_floor(hi)
    if upper**2 < hi:
        upper += Q(1, ROOT_GRID)
    return lower, upper


def rpow_floor(a, p, grid):
    """Round a nonnegative rational power down, using an integer comparison."""
    assert a >= 0 and p >= 0
    target_num = a.numerator**p.numerator * grid**p.denominator
    target_den = a.denominator**p.numerator
    lower, upper = 0, (max(1, a) + 1) * grid
    upper = int(upper) + 1
    while upper - lower > 1:
        mid = (lower + upper) // 2
        if mid**p.denominator * target_den <= target_num:
            lower = mid
        else:
            upper = mid
    return Q(lower, grid)


def f(N, x, a, g):
    return 2 * x * (N - x) * (a + g * max(0, 1 - 2 * x))


def validate():
    z0 = rpow_floor(Q(2), 1 - QEXP, 10**7)
    alpha = z0 - 1
    gamma = alpha - z0 * QEXP * (1 - QEXP) / 2
    binom3 = QEXP * (QEXP - 1) * (QEXP - 2) / 6
    beta = 1 - z0 * (QEXP + Q(3, 4) * binom3)
    assert 0 < beta < 1 and gamma > 0 and (N - 1) * alpha > N * gamma
    assert (1 - QEXP) * 13 >= 1 and 2 * Q(M, N)**13 < 1
    assert f(N, 2, alpha, gamma) > 1
    competitor_r = Q(1283, 10000)
    competitor_b = (1 - competitor_r) / 2
    precision = 10**7
    a = rpow_floor(competitor_r, 2 * QEXP, precision) + Q(1, precision)
    b = rpow_floor(competitor_b, QEXP, precision) + Q(1, precision)
    assert 3 * a + 2 * b < 1
    return alpha, gamma, beta


def lower_moment(s, z, r):
    """Lower bound for the smaller eigenvalue, including centered covariance."""
    c = 1 - r[1], 1 - r[0]
    perpendicular_sq = r[0] * (2 - r[0]), r[1] * (2 - r[1])
    v = sqrt_range(perpendicular_sq)
    w = sqrt_range(subtract(square(s), square(z)))
    centered = []
    for sx, sy in product((z, negate(z)), (w, negate(w))):
        xsum, ysum = subtract(sx, c), subtract(sy, v)
        mixed = subtract(negate(multiply(c, v)), scale(multiply(xsum, ysum), Q(1, M)))
        centered.append((square(ysum)[0] + square(mixed)[0]) / M)
    lower = max(1 - s[1]**2,
                (2 - r[1]) * (1 - z[1]),
                perpendicular_sq[0] + min(centered),
                2 * (M / (N + s[1]))**13)
    return lower, c, perpendicular_sq, v


def box_decision(s, z, r, mu, alpha, gamma, beta):
    if z[0] > s[1]:
        return "empty"
    s = max(s[0], z[0]), s[1]
    z = z[0], min(z[1], s[1])
    mu_low, c, v_sq, v = lower_moment(s, z, r)
    mu = max(mu[0], mu_low), mu[1]
    if mu[0] > mu[1]:
        return "empty"
    required = 1 - (1 - beta) * s[0]**2
    if f(N, mu[0], alpha, gamma) >= required:
        return "pass"

    B = 2 * mu[0] * (N - mu[0]), 2 * mu[1] * (N - mu[1])
    residual_hi = max(0, mu[1] - v_sq[0])
    pair_sq_sum = add(multiply((N - 2 * mu[1], N - 2 * mu[0]), square(c)),
                      (mu[0] - 1, mu[1] - 1))
    pair_sq_lower = max(0, pair_sq_sum[0])
    B_bulk = max(0, B[0] - 2 * (M - pair_sq_lower))
    bulk = B_bulk * max(0, 1 - 2 * residual_hi)

    max_dot = 1
    if residual_hi < v_sq[0]:
        u = sqrt_range((1 - residual_hi, 1 - residual_hi))[1]
        w = sqrt_range((residual_hi, residual_hi))[1]
        max_dot = min(1, c[1] * u + v[1] * w)
    outlier = 2 * pair_sq_lower * (1 - max_dot**2)
    return "pass" if alpha * B[0] + gamma * (bulk + outlier) >= required else "split"


def verify():
    alpha, gamma, beta = validate()
    todo = [(((Q(0), Q(1)),) * 3 + ((Q(0), Q(2)),), 0)]
    passed = skipped = split = max_depth = 0
    while todo:
        box, depth = todo.pop()
        max_depth = max(max_depth, depth)
        decision = box_decision(*box, alpha, gamma, beta)
        if decision == "empty":
            skipped += 1
            continue
        if decision == "pass":
            passed += 1
            continue
        if depth >= 64 or split >= 120_000:
            raise RuntimeError(f"unverified box {box}")
        axis = max(range(4), key=lambda k: (box[k][1] - box[k][0]) / (2 if k == 3 else 1))
        low, high = box[axis]
        mid = (low + high) / 2
        todo.append((box[:axis] + ((low, mid),) + box[axis + 1:], depth + 1))
        todo.append((box[:axis] + ((mid, high),) + box[axis + 1:], depth + 1))
        split += 1
    assert passed + skipped == split + 1
    return passed, skipped, split, max_depth


if __name__ == "__main__":
    print("verified; passing boxes, empty boxes, subdivisions, maximum depth:", *verify())
