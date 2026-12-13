"""Orbit enclosure for the Burrau scattering certificate.

The finite-time integrator through advance() is adapted from
sennsennsennshuu, lefttosolve2/open-math-agents PR 274744
(531eff0ecf40d469f2f1912e16ce1f8cc55eb554, Apache-2.0).
Changes include the initial radius, integration target, documentation,
safety checks, precision and rolling dyadic enclosures. The scattering analysis is new.
"""
import json
from collections import deque
from fractions import Fraction as Q
from math import isqrt

BITS = 400
S = 1 << BITS
U = 1 << 144
LEVELS = 11
MAX_SUFFIX = 1 << (LEVELS-1)
ORDER = 100
VAR_ORDER = 30


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def up(n, d):
    """Ceiling division for positive d."""
    require(d > 0, "positive divisor")
    return -(-n // d)


def dot(a, b, k):
    """Coefficient k of a product."""
    return sum(map(int.__mul__, a[:k + 1], b[k::-1]))


def tail(a, b, k):
    """Bound the omitted coefficient norm by suffix sums."""
    suffix = [0] * (len(b) + 1)
    for j in range(len(b) - 1, -1, -1):
        suffix[j] = suffix[j + 1] + abs(b[j])
    return sum(abs(x) * suffix[max(0, k + 1 - i)]
               for i, x in enumerate(a) if i + len(b) > k + 1)


def inverse_term(q, g, k, r):
    """Approximate q^(-r/2) on grid S, with input q on grid S^2."""
    if not k:
        return isqrt(S ** (2 * r + 2) // q[0] ** r)
    value = sum((2 * k + (r - 2) * j) * q[j] * g[k - j]
                for j in range(1, k + 1))
    return -value // (2 * k * q[0])


def inverse_error(q, qtail, g, r):
    """Residual error for the inverse power, in units of 1/S."""
    k = len(g) - 1
    high = tail(q[:k + 1], g, k) + qtail * sum(map(abs, g))
    return 16 * (1 + 2 * k + up(r * high, q[0]))


def lift(x, y):
    """Build all three edges from u and v."""
    return [x[0], x[1], y[0], y[1], x[0] - y[0], x[1] - y[1]]


def combine(f):
    """Map the three inverse-cube forces to u and v accelerations."""
    a, b, c, d, e, f = f
    return (-8*a - 4*c - 4*e, -8*b - 4*d - 4*f,
            -3*a - 9*c + 3*e, -3*b - 9*d + 3*f)


def step_size(y):
    """Candidate step only. Every step must pass the tube checks."""
    p, v = lift(y[:2], y[2:4]), lift(y[4:6], y[6:8])
    d = isqrt(min(p[i]**2 + p[i+1]**2 for i in (0, 2, 4)))
    speed = 1 + isqrt(max(v[i]**2 + v[i+1]**2 for i in (0, 2, 4)))
    return min(isqrt(d**3 // (12*S)), d*S // speed) // 11


def center(y, h):
    """Position polynomials and the whole-step acceleration defect."""
    n = ORDER
    kmax = n - 2
    p = [[a, b] for a, b in zip(lift(y[:2], y[2:4]),
                                lift([h*v // S for v in y[4:6]],
                                     [h*v // S for v in y[6:8]]))]
    qs, gs = [[] for _ in range(3)], [[] for _ in range(3)]
    h2 = h*h
    for k in range(kmax + 1):
        forces = []
        for i in range(3):
            x, z = p[2*i:2*i+2]
            q, g = qs[i], gs[i]
            q.append(dot(x, x, k) + dot(z, z, k))
            g.append(inverse_term(q, g, k, 3))
            forces.extend((dot(x, g, k), dot(z, g, k)))
        den = S**3 * (k+2) * (k+1)
        next4 = [h2*a // den for a in combine(forces)]
        for line, value in zip(p, lift(next4[:2], next4[2:])):
            line.append(value)

    loss = 0
    for i, (q, g) in enumerate(zip(qs, gs)):
        x, z = p[2*i:2*i+2]
        qt = tail(x, x, kmax) + tail(z, z, kmax)
        require(2*(sum(map(abs, q[1:])) + qt) <= q[0], "edge tube")
        eg = inverse_error(q, qt, g, 3)
        for coord in (x, z):
            loss = max(loss, sum(map(abs, coord))*eg + tail(coord, g, kmax))
    defect = n**3 + up(16*h2*loss, S**3)
    return p, qs, defect


def field_derivative(p, qs, h):
    """Enclose h^2 Da(P) on the variational grid U."""
    k = VAR_ORDER - 2
    edges = []
    loss = 0
    for i, q in enumerate(qs):
        x, z = p[2*i:2*i+2]
        xx, zz, xz = tail(x, x, k), tail(z, z, k), tail(x, z, k)
        g = []
        for j in range(k + 1):
            g.append(inverse_term(q, g, j, 5))
        eg = inverse_error(q, xx + zz, g, 5)
        values = [[], [], []]
        for j in range(k + 1):
            a, b = dot(x, x, j), dot(z, z, j)
            values[0].append(b - 2*a)
            values[1].append(-3*dot(x, z, j))
            values[2].append(a - 2*b)
        edge = []
        for w, wt in zip(values, (zz+2*xx, 3*xz, xx+2*zz)):
            loss = max(loss, (sum(map(abs, w)) + wt)*eg
                       + tail(w, g, k) + wt*sum(map(abs, g)))
            edge.append([h*h*dot(w, g, j)*U // S**5 for j in range(k+1)])
        edges.append(edge)
    error = 40*(k+1 + up(h*h*loss*U, S**5))
    result = []
    for j in range(k+1):
        a, b, c = [[row[j] for row in e] for e in edges]
        aa = [-8*x - 4*z for x, z in zip(a, c)]
        ab = [-4*x + 4*z for x, z in zip(b, c)]
        ba = [-3*x + 3*z for x, z in zip(a, c)]
        bb = [-9*x - 3*z for x, z in zip(b, c)]
        result.append([aa[:2]+ab[:2], aa[1:]+ab[1:],
                       ba[:2]+bb[:2], ba[1:]+bb[1:]])
    return result, error


def norm(a):
    return max(sum(map(abs, row)) for row in a)


def tangent(p, qs, h):
    """Polynomial sensitivity, physical transfer and scaled defect."""
    a, error = field_derivative(p, qs, h)
    eye = [[U*int(i == j) for j in range(8)] for i in range(8)]
    series = [eye[:4], eye[4:]]
    for k in range(VAR_ORDER-1):
        den = (k+1)*(k+2)*U
        cols = list(zip(*(row for block in series[-2::-1] for row in block)))
        block = []
        for i in range(4):
            line = [v for matrix in a[:k+1] for v in matrix[i]]
            block.append([sum(map(int.__mul__, line, col)) // den for col in cols])
        series.append(block)
    ns = [norm(block) for block in series]
    remainder = (8*VAR_ORDER**3
                 + up(error*sum(ns) + tail(list(map(norm, a)), ns, VAR_ORDER-2), U))
    transition = []
    for diff in (False, True):
        for i in range(4):
            row = []
            for j in range(8):
                v = sum((k if diff else 1)*block[i][j] for k, block in enumerate(series))
                if diff and j < 4:
                    v = v*S // h
                elif not diff and j >= 4:
                    v = v*h // S
                row.append(v)
            transition.append(row)
    return transition, remainder


def transport(matrix, radii):
    """Outward matrix transport of an axis-aligned box."""
    return [up(sum(abs(a)*r for a, r in zip(row, radii)), U) for row in matrix]


def append_block(history, matrix, error, initial):
    """Enclose the current endpoint by all available dyadic suffixes.

    At level j the ring stores the last 2^j transfers of length 2^j.
    The oldest one there is exactly adjacent to the current suffix.
    """
    size = 1
    best = None
    for ring in history:
        candidate = [a+b for a, b in zip(transport(matrix, initial), error)]
        best = candidate if best is None else list(map(min, best, candidate))
        if len(ring) < size:
            ring.append((matrix, error, initial))
            break
        left, earlier_noise, start = ring.popleft()
        ring.append((matrix, error, initial))
        if size == MAX_SUFFIX:
            break
        # Compose the earlier map first. Keep its signs. The last term
        # bounds rounding of the 8 by 8 matrix, on the saved input box.
        rounding = up(sum(start), U)
        error = [x+y+rounding for x, y in zip(error, transport(matrix, earlier_noise))]
        columns = list(zip(*left))
        matrix = [[sum(map(int.__mul__, row, col)) // U for col in columns]
                  for row in matrix]
        initial = start
        size *= 2
    require(best is not None, "empty history")
    return best


def advance(y, h, box, stack):
    """Validate one whole step and enclose its endpoint."""
    require(h > 0, "zero time increment")
    p, qs, defect = center(y, h)
    d = isqrt(min(q[0] for q in qs) // 2)
    b = 7*d // 8
    e0, e1 = max(box[:4]), up(h*max(box[4:]), S)
    radius = 2*(e0 + e1 + 1 + defect)
    require(b > 0 and 4*radius < d-b, "tube too wide")
    require(60*h*h*S <= b**3, "Lipschitz bound")
    mat, jac_error = tangent(p, qs, h)
    quadratic = up(1536*h*h*radius**2*S, b**4)
    local = 1 + defect + quadratic + up(jac_error*max(e0,e1), U)
    rounding = up(sum(box), U)
    noise = [2*local + rounding]*4 + [up(3*local*S, h)+1+rounding]*4
    newbox = append_block(stack, mat, noise, box)
    end = [sum(x) for x in p[:4]]
    end.extend(sum(j*v for j, v in enumerate(x))*S // h for x in p[:4])
    return end, newbox, b


# Interval arithmetic is used only at the checkpoints and for the tail.
# Every operation rounds the lower end down and the upper end up.
GRID = 1 << 176


def decimal_out(q, lower, places=14):
    unit = 10**places
    n = q.numerator * unit
    i = n // q.denominator if lower else up(n, q.denominator)
    a, b = divmod(abs(i), unit)
    return ("-" if i < 0 else "") + str(a) + "." + str(b).zfill(places)


class I:
    def __init__(self, lo, hi=None):
        require(isinstance(lo, (int, Q)), "exact lower endpoint")
        hi = lo if hi is None else hi
        require(isinstance(hi, (int, Q)) and lo <= hi, "ordered exact endpoints")
        self.lo = Q(lo.numerator*GRID // lo.denominator, GRID)
        self.hi = Q(up(hi.numerator*GRID, hi.denominator), GRID)

    def __repr__(self):
        return "[" + decimal_out(self.lo, True) + ", " + decimal_out(self.hi, False) + "]"

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __add__(self, other):
        y = interval(other)
        return I(self.lo+y.lo, self.hi+y.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-interval(other))

    def __rsub__(self, other):
        return interval(other) + (-self)

    def __mul__(self, other):
        y = interval(other)
        p = [a*b for a in (self.lo, self.hi) for b in (y.lo, y.hi)]
        return I(min(p), max(p))

    __rmul__ = __mul__

    def __truediv__(self, other):
        y = interval(other)
        require(y.lo > 0 or y.hi < 0, "denominator excludes zero")
        return self * I(1/y.hi, 1/y.lo)

    def __rtruediv__(self, other):
        return interval(other) / self

    def __pow__(self, k):
        require(isinstance(k, int) and k >= 0, "natural power")
        acc = I(1)
        for _ in range(k):
            acc = acc * self
        return acc

    def mag(self):
        return max(-self.lo, self.hi)

    def sqrt(self):
        require(self.lo >= 0, "nonnegative radicand")
        def root(x):
            return isqrt(x.numerator*GRID**2 // x.denominator)
        return I(Q(root(self.lo), GRID), Q(root(self.hi)+1, GRID))

    def contains(self, q):
        return self.lo <= q <= self.hi


def interval(x):
    return x if isinstance(x, I) else I(x)


def pm(bound):
    m = interval(bound).hi
    require(m >= 0, "nonnegative error")
    return I(-m, m)


def inner(p, q):
    return p[0]*q[0] + p[1]*q[1]


def rot(p):
    return (-p[1], p[0])


def length(p):
    return inner(p, p).sqrt()


def jacobi(y, box):
    u1, u2, r1, r2, du1, du2, v1, v2 = [
        I(Q(c-e, S), Q(c+e, S)) for c, e in zip(y, box)]
    r, v = (r1, r2), (v1, v2)
    R = (u1-4*r1/9, u2-4*r2/9)
    V = (du1-4*v1/9, du2-4*v2/9)
    s = length(r)
    H = inner(v, v)/2 - 9/s
    J, L = inner(rot(r), v), inner(rot(R), V)
    energy = 20*H/9 + 9*inner(V, V)/8 - 12/length((u1-r1, u2-r2)) - 15/length((u1, u2))
    require(energy.contains(Q(-769, 60)), "total energy")
    require((20*J/9+9*L/4).contains(0), "angular momentum")
    return r, v, R, V, s, H, J, L


def escape(state):
    r, v, R, V, s, H, J, L = state
    X = length(R)
    w = inner(R, V)/X
    a, c = Q(9, 8), Q(5, 8)
    D = X-c
    require(X.lo > 18 and w.lo > 2 and (w**2-24/D).lo > 4, "outgoing branch")
    dH = (27/(8*D**2)).hi
    dJ = (9*a**2/(8*D**2)).hi
    dL = Q(80, 81)*dJ
    require(H.hi+dH < -8 and J.hi+dJ < 0, "permanent binary")
    Jmax, Lmax = J.mag()+dJ, L.mag()+dL
    print("X, w, H, J, L at T", X, w, H, J, L)
    print("H, J for all t >= T", H+pm(dH), J+pm(dJ))
    print("positive lower bound on s after T", I((J.hi+dJ)**2/18))

    # Inner eccentricity vector and restriction on the radial projection.
    n = tuple(x/X for x in R)
    A = tuple(-J*y/9-x/s for y, x in zip(rot(v), r))
    dA = (a*(2*Jmax/3+Q(9, 8))/(4*D**2)).hi
    dN = (Lmax/(2*X)).hi
    A_min = length(A).lo-dA
    require(A_min > 0, "eccentricity vector nonzero")
    zmax = (a*(inner(n, A).mag()+dN*length(A).hi+dA)+Jmax/4)/A_min
    print("bound on |n dot r|", I(zmax))

    # Weighted virial identity, with b fixed at its initial value.
    require(Lmax < 4*X.lo, "decreasing weight")
    k = -2*H
    b = 45/(2*k)
    Bmax = b.hi*Jmax**2/9
    P = (s**2+b*s+b*J**2/9)*inner(r, v)
    C = a**2+b.hi*a+Bmax
    Pmax = C*Q(9, 4)
    eps = ((3*a**2+2*b*a+Bmax)*2*dH + Q(9, 2)*(2*J.mag()+dJ)*dJ
           + C*6*a**2/D**3 + (2*b*Jmax/9)*Q(9, 2)*a**2/D**3*Q(9, 4))
    delta = (eps+3*w*(P.mag()+Pmax)/X)/(3*k)
    mean = 405/(2*k**2)-3*J**2/(2*k)+pm(delta)
    print("weighted mean square binary separation", mean)

    # Quadrupole, integrated radial equation and outgoing speed.
    ref2 = inner(V, V)-24/X
    dl2 = (2*L.mag()+dL)*dL/X**2
    error = 3*a**3/D**4 + dl2
    shift = 80*(mean-3*I(0, zmax**2))/(27*X**3)+pm(error)
    speed = (ref2+shift).sqrt()
    require(shift.lo > 0, "positive speed-squared correction")
    require(speed.hi-speed.lo < Q(1, 1000000), "speed precision")
    print("two-body reference speed, shift of squared speed", ref2.sqrt(), shift)
    print("relative escape speed", speed)

    # Compare the outgoing direction with the central hyperbola.
    require(ref2.lo > 4 and Lmax**2 < 24*X.lo, "reference radial speed")
    beta = L*ref2.sqrt()/12
    E = tuple(-L*y/12-x for y, x in zip(rot(V), n))
    diff2 = dl2+160*a**2/(27*D**3)
    angle = dL/(2*X)+L.mag()*diff2/(16*X)
    direction = tuple((beta*y-x)/(1+beta**2)+pm(angle) for x, y in zip(E, rot(E)))
    print("direction and angular error bound from reference", direction, angle)
    print("limiting velocity of body 1", tuple(3*speed*x/4 for x in direction))
    print("transverse offset of R", -(L+pm(dL))/speed)

    # The limiting binary, from energy conservation and integrable torque.
    H_inf = Q(9, 20)*(Q(-769, 60)-9*speed**2/8)
    semi = -9/(2*H_inf)
    ecc = (1+2*H_inf*(J+pm(dJ))**2/81).sqrt()
    require(0 < ecc.lo and ecc.hi < 1, "elliptic limiting elements")
    print("limiting specific energy, semimajor axis, eccentricity", H_inf, semi, ecc)
    print("limiting eccentricity vector", tuple(x+pm(dA) for x in A))
    print("limiting osculating apsidal distances", semi*(1-ecc), semi*(1+ecc))


def main():
    y = [0, 4*S, -3*S, 0, 0, 0, 0, 0]
    box = [0]*8
    history = [deque() for _ in range(LEVELS)]
    t = steps = 0
    least = 10*S
    jacobi(y, box)
    for target in (16, 30, 50, 60, 66, 72, 80, 85, 90, 100):
        while t < target*S:
            h = min(step_size(y), target*S-t)
            y, box, lower = advance(y, h, box, history)
            least = min(least, lower)
            steps += 1
            t += h
        state = jacobi(y, box)
        print("t, steps, max radius below power of two",
              target, steps, max(box).bit_length()-BITS, flush=True)
    require(least > 0 and t == 100*S, "finite interval completion")
    print("common pair distance lower bound on [0,T]", I(Q(least, S)))
    escape(state)
    print(json.dumps({"interval": ["1", "1"]}))


if __name__ == "__main__":
    main()
