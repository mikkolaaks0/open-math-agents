"""Face counts for homogeneous monostable polyhedra. See README.md for proofs.

The twelve-label verification, including numerical choices, is adapted from
Gavin Lewis (MoistGavin), PR #273321, commit 830c0d1f52b862ca7a6e2f8fbe07cece83f9a9d5
in open-math-agents, under Apache-2.0. Changes here specialize arithmetic and
caches, limit decompression memory, expose checked profiles for comparison
and replace the fourteen-face check. New computations are described separately.
"""


# Adapted from Gavin Lewis (MoistGavin), PR 273321 at 830c0d1f, Apache-2.0.
# Modified for lower exclusions only, capping decompression memory.
from functools import lru_cache, cache
from math import acos, cos, isqrt
import base64, lzma
from fractions import Fraction

S = 2**24
P = 4096


@cache
def point(i):
  # Half-angle parametrization of the upper semicircle.
  a = i if i <= P else 2 * P - i
  return ((P * P - a * a) * (1 if i <= P else -1), 2 * P * a, P * P + a * a)


@cache
def cheb(k):
  # T and derivative as tuples of polynomial coefficients.
  f, g = [1], [0, 1]
  for i in range(1, k):
    f, g = (
      g,
      [-f[0]] + [2 * g[j - 1] - (f[j] if j < len(f) else 0) for j in range(1, len(g) + 1)],
    )
  return g, [j * y for j, y in enumerate(g) if j > 0]


@cache
def line(k, j):
  if k == 1:
    return (0, S)
  w = Fraction(j, 1024)
  f, g = cheb(k)
  # cos(pi/k) < w <= 1, checked using the signs of derivative polynomials.
  if not (
    2 <= k <= 10
    and w <= 1
    and all(sum(v * w**i for i, v in enumerate(cheb(h)[1])) > 0 for h in range(2, k + 1))
  ):
    raise ArithmeticError("invalid tangency")
  a = sum(v * w**i for i, v in enumerate(f))
  b = sum(v * w**i for i, v in enumerate(g))
  y = k * w ** (k - 1) / b
  x = w**k - a * y
  return int(x * S) + 2, int(y * S)


def tangent(k, f, r):
  if k == 1:
    return 0, S
  if f < -r: f = -r
  if f > r: f = r
  index = int(1024*cos(acos(f/r)/k)+0.5)
  minimum = (0,0,1,513,725,829,887,923,947,963,974)[k]
  return line(k,minimum if index < minimum else index)


def low(L, z, x):
  (a, b, c), (d, e, f) = L
  if L[0] != L[1] and z * b >= x * a and z * e <= x * d:
    return -isqrt(z * z + x * x) - 1
  first = (z * a + x * b) // c
  second = (z * d + x * e) // f
  return first if first < second else second


def high(L, z, x):
  (a,b,c),(d,e,f) = L
  if L[0] != L[1] and z*b <= x*a and z*e >= x*d:
    return isqrt(z*z+x*x)+1
  first = (-z*a-x*b)//c
  second = (-z*d-x*e)//f
  return -first if first < second else -second


class Arm:
  def __init__(self, angles, q, n, mult=1, extra=0):
    self.mult = mult
    self.extra = extra
    self.t, self.d = angles
    self.q = q
    self.n = n
    self.delta = (point(0), self.d[1])
    self.co = high(self.t, S, 0) + high(self.d, S, 0)
    self.cm = low(self.d, S, 0)
    self.dm = high(self.d, S, 0)

  @lru_cache(maxsize=130000)
  def bounds(self, z, x, y, r, full=False):
    a = low(self.q, x, y)
    b = high(self.q, x, y)
    f = max(-r, low(self.t, z, a))
    g = min(r, high(self.t, z, b))
    low1 = (z + low(self.delta, f, -isqrt(r * r - f * f) - 1)) // 2
    low2 = 0
    if f > 0:
      lo = min((c * S // u + self.cm) * ((c * z + s * a) // u) for c, s, u in self.t)
      low2 = max(0, lo // (2 * S))
    if not full:
      return low1, low2
    hi1 = (z + high(self.delta, g, isqrt(r * r - g * g) + 1) + 1) // 2

    def top(k):
      if k == 1 and g <= 0:
        return 0
      A, B = tangent(k, (f + g) // 2, r)
      # S r T_k((v.b)/r) <= A r + B (v.b).
      # AM-GM, with a freely chosen multiplier beta > 0.
      v = max(0, A * r + B * g)
      u = self.co * v // (2 * S * S) + 1
      beta = max(1, v * S // max(1, self.co))
      l = max(0, high(self.t, z * B + beta, b * B) + beta * self.dm // S + 1 + A * r)
      return min(u, l * l // (8 * beta * S) + 1)

    U = top(self.n - 1)
    V = top(self.n - 2) if self.n >= 3 else -r
    if self.mult == 0:
      W = top(self.n - 3) if self.n > 3 else -r
    elif self.mult == 1:
      W = V
    elif self.mult == 2:
      W = V
      V = U
    else:
      V = W = U
    return low1, low2, hi1, U, V, W


@cache
def free_suffix(n, z, r):
  if n < 1:
    return -r
  A, B = tangent(n + 1, z, r)
  return (A * r + B * z) // S + 1


@cache
def rays(n, tilt, d):
  # positive and negative coordinate heights h=±H.
  out = []
  for i in range(-n, n + 1):
    H = (n - abs(i)) * S
    x = S * i
    z = H - tilt * i * (S // 16)
    y = z * d // 16
    out.append((z, x, y, isqrt(x * x + y * y + z * z) + 1, H))
  return tuple(out)


@lru_cache(maxsize=60000)
def value(u, v, a, b):
  C = u * b
  D = v * a
  den = a * b
  return ((C * (C + D) + D * D) << 96) // (den * den * den)


@cache
def fan_table(n):
  # All determinants of the integer rays in one test fan.
  T = [n-abs(i-n) for i in range(2*n+1)]
  K = [i-n for i in range(len(T))]
  table = [[T[i]*K[j]-K[i]*T[j] for j in range(len(T))] for i in range(len(T))]
  return table, [u*S for u in T]

def improve(H, E, n, base, stop):
  ii = [i for i in range(2 * n + 1) if E[i] < H[i]]
  if len(ii) <= 1:
    return 0
  start = max(0, ii[0] - 1)
  end = min(2 * n, ii[-1] + 1)
  best = stop

  cross, height = fan_table(n)

  middle = (ii[0]+ii[-1])//2
  for i in (middle, *range(middle-1,ii[0]-1,-1), *range(middle+1,ii[-1]+1)):
    # Only constraints at potentially improved directions matter.
    Y = H.copy()
    for j in ii:
      if i == j:
        continue
      if j > i:
        b = (H[i] * cross[j][i+1] + H[i+1] * cross[i][j] + n - 1)//n
      else:
        b = (-H[i] * cross[j][i-1] - H[i-1] * cross[i][j] + n - 1)//n
      if b < Y[j]:
        Y[j] = E[j] if b < E[j] else b
    t = 0
    for j in range(start, end):
      if H[j] == Y[j] and H[j + 1] == Y[j + 1]:
        continue
      val = value(height[j], height[j+1], Y[j], Y[j+1]) - base[j] - 1
      if val > 0:
        t += val
        if t >= best:
          break
    if t < best:
      if t == 0:
        return 0
      best = t
  return best


@lru_cache(maxsize=8192)
def arm(t, d, q, n, m, e):
  return Arm((t, d), q, n, m, e)


@cache
def double(i):
  c, s, r = point(i)
  return c * c - s * s, 2 * c * s, r * r


DIR = [(x, y) for x in (0, 2, -2, 4, -4, 8, -8, 16, -16, 32, -32) for y in (0, -2, -6, -16, -40)]
SECT = [
  (0, 0, 0, 12),
  (1, 7, 1, 12),
  (-1, -7, 1, 12),
  (0, 0, 2, 12),
  (0, 0, 1, 12),
  (1, 4, 1, 12),
  (-1, -4, 1, 12),
  (0, 3, 0, 12),
  (0, -3, 0, 12),
  (0, 3, 1, 12),
  (0, -3, 1, 12),
  (0, 0, 3, 12),
  (1, 2, 1, 12),
  (-1, -2, 1, 12),
  (0, -1, 3, 12),
  (0, 1, 3, 12),
  (0, 0, 4, 20),
  (0, -2, 4, 20),
  (0, 2, 4, 20),
  (0, 0, 2, 20),
  (0, -2, 2, 20),
  (0, 2, 2, 20),
  (1, 9, 1, 20),
  (-1, -9, 1, 20),
]
BOX = ((0, 2 * P),) * 4 + ((0, P),)


def anglesum(a, b):
  c, s, r = point(a)
  d, t, p = point(b)
  return (c * d - s * t, s * d + c * t, r * p)


def overlap(b):
  (i, h), (j, k), (_, r), (_, s), (_, q) = b
  if r + s >= 2 * P:
    return True
  # cos(angle(b,b')) = cos(t)cos(u)−cos(2q)sin(t)sin(u)
  a1 = (point(i), point(h))
  a2 = (point(j), point(k))
  z = -low((double(q), double(q)), S, 0)
  sa = max(0, high(a2, 0, S)) if z >= 0 else low(a2, 0, S)
  y = (z * sa + S - 1) // S
  x = max(high(a1, high(a2, S, 0), y), high(a1, low(a2, S, 0), y))
  c, t, n = anglesum(r, s)
  return n * x >= S * c


class Third:
  def __init__(self, t, d, q, n, m, e):
    self.t = t
    self.radius = d
    self.q = q
    self.n = n
    self.extra = e
    self.mult = m

  @lru_cache(maxsize=80000)
  def bounds(self, z, x, y, r, full=False):
    a = low(self.q, x, y)
    b = high(self.q, x, y)
    f = max(-r, low(self.t, z, a))
    g = min(r, high(self.t, z, b))
    lo = max(0, f * self.radius[0] // S)
    if not full:
      return 0, lo

    def top(k):
      if k == 1 and g <= 0:
        return 0
      A, B = tangent(k, (f + g) // 2, r)
      return self.radius[1] * max(0, A * r + B * g) // (S * S) + 1

    U = top(self.n - 2)
    V = top(self.n - 3)
    W = top(self.n - 4) if self.n > 4 else -r
    if self.mult > 0:
      W = V
    if self.mult > 1:
      V = U
    if self.mult > 2:
      W = U
    return 0, lo, 0, U, V, W


@lru_cache(maxsize=8192)
def third(t, d, q, n, m, e):
  return Third(t, d, q, n, m, e)


def align(b):
  (i, h), (j, k), (_, r), (_, s), (_, q) = b
  a1 = (point(i), point(h))
  a2 = (point(j), point(k))
  z = -low((double(q), double(q)), S, 0)
  sa = max(0, high(a2, 0, S)) if z >= 0 else low(a2, 0, S)
  y = (z * sa + S - 1) // S
  return max(high(a1, high(a2, S, 0), y), high(a1, low(a2, S, 0), y))


def limit(b):
  (i, h), (j, k), (r, R), (s, _), _ = b
  rad2 = (high((point(j),) * 2, S, 0) + high((point(s),) * 2, S, 0) + 1) // 2
  return min(
    S * R // (2 * P),
    rad2 * align(b) // S + 1,
    free_suffix(2, high((point(i),) * 2, S, 0), S),
  )


def skip(m, b):
  n, o, p, r, e, shared = m
  if shared == 2:
    return b[1][0] + b[3][0] >= 2 * P or limit(b) < S * b[2][0] // (2 * P)
  return (
    (n == o and p == r and b[0][0] > b[1][1])
    or (shared and not overlap(b))
    or b[0][0] + b[2][0] >= 2 * P
    or b[1][0] + b[3][0] >= 2 * P
  )


def children(b, i):
  lo, hi = b[i]
  mid = (lo + hi) // 2
  if mid == lo:
    raise ValueError("empty split")
  return [b[:i] + ((x, y),) + b[i + 1 :] for x, y in ((lo, mid), (mid, hi))]


@cache
def suffix11(n, z, r):
  if n >= 0:
    return free_suffix(n, z, r)
  return max(
    0,
    free_suffix(-1 - n, z, r),
    max(z, (3 * z + 1) // 2) + 2 * (isqrt(r * r - z * z) + 1),
  )


def support11(A, B, kind, suffix=suffix11):
  for x, y in kind:
    z = -S
    x *= S // 8
    y *= S // 8
    r = isqrt(z * z + x * x + y * y) + 1
    F = A.bounds(z, x, y, r, True)
    G = B.bounds(z, -x, y, r, True)
    h = sorted(F[2:] + G[2:] + (suffix(A.extra, z, r),) * 3)[-8:]
    l = max(S, -F[2], -G[2])
    if 6 * (h[7] + h[6]) + 3 * h[5] < 5 * l:
      return True
  return False


def test11(A, B, d, n=12, tilt=0, suffix=suffix11):
  H = []
  F = []
  G = []
  prev = None
  u = 0
  p = 0
  for z, x, y, r, h in rays(n, tilt, d):
    P = A.bounds(-z, -x, -y, r, True)
    Q = B.bounds(-z, x, -y, r, True)
    L = (
      (z,)
      + A.bounds(z, x, y, r)
      + B.bounds(z, -x, y, r)
      + (-z // 3, P[0] // 3, P[1] // 3, Q[0] // 3, Q[1] // 3)
    )
    if prev:
      v = None
      front = back = 0
      for a, b in zip(prev,L):
        if a > 0 and b > 0 and (a > front or b > back):
          w = value(u,h,a,b) + 1
          if v is None or w < v:
            v, front, back = w, a, b
      if v is None:
        return False
      p += v
    prev = L
    u = h
    R = max(1, -z, P[2], P[4], Q[2], Q[4], suffix(A.extra, -z, r))
    F.append(max(R, P[3]))
    G.append(max(R, Q[3]))
    H.append(max(F[-1], G[-1]))
  _, height = fan_table(n)
  base = [value(height[i], height[i+1], H[i], H[i+1]) for i in range(2*n)]
  v = sum(base)
  if v > 8 * p:
    return True
  if v < 6 * p:
    return False
  v += improve(H,F,n,base,8*p-v+1)
  return v > 8*p or v + improve(H,G,n,base,8*p-v+1) > 8*p


DIR11 = DIR.copy()
SECT11 = SECT.copy()
SECT11.extend([(s, k * s, d, 12) for s in (-1, 1) for d in [3, 1] for k in [3, 5, 1]])
DIR11.extend([(x, y) for x in (-1, 0, 1, -2, 2, -3, 3) for y in (-1, -2, -3, -4, -5, 0) if (x, y) not in DIR11])
SECT11.extend([(s, k * s, d, 20) for s in (-1, 1) for d in [3, 1] for k in [3, 5, 2]])
SECT11.extend([(0, k, 3, 20) for k in [-1, 1]])


def check11(m, b, idx):
  m, j, first, second, e, shared = m
  t, u, r, s, q = [(point(i), point(k)) for i, k in b]
  i, k = b[-1]
  first_arm = third if shared == 2 else arm
  if shared == 2:
    r = (S * b[2][0] // (2 * P), limit(b))
  if 0 <= idx < len(DIR11):
    return support11(first_arm(t, r, q, m, first, e), arm(u, s, q, j, second, e), [DIR11[idx]])
  ref, tilt, which, n = SECT11[idx - len(DIR11)]
  d = (8 * (i + k) + P // 2) // P
  dd = [d, 0, d + d // 2, 2, d + 1][which]
  if ref:
    zero = (point(0), point(0))
    opp = (double(i), double(k))
    A = first_arm(t, r, zero if ref > 0 else opp, m, first, e)
    B = arm(u, s, opp if ref > 0 else zero, j, second, e)
  else:
    A = first_arm(t, r, q, m, first, e)
    B = arm(u, s, q, j, second, e)
  return test11(A, B, dd, n=n, tilt=tilt)


def decision(data, b, weights=(20, 20, 10, 10, 14)):
  # In regular subdivisions zero always bisects the weighted widest interval.
  return next(data) or max(range(5), key=lambda i: weights[i] * (b[i][1] - b[i][0]))


def replay11(m, data):
  def cert(b):
    if skip(m, b):
      return
    code = decision(data, b)
    if code < 5:
      for child in children(b, code):
        cert(child)
    elif not check11(m, b, code - 5):
      raise ArithmeticError("failed geometric bound")

  cert(BOX)
  if next(data, None) is not None:
    raise ArithmeticError("unused codes")


class Residual11:
  def __init__(self, n):
    self.n = n

  def bounds(self, z, x, y, r, full=False):
    if not full:
      return 0, 0
    v = free_suffix(self.n, z, r)
    return 0, 0, 0, v, v, v


def replay_single11(code, data):
  m, j, k, e, cut = code
  B = Residual11(j)

  def rec(b, low_angle):
    t = (point(b[0][0]), point(b[0][1]))
    d, D = b[2]
    if low_angle:
      l = d * S // (2 * P)
      u = min(D * S // (2 * P), free_suffix(2, high(t, S, 0), S))
      if b[0][0] > cut:
        c, s, r = point(cut)
        u = min(u, (high(t, c * S, s * S) + r - 1) // r)
      if l > u:
        return
      A = third(t, (l, u), (point(0),) * 2, m, k, e)
    else:
      if b[0][0] + d >= 2 * P:
        return
      A = arm(t, (point(d), point(D)), (point(0),) * 2, m, k, e)
    x = next(data)
    if x < 5:
      for ch in children(b, x):
        rec(ch, low_angle)
    else:
      x -= 5
      if x < len(DIR11):
        ok = support11(A, B, [DIR11[x]])
      else:
        _, tilt, _, n = SECT11[x - len(DIR11)]
        ok = test11(A, B, 0, n, tilt)
      if not ok:
        raise ArithmeticError("failed single-anchor bound")

  rec(((cut, 2 * P),) + BOX[1:], False)
  if m == 6 and cut:
    rec(BOX, True)
  if next(data, None) is not None:
    raise ArithmeticError("unused codes")


def verify11():
  if 6 * free_suffix(6, -S, S) > 3 * S:
    raise ArithmeticError("invalid axial limit")
  if free_suffix(6, -S, isqrt(2 * S * S) + 1) > S:
    raise ArithmeticError("invalid transverse limit")
  if (3 * free_suffix(6, -3 * S, 5 * S)) ** 2 > 5 * (5 * S) ** 2:
    raise ArithmeticError("invalid norm limit")
  if set(SINGLE11) != {
    (6, 3, 1, -4, 0),
    (5, 3, 3, -4, 0),
    (6, 3, 3, -4, 768),
    (8, 2, 3, 2, 2048),
  }:
    raise ArithmeticError("missing one-anchor proof")
  for m, data in SINGLE11.items():
    replay_single11(m, iter(chunks[data]))
  for m, data in DATA11.items():
    if m[4] < 0 and max(m[0], m[1], -m[4] - 1) > 6:
      raise ArithmeticError("excess depth")
    replay11(m, iter(chunks[data]))


def covered11(parent):
  for depth in range(3):
    if match11(parent, depth > 0):
      return True
    if depth == 2 or sum(1 for i in parent[1:] if i == 0) != 1:
      return False
    p = next(i for i in range(1, len(parent)) if parent[i] == 0)
    lab = [p] + [i for i in range(1, len(parent)) if i != p]
    parent = [-1] + [lab.index(parent[i]) for i in lab[1:]]
  return False


def match11(parent, reroot):
  # Input is a rooted tree with root 0, entry parent[0] unused.
  paths = []
  for i in range(len(parent)):
    path = []
    while i:
      path.append(i)
      i = parent[i]
    paths.append(tuple(reversed(path)))
  if max(map(len, paths)) <= 6:
    long = [p for p in paths if len(p) > 3]
    if long and len({p[1] for p in long}) == 1:
      if max(map(len, long)) <= 5 or sum(len(p) == 6 for p in long) <= 1:
        return True
      if len({p[2] for p in long}) == 1:
        return True

  def ok(group, depth, mult):
    return max(group) <= depth and (
      len(group) == len(set(group)) if mult == 0 else mult == 3 or group.count(depth) <= mult
    )

  for m, j, k, l, e, shared in DATA11:
    if reroot and e >= 0:
      continue
    if e < 0:
      e = -e - 1
    for a, A in enumerate(paths):
      if len(A) != (3 if shared == 2 else 2):
        continue
      for b, B in enumerate(paths):
        if a == b or len(B) != 2:
          continue
        if shared == 1 and parent[a] != parent[b]:
          continue
        if shared == 2 and parent[a] != b:
          continue
        x = []
        y = []
        outside = 0
        for i, path in enumerate(paths):
          if a in path:
            x.append(len(path))
          elif b in path:
            y.append(len(path))
          elif i not in (parent[a], parent[b]):
            outside = max(outside, len(path))
        if outside <= e and ok(x, m, k) and ok(y, j, l):
          return True
  return False


SINGLE11 = {
  (6, 3, 1, -4, 0): 0,
  (5, 3, 3, -4, 0): 1,
  (6, 3, 3, -4, 768): 2,
  (8, 2, 3, 2, 2048): 3,
}

DATA11 = {
  (6, 5, 3, 3, 2, 2): 4,
  (5, 4, 3, 3, -4, 0): 5,
  (6, 4, 0, 0, -1, 1): 6,
  (5, 5, 0, 0, -1, 1): 7,
}


@cache
def suffixX(n, z, r):
  if n >= 0:
    return free_suffix(n, z, r)
  g = isqrt(r * r - z * z) + 1
  if n == -1:
    return (max(100 * z, 127 * z) + 74 * g + 99) // 100
  if n == -2:
    return (max(100 * z, 145 * z) + 120 * g + 99) // 100
  if n == -3:
    d = max(100 * z, 127 * z) + 74 * g
    return (max(2 * d, 147 * r + d) + 199) // 200
  if n == -4:
    d = max(100 * z, 127 * z) + 109 * g
    return (max(0, 2000 * d, 127 * (1153 * r + 1000 * z + 580 * g)) + 199999) // 200000
  if n == -5:
    d = max(100 * z, 108 * z) + 76 * g
    return (max(0, 2 * d, 125 * r + d) + 199) // 200
  if n == -6:
    d = max(100 * z, 130 * z) + 83 * g
    return (max(0, 1000 * d, 65 * (1184 * r + 1000 * z + 632 * g)) + 99999) // 100000
  raise ArithmeticError("bad support")


@cache
def limit12(b, cut, k):
  i, h = b[0]
  t = (point(i), point(h))
  u = min(S * b[2][1] // (2 * P), free_suffix(k - 1, high(t, S, 0), S))
  if i > cut:
    c, s, r = point(cut)
    v = (high(t, c * S, s * S) + r - 1) // r
    if high(t, S, 0) <= low((double(cut),) * 2, S, 0):
      v = v * free_suffix(k - 2, c * S // r + 1, S) // S + 1
    u = min(u, v)
  return u


def drop12(m, b, prev, k):
  if not prev:
    return skip(m, b)
  return b[1][0] + b[3][0] >= 2 * P or limit12(b, prev, k) < S * b[2][0] // (2 * P)


def check12(m, b, idx, prev, k):
  m, j, first, second, e, shared = m
  t, u, r, s, q = [(point(i), point(l)) for i, l in b]
  i, l = b[-1]
  first_arm = third if prev else arm
  if prev:
    r = (S * b[2][0] // (2 * P), limit12(b, prev, k))
    m = m - k + 3
  if 0 <= idx < len(DIR11):
    A = first_arm(t, r, q, m, first, e)
    B = arm(u, s, q, j, second, e)
    if e == 4:
      x, y = DIR11[idx]
      x *= S // 8
      y *= S // 8
      w = isqrt(S * S + x * x + y * y) + 1
      F = A.bounds(-S, x, y, w, True)
      G = B.bounds(-S, -x, y, w, True)
      h = sorted(F[2:] + G[2:] + tuple(free_suffix(u, -S, w) for u in (2, 3, 4)))
      return 6 * (h[-1] + h[-2]) + 3 * h[-3] < 5 * max(S, -F[2], -G[2])
    return support11(A, B, [DIR11[idx]], suffix=suffixX)
  ref, tilt, which, n = SECT11[idx - len(DIR11)]
  d = (8 * (i + l) + P // 2) // P
  dd = [d, 0, d + d // 2, 2, d + 1][which]
  if ref:
    zero = (point(0), point(0))
    opp = (double(i), double(l))
    A = first_arm(t, r, zero if ref > 0 else opp, m, first, e)
    B = arm(u, s, opp if ref > 0 else zero, j, second, e)
  else:
    A = first_arm(t, r, q, m, first, e)
    B = arm(u, s, q, j, second, e)
  return test11(A, B, dd, n=n, tilt=tilt, suffix=suffixX)


def replay12(m, start, prev, k, data):
  def rec(b):
    if drop12(m, b, prev, k):
      return
    x = decision(data, b)
    if x < 5:
      for child in children(b, x):
        rec(child)
    elif not check12(m, b, x - 5, prev, k):
      raise ArithmeticError("unproved branch")

  rec(((start, 2 * P),) + BOX[1:])
  if next(data, None) is not None:
    raise ArithmeticError("unused codes")


@cache
def radius12(k, d, w, z, r):
  if k == 0:
    return free_suffix(d, z, r)
  f = min(r, high((point(0), point(w)), z, isqrt(r * r - z * z) + 1))
  if d == k:
    return max(0, f)
  return min(free_suffix(d, z, r), free_suffix(d - k, f, r))


class Gap12:
  def __init__(self, key):
    self.key = key

  def bounds(self, z, x, y, r, full=False):
    if not full:
      return 0, 0
    q = []
    for k, d, w, s in self.key:
      q.extend([radius12(k, d, w, z, r)] * s)
      if s < 3:
        q.extend([radius12(k, d - 1, w, z, r)] * (3 - s))
    return (0, 0, 0) + tuple(sorted(q, reverse=True)[:3])


def replay_gap12(spec, data):
  m, k, mult, start, end, res, extra = spec
  B = Gap12(res)

  def rec(b):
    t = tuple(point(i) for i in b[0])
    r, R = b[2]
    if k == 2:
      if b[0][0] + r >= 2 * P:
        return
      A = arm(t, (point(r), point(R)), (point(0),) * 2, m, mult, extra)
    else:
      l = S * r // (2 * P)
      u = min(S * R // (2 * P), high(t, S, 0)) if k == 1 else limit12(b, end, k)
      if u < l:
        return
      A = third(t, (l, u), (point(0),) * 2, m - k + 3, mult, extra)
    x = next(data)
    if x < 5:
      for p in children(b, x):
        rec(p)
      return
    x -= 5
    if x < len(DIR11):
      ok = support11(A, B, [DIR11[x]], suffix=suffixX)
    else:
      _, tilt, _, n = SECT11[x - len(DIR11)]
      ok = test11(A, B, 0, n, tilt, suffix=suffixX)
    if not ok:
      raise ArithmeticError("failed path test")

  rec(((start, 2 * P),) + BOX[1:])
  if next(data, None) is not None:
    raise ArithmeticError("unused codes")


def paths12(parent):
  paths = []
  for i in range(len(parent)):
    a = []
    while i:
      a.append(i)
      i = parent[i]
    paths.append(a[::-1])
  return paths


def pair12(parent, m, j, k, l, e, split=False):
  paths = paths12(parent)

  def ok(p, d, r):
    return max(p) <= d and (r == 3 or p.count(d) <= r if r else len(p) == len(set(p)))

  for a, h in enumerate(paths):
    if len(h) != 2:
      continue
    g = [p for p in paths if a in p]
    if not ok(list(map(len, g)), m, k):
      continue
    if split and len({p[2] for p in g if len(p) > 2}) != 1:
      continue
    for b, v in enumerate(paths):
      if len(v) != 2 or a == b:
        continue
      if not ok([len(p) for p in paths if b in p], j, l):
        continue
      z = [
        len(p)
        for i, p in enumerate(paths)
        if i not in (parent[a], parent[b]) and a not in p and b not in p
      ]
      if max(z) > e:
        continue
      if e == 4 and (z.count(4) > 1 or z.count(4) + z.count(3) > 2):
        continue
      return True
  return False


def unique12(d, m):
  return d.count(m) <= 1 and d.count(m - 1) <= 1


def walk12(paths):
  d = list(map(len, paths))
  for h in paths:
    if len(h) != 7:
      continue
    x, y, z = ([len(p) for p in paths if a not in p] for a in h[1:4])
    if max(z) > 5:
      continue
    if max(x) <= 3 and x.count(3) <= 1 and max(y) <= 3:
      return True
    if unique12(d, 7):
      if max(y) <= 3 and y.count(3) <= 2:
        return True
      if max(x) <= 2 and max(y) <= 4 and y.count(4) <= 2:
        return True
  return False


def branch12(paths, a):
  labels = [a] + [i for i, p in enumerate(paths) if a in p and a != i]
  return [-1] + [labels.index(paths[i][-2]) for i in labels[1:]]


def covered12(parent):
  paths = paths12(parent)
  d = list(map(len, paths))
  h = max(d)
  if h > 7:
    return False
  if pair12(parent, 4, 4, 0, 0, 4) or pair12(parent, 5, 5, 3, 3, 2):
    return True
  if pair12(parent, 6, 4, 1, 3, 2) or pair12(parent, 6, 4, 3, 3, 2, True):
    return True
  if h == 7 and walk12(paths):
    return True
  for a, r in enumerate(paths):
    if len(r) not in (1, 2):
      continue
    outside = [p for p in paths if a not in p]
    non = max(map(len, outside))
    if non > len(r):
      continue
    q = branch12(paths, a)
    if len(r) == 1:
      if non == 0:
        if pair12(q, 5, 5, 0, 0, 0) or pair12(q, 6, 4, 0, 0, 0):
          return True
      if pair12(q, 5, 4, 0, 0, 0) or pair12(q, 6, 3, 0, 0, 0):
        return True
    else:
      if any(p[0] != r[0] for p in outside if len(p) == 2):
        continue
      if h <= 6 and d.count(6) <= 2:
        return True
      if non < 2 and (pair12(q, 5, 3, 3, 3, 1) or pair12(q, 5, 4, 0, 0, 1)):
        return True
      if unique12(d, 7) and pair12(q, 5, 3, 0, 0, 1):
        return True
  return False


def facts12():
  def require(t):
    if not t:
      raise ArithmeticError("insufficient projection bound")

  def opposite(h, i, n):
    c, s, r = point(i)
    require(300 * free_suffix(h, -c * S, r * S) <= n * S * r)

  def axial(h):
    return Fraction(free_suffix(h, -S, S), S)

  def ratios(i, sec, tan):
    c, s, r = point(i)
    require(c > 0 and r * 1000 <= sec * c and s * 1000 <= tan * c)

  opposite(5, 1088, 166)
  opposite(6, 1472, 194)
  opposite(6, 1184, 185)
  opposite(4, 768, 134)
  ratios(1088, 1153, 580)
  ratios(1472, 1297, 826)
  ratios(1184, 1184, 632)
  ratios(768, 1073, 390)
  require(3 * axial(5) <= Fraction(127, 100) and 3 * axial(6) <= Fraction(145, 100))
  require(12 * axial(4) + 3 * axial(3) < 5)
  require(3 * (2 * axial(6) + 2 * axial(5) + axial(4)) <= 5 * Fraction(130, 100))
  require(3 * (2 * axial(5) + 2 * axial(4) + axial(3)) <= 5 * Fraction(108, 100))


def read12(encoded):
  return iter(chunks[encoded])


def verify12():
  facts12()
  for spec, data in GAP12.items():
    replay_gap12(spec, read12(data))
  for spec, data in PAIR12.items():
    m, start, prev = spec
    replay12(m, start, prev, 3 if prev else 2, read12(data))


GAP12 = {
  (6, 1, 3, 1088, 0, ((0, 1, 0, 3),), 0): 8,
  (7, 1, 3, 1472, 0, ((0, 1, 0, 3),), 0): 9,
  (7, 1, 0, 1184, 0, ((0, 1, 0, 3),), 0): 10,
  (6, 2, 3, 768, 0, ((0, 2, 0, 3),), 0): 11,
  (7, 2, 0, 896, 0, ((0, 2, 0, 3),), 0): 12,
  (7, 2, 3, 1088, 0, ((0, 3, 0, 1),), 0): 13,
  (7, 2, 0, 1088, 0, ((0, 3, 0, 2),), 0): 14,
  (7, 3, 0, 768, 1088, ((0, 3, 0, 2),), 0): 15,
  (7, 3, 0, 768, 896, ((2, 4, 896, 2), (0, 2, 0, 3)), 0): 16,
  (7, 3, 3, 768, 1088, ((0, 3, 0, 1), (2, 3, 1088, 3)), 0): 17,
  (7, 4, 3, 0, 768, ((0, 3, 0, 3), (2, 4, 1088, 3), (3, 5, 768, 3)), 0): 18,
  (6, 2, 0, 640, 0, ((0, 3, 0, 1),), -6): 19,
  (6, 3, 0, 0, 640, ((0, 3, 0, 1),), -6): 20,
}

PAIR12 = {
  ((4, 4, 0, 0, 4, 0), 0, 0): 21,
  ((5, 5, 3, 3, 2, 0), 0, 0): 22,
  ((6, 4, 1, 3, 2, 0), 0, 0): 23,
  ((6, 4, 3, 3, 2, 0), 768, 0): 24,
  ((6, 4, 3, 3, 2, 0), 0, 768): 25,
  ((5, 5, 0, 0, -1, 0), 0, 0): 26,
  ((6, 4, 0, 0, -2, 0), 0, 0): 27,
  ((5, 4, 0, 0, -3, 0), 0, 0): 28,
  ((5, 3, 3, 3, -4, 0), 0, 0): 29,
  ((5, 4, 0, 0, -4, 0), 0, 0): 30,
  ((5, 3, 0, 0, -5, 0), 0, 0): 31,
}


class ReducedArm:
  def __init__(self, t, d, q, m, k, e):
    self.t = t
    self.d = d
    self.q = q
    self.extra = e
    self.m = m
    self.k = k

  @lru_cache(maxsize=50000)
  def bounds(self, z, x, y, r, full=False):
    a = low(self.q, x, y)
    b = high(self.q, x, y)
    f = max(-r, low(self.t, z, a))
    g = min(r, high(self.t, z, b))
    c, s, v = point(944)
    C, D = self.d
    L = 0
    if f > 0:
      h = min((c * u + s * w) * (z * u + a * w) // (n * n) for u, w, n in self.t)
      L = max(0, h * C * (v + c) // (2 * v * v * S))
    if not full:
      return 0, L
    M = high(self.t, c * S, s * S) // v + 1

    def upper(k):
      A, B = tangent(k, (f + g) // 2, r)
      V = max(0, A * r + B * g)
      beta = max(1, V * S // max(M, 1))
      X = max(
        0,
        A * r + high(self.t, v * z * B + beta * c, v * b * B + beta * s) // v + 1,
      )
      j = min(M * V // S + 1, X * X // (4 * beta) + 1)
      return D * (v + c) * j // (2 * v * S * S) + 1

    return 0, L, 0, upper(self.m - 2), upper(self.m - 3), upper(self.m - 4)


@lru_cache(maxsize=1024)
def reduced(t, d, q, m, k, e):
  return ReducedArm(t, d, q, m, k, e)


def skip74(b, beta):
  if not beta:
    return drop12((7, 4, 0, 0, 2, 0), b, 944, 3)
  a = point(b[0][0])
  c, s, v = point(944)
  return b[1][0] + b[3][0] >= 2 * P or a[0] * c + a[1] * s <= 0


SECT74 = SECT11 + [(0, t, 0, 25) for t in range(-1, 6)]


def check74(b, idx, beta):
  t, u, r, s, q = [(point(i), point(l)) for i, l in b]
  i, l = b[-1]
  left = reduced if beta else third
  r = (S * b[2][0] // (2 * P), S * b[2][1] // (2 * P) if beta else limit12(b, 944, 3))
  if 0 <= idx < len(DIR11):
    return support11(left(t, r, q, 7, 0, 2), arm(u, s, q, 4, 0, 2), [DIR11[idx]], suffix=suffixX)
  ref, tilt, which, n = SECT74[idx - len(DIR11)]
  d = (8 * (i + l) + P // 2) // P
  dd = [d, 0, d + d // 2, 2, d + 1][which]
  zero = (point(0), point(0))
  opp = (double(i), double(l))
  A = left(t, r, q if not ref else zero if ref > 0 else opp, 7, 0, 2)
  B = arm(u, s, q if not ref else opp if ref > 0 else zero, 4, 0, 2)
  return test11(A, B, dd, n=n, tilt=tilt, suffix=suffixX)


def replay74(data):
  c, s, v = point(944)
  l, r, n = point(1664)
  if min(l, c * P - s * 944) <= 0 or l * l * v * v * (P * P + 944**2) > n * n * (c * P - s * 944) ** 2:
    raise ArithmeticError("angle threshold")

  def rec(b, beta):
    if skip74(b, beta):
      return
    x = decision(data, b, (18, 18, 30, 13, 8))
    if x < 5:
      for child in children(b, x):
        rec(child, beta)
    elif not check74(b, x - 5, beta):
      raise ArithmeticError("unproved 7+4 branch")

  rec(((0, 1664),) + BOX[1:], False)
  rec(((1664, 2 * P),) + BOX[1:], True)
  if next(data, None) is not None:
    raise ArithmeticError("unused codes")


def replay47(data):
  spec = (4, 7, 0, 0, 2, 0)

  def rec(b):
    if drop12(spec, b, 580, 3):
      return
    x = decision(data, b)
    if x < 5:
      for child in children(b, x):
        rec(child)
    elif not check12(spec, b, x - 5, 580, 3):
      raise ArithmeticError("unproved 4+7 branch")

  rec((BOX[0], (944, 2 * P)) + BOX[2:])
  if next(data, None) is not None:
    raise ArithmeticError("unused codes")


def verify_cut12():
  replay12((6, 5, 0, 0, 2, 0), 0, 672, 3, read12(LOW12[65]))
  replay12((5, 6, 0, 0, 2, 0), 0, 672, 3, read12(LOW12[56]))
  replay47(read12(LOW12[47]))
  replay74(read12(LOW12[74]))


LOW12 = {
  65: 32,
  56: 33,
  47: 34,
  74: 35,
}


class Gap8(Gap12):
  def __init__(self, res, code):
    super().__init__(res)
    self.coeff = {-7: (148, 125), -8: (160, 150)}[code]

  def bounds(self, z, x, y, r, full=False):
    if not full:
      return 0, 0
    h, k = self.coeff
    g = isqrt(r * r - z * z) + 1
    D = max(0, max(100 * z, h * z) + k * g) // 100 + 1
    q = super().bounds(z, x, y, r, True)
    return (0, 0, 0) + tuple(sorted(q[3:] + (D,) * 3, reverse=True)[:3])


def replay_gap8(spec, data):
  m, k, mult, start, end, res, extra = spec
  B = Gap8(res, extra)
  extra = 0

  def rec(b):
    t = tuple(point(i) for i in b[0])
    r, R = b[2]
    if k == 2:
      if b[0][0] + r >= 2 * P:
        return
      A = arm(t, (point(r), point(R)), (point(0),) * 2, m, mult, extra)
    else:
      l = S * r // (2 * P)
      u = min(S * R // (2 * P), high(t, S, 0)) if k == 1 else limit12(b, end, k)
      if u < l:
        return
      A = third(t, (l, u), (point(0),) * 2, m - k + 3, mult, extra)
    x = next(data)
    if x < 5:
      for p in children(b, x):
        rec(p)
      return
    x -= 5
    if x < len(DIR11):
      ok = support11(A, B, [DIR11[x]], suffix=suffixX)
    else:
      _, tilt, _, n = SECT11[x - len(DIR11)]
      ok = test11(A, B, 0, n, tilt, suffix=suffixX)
    if not ok:
      raise ArithmeticError("failed path test")

  rec(((start, 2 * P),) + BOX[1:])
  if next(data, None) is not None:
    raise ArithmeticError("unused codes")


def region8():
  return ((700, 2 * P), (1610, 2 * P)) + BOX[2:]


def zone8(b):
  a, u, d, v, q = (x[1] for x in b)
  return (
    b[1][0] >= (1740 if q > 500 else 1610)
    and q <= 864
    and max(a, u) <= 3584
    and max(d, v) <= 1408
    and a + d <= 4320
    and u + v <= (4140 if q >= 640 else 4224)
  )


# Third anchor of the long arm, after a small second angle.
def outer8(z, r):
  c, s, v = point(1610)
  return z <= 0 or z * z * v * v * (P * P + 1610**2) <= r * r * (P * c - 1610 * s) ** 2


@cache
def size8(a):
  u, w, n = a
  c, s, v = point(1610)
  if outer8(u, n):
    h = max(0, (v + c) * (c * u + s * w) * S // (2 * v * v * n))
    return h, h + 1
  j = int(S * cos(acos(u / n) / 3))
  while (4 * j * j * j - 3 * j * S * S) * n > u * S**3:
    j -= 1
  if 2 * j < S:
    raise ArithmeticError("third angle")
  return j**3 // (S * S), free_suffix(2, (u * S + n - 1) // n, S)


@lru_cache(maxsize=50000)
def cap8(t, z, b, r, L):
  c, s, v = point(1610)
  u, w, n = t
  value = r
  for f in (1, 2, 3, 5, 8, 16):
    g = f * r // 2
    Z = z + (g * u + n - 1) // n
    X2 = r * r - z * z + (g * g * w * w + 2 * g * w * b * n + n * n - 1) // (n * n)
    U = isqrt(Z * Z + X2) + 1
    if outer8(Z, U):
      h = max(0, (v + c) * (Z * c + (isqrt(U * U - Z * Z) + 1) * s) // (2 * v * v) + 1)
    else:
      h = free_suffix(2, Z, U)
    value = min(value, h - g * L // S)
  return value


class Anchor8:
  def __init__(self, t, d, q):
    self.t, self.d, self.q = t, d, q
    self.extra = 1
    u, w, n = t[0]
    c, s, v = point(1610)
    self.M = size8(t[0])[1]
    self.minrad = d[0] * size8(t[1])[0] // S
    self.L = (
      d[0] * (v + c) * (c * u + s * w) // (2 * v * v * n) if u * v < c * n and 20 * d[0] > 13 * S else 0
    )
    if outer8(u, n):
      # Numerator of the upper radial function, scaled by 2v².
      self.line = (0, (v + c) * c, (v + c) * s, 2 * v * v)
    else:
      A, B = tangent(3, high(t, S, 0), S)
      self.line = (A, B, 0, S)

  @lru_cache(maxsize=50000)
  def bounds(self, z, x, y, r, full=False):
    a = low(self.q, x, y)
    b = high(self.q, x, y)
    f = max(-r, low(self.t, z, a))
    g = min(r, high(self.t, z, b))
    C, D = self.d
    H = 0
    if f > 0:
      h = min(size8(p)[0] * ((z * p[0] + a * p[1]) // p[2]) for p in self.t)
      H = max(0, h * C // (S * S))
    d = self.minrad

    def sphere(h):
      if h * S >= d * r:
        return r
      return (h * d + isqrt((r * r - h * h) * (S * S - d * d)) + S) // S

    L = -sphere(-f)
    u, w, n = self.t[0]
    if self.L and 20 * (z * u + a * w) > r * n:
      L = max(L, -cap8(self.t[0], -z, -a, r, self.L))
    if not full:
      return L, H
    V = min(free_suffix(2, z, r), sphere(g))
    if self.L and 20 * V > r:
      # Upper horizontal component b, matching the fixed lower angle.
      V = min(V, cap8(self.t[0], z, b, r, self.L))
    M = self.M

    def upper(k):
      A, B = tangent(k, (f + g) // 2, r)
      W = max(0, A * r + B * g)
      beta = max(1, W * S // M)
      U, X, Y, T = self.line
      h = max(
        0,
        A * r + (beta * U + high(self.t, T * z * B + beta * X, T * b * B + beta * Y)) // T + 1,
      )
      j = min(M * W // S + 1, h * h // (4 * beta) + 1)
      return D * j // (S * S) + 1

    return L, H, V, upper(6), upper(5), upper(4)


@lru_cache(maxsize=1024)
def anchor8(t, d, q):
  return Anchor8(t, d, q)


def low_skip8(b):
  u, w, n = point(b[0][0])
  c, s, v = point(1610)
  return b[1][0] + b[3][0] >= 2 * P or u * c + w * s <= 0


def low_check8(b, idx):
  t, u, r, s, q = [(point(i), point(l)) for i, l in b]
  i, l = b[-1]
  r = tuple(S * h // (2 * P) for h in b[2])
  if 0 <= idx < len(DIR11):
    return support11(anchor8(t, r, q), arm(u, s, q, 3, 0, 1), [DIR11[idx]], suffix=suffixX)
  ref, tilt, which, n = SECT11[idx - len(DIR11)]
  d = (8 * (i + l) + P // 2) // P
  dd = [d, 0, d + d // 2, 2, d + 1][which]
  zero = (point(0), point(0))
  opp = (double(i), double(l))
  A = anchor8(t, r, q if not ref else zero if ref > 0 else opp)
  B = arm(u, s, q if not ref else opp if ref > 0 else zero, 3, 0, 1)
  return test11(A, B, dd, n=n, tilt=tilt, suffix=suffixX)


def paired8(parent):
  levels = list(map(len, paths12(parent)))
  return len(parent) == 12 and max(levels) == 8 and levels.count(3) == 2 and pair12(parent, 8, 3, 0, 0, 1)


def covered8(parent):
  # The paired case additionally requires the central dual verification.
  if paired8(parent):
    return True
  paths = paths12(parent)
  if max(map(len, paths)) != 8 or parent.count(0) != 1:
    return False
  q = branch12(paths, parent.index(0))
  ps = paths12(q)
  for h in ps:
    if len(h) != 7:
      continue
    other = [[len(p) for p in ps if i not in p] for i in h[1:4]]
    if all(max(b) <= k for k, b in zip((2, 3, 4), other)):
      return True
  return len(q) == 11 and q.count(0) == 2 and all(q.count(i) <= 1 for i in range(1, len(q)))


def facts8():
  c, s, v = point(1610)
  if P * c <= 1610 * s:
    raise ArithmeticError("cut angle")
  u, w, n = point(1490)
  A, B, C = [free_suffix(i, -S, S) for i in (7, 6, 5)]
  if 300 * (2 * A + 2 * B + C) > 5 * 148 * S or 148 * w > 125 * u:
    raise ArithmeticError("simple projection")
  u, w, n = point(1600)
  if 300 * A > 160 * S or 160 * w > 150 * u:
    raise ArithmeticError("shared projection")


def replay8(higher, data):
  m = (3, 8, 0, 0, 1, 0)

  def rec(b):
    if higher:
      if zone8(b) or skip(m, b):
        return
    elif low_skip8(b):
      return
    x = next(data)
    if x < 5:
      for c in children(b, x):
        rec(c)
    elif 160 <= x < 165:
      i = x - 160
      pivot = next(data) + 256 * next(data)
      l, h = b[i]
      if not l < pivot < h:
        raise ArithmeticError("empty angle split")
      rec(b[:i] + ((l, pivot),) + b[i + 1 :])
      rec(b[:i] + ((pivot, h),) + b[i + 1 :])
    else:
      ok = check11(m, b, x - 5) if higher else low_check8(b, x - 5)
      if not ok:
        raise ArithmeticError("unproved angular sector")

  rec(region8() if higher else ((1088, 2 * P), (700, 2 * P)) + BOX[2:])
  if next(data, None) is not None:
    raise ArithmeticError("unused codes")


def verify8():
  facts8()
  for spec, data in PATH8.items():
    (replay_gap8 if spec[-1] < 0 else replay_gap12)(spec, read12(data))
  for higher in (False, True):
    replay8(higher, read12(DUAL8[higher]))


PATH8 = {
  (8, 1, 0, 1490, 0, ((0, 1, 0, 3),), 0): 36,
  (8, 1, 3, 1600, 0, ((0, 1, 0, 3),), 0): 37,
  (7, 2, 0, 1110, 0, ((0, 3, 0, 1),), -7): 38,
  (7, 3, 0, 768, 1110, ((0, 3, 0, 1),), -7): 39,
  (7, 4, 0, 0, 768, ((0, 3, 0, 3),), -7): 40,
  (7, 2, 3, 1200, 0, ((0, 2, 0, 3),), -8): 41,
  (7, 3, 3, 768, 1200, ((0, 2, 0, 3), (2, 3, 1200, 3)), -8): 42,
  (7, 4, 3, 0, 768, ((0, 3, 0, 3), (3, 4, 768, 3)), -8): 43,
  (8, 2, 0, 1336, 0, ((2, 3, 700, 1), (0, 2, 0, 3)), 0): 44,
  (8, 3, 0, 1120, 1336, ((2, 3, 700, 1), (0, 2, 0, 3)), 0): 45,
  (8, 4, 0, 768, 1120, ((2, 3, 700, 1), (0, 2, 0, 3), (2, 3, 1336, 3)), 0): 46,
  (8, 5, 0, 0, 768, ((0, 3, 0, 3), (3, 4, 1120, 3)), 0): 47,
  (8, 4, 0, 768, 1088, ((0, 3, 0, 1), (2, 3, 1610, 3)), 0): 48,
}

DUAL8 = {
  False: 49,
  True: 50,
}


def zone(p, b):
  a, u, d, v, q = (x[1] for x in b)
  r = b[1][0]
  return (
    r >= ((1312 if q > 600 else 1088) if p == 4 else (888 if q > 600 else 672))
    and q <= (1088 if p == 4 else 1216)
    and a <= (3500 if p == 4 else 3584)
    and u <= 3584
    and max(d, v) <= 1408
    and a + d <= 4320
    and u + v <= 4224
  )


def region(p):
  return (((580 if p == 4 else 672), 2 * P), ((944 if p == 4 else 672), 2 * P)) + BOX[2:]


def fringe(p, obs):
  m = (p, 11 - p, 0, 0, 0, 0)

  def rec(b):
    if zone(p, b) or skip(m, b):
      return
    code = next(obs)
    if code < 5:
      for c in children(b, code):
        rec(c)
    elif 160 <= code < 165:
      i = code - 160
      pivot = next(obs) + 256 * next(obs)
      l, h = b[i]
      if not l < pivot < h:
        raise ArithmeticError("invalid boundary split")
      rec(b[:i] + ((l, pivot),) + b[i + 1 :])
      rec(b[:i] + ((pivot, h),) + b[i + 1 :])
    elif not check11(m, b, code - 5):
      raise ArithmeticError(("unproved edge", p, b))

  rec(region(p))
  if next(obs, None) is not None:
    raise ArithmeticError("unused boundary")


# Dual baseline data (free integer choices, all scales explained below).
from fractions import Fraction as Rat
from math import atan, isqrt, sin, cos

QQ = 10**7
AA = 10**8
BASIS = {
  5: (
    -463735,
    (
      (-6835264, 4967976),
      (-3696794, 6621279),
      (-646996, 6772502),
      (1998728, 5743766),
      (3892880, 3806506),
    ),
    (
      (-7007369, -4254396),
      (-4054455, -6250762),
      (-1193330, -6876025),
      (1407985, -6420324),
      (3446666, -5089478),
      (4706734, -3063272),
    ),
  ),
  4: (
    -1419814,
    (
      (-6564298, 5681005),
      (-3151960, 6870944),
      (117549, 6346334),
      (2714406, 4549141),
    ),
    (
      (-7092412, -3534134),
      (-4255421, -5817040),
      (-1533616, -6798426),
      (977775, -6785555),
      (3055719, -5924047),
      (4505296, -4387152),
      (5166406, -2298493),
    ),
  ),
}
BASIS[3] = (
  -2461104,
  ((-6128350, 6379270), (-2300603, 6840701), (1120472, 5312838)),
  (
    (-7104361, -2787143),
    (-4328413, -5344798),
    (-1704334, -6625441),
    (711372, -6966953),
    (2773324, -6489693),
    (4299917, -5328037),
    (5171734, -3628967),
    (5252001, -1487643),
  ),
)


def demand(b):
  if not b:
    raise ArithmeticError("failed dual geometry check")


def updiv(a, b):
  return -((-a) // b)


def raybox(a, b):
  return (point(a), point(b))


def baseline(p, i, W, n):
  # Return polygonal boundary of the unit sublevel, clipped to u>=0.
  _, f, g = BASIS[p]
  demand(p in (3, 4, 5) and len(f) == p and len(g) == 11 - p)
  forms = [
    (0, 70 * QQ),
    (0, -70 * QQ),
    tuple((a + b) * 100 for a, b in zip(f[-1], g[-1])),
  ]
  for j, r in enumerate((f, g)):
    w = W if i == j else 84
    demand(w >= 84)
    forms.extend(((a + c) * w, (b + d) * w) for (a, b), (c, d) in zip(r, r[1:]))
  forms = sorted(set(forms), key=lambda r: (r[1], -r[0]))
  out = []
  for a, b in forms:
    if out and out[-1][1] == b:
      continue
    while len(out) >= 2:
      l, x = out[-2]
      m, y = out[-1]
      if (l - m) * (b - y) < (m - a) * (y - x):
        break
      out.pop()
    out.append((a, b))
  K = 200 * QQ
  pt = [(Rat(0), Rat(K, out[0][1]))]
  for (a, b), (c, d) in zip(out, out[1:]):
    det = a * d - b * c
    demand(det > 0)
    pt.append((Rat((d - b) * K, det), Rat((a - c) * K, det)))
  pt.append((Rat(0), Rat(K, out[-1][1])))
  for u, x in pt:
    demand(max(a * u + b * x for a, b in forms) == K and u >= 0)
  # The common baseline already dominates the root on the negative half.
  demand(abs(BASIS[p][0]) < QQ // 4)
  return [
    (u + (v - u) * j / n, x + (y - x) * j / n) for (u, x), (v, y) in zip(pt, pt[1:]) for j in range(n)
  ] + pt[-1:]


def weights(T):
  z = []
  for (a, x), (b, y) in zip(T, T[1:]):
    D = (a * y - b * x) / 12
    d = 2 * a * b
    demand(D > 0)
    z.append((D * (3 * a * a + d + b * b), D * (a * a + d + 3 * b * b)))
  return z


def ff(x):
  return (x.numerator * AA) // x.denominator


@cache
def factors(p, i, W, n):
  V = baseline(p, i, W, n)
  coeff = weights(V)
  I = sum(a + b for a, b in coeff)
  L = [0] + [b * 4 for a, b in coeff]
  R = [a * 4 for a, b in coeff] + [0]
  rows = []
  for a, b in BASIS[p][1 + i]:
    T = [max(Rat(1), (a * u + b * x) * W / (100 * QQ)) for u, x in V]
    terms = weights([(u / t, x / t) for (u, x), t in zip(V, T)])
    U = X = C = 0
    before = []
    after = []
    for j, (u, x) in enumerate(V):
      before.append((ff(L[j] * u - U), ff(L[j] * x - X), ff(-L[j] - C) + 5))
      after.append((ff(R[j] * u + U), ff(R[j] * x + X), ff(-R[j] + C) + 5))
      if j == len(terms):
        continue
      v, y = V[j + 1]
      q, r = terms[j]
      C += sum(coeff[j]) - 5 * (q + r)
      U += 4 * (q * u / T[j] + r * v / T[j + 1])
      X += 4 * (q * x / T[j] + r * y / T[j + 1])
    rows.append((before, after))
  return ff(I), [(ff(u), ff(x)) for u, x in V], rows


def lift(u, x, t, d):
  # Common integer projection coordinates in units of AA^{-1}.
  z = -u * QQ - t * x
  return z // QQ, x, z * d // (QQ * QQ)


def active(b, q, s, t, d, V, n):
  l, h, u, v = b
  T = raybox(l, h)
  rr = high(T, S, 0) + high(raybox(u, u), S, 0)
  J = [[] for _ in range(n)]
  for j, (a, g) in enumerate(V):
    z, x, y = lift(a, g, t, d)
    R = isqrt(z * z + x * x + y * y) + 1
    f = high(T, z, high(q, x * s, y))
    if (z + R) >= 2 * (AA - 9):
      J[0].append(j)
    for k in range(1, n):
      A, B = tangent(k, f, R)
      val = max(0, A * R + B * f)
      if val * rr >= 2 * (AA - 9) * S * S:
        J[k].append(j)
  return J


@lru_cache(maxsize=1)
def projection_table(t,d,q,s):
  # Reuse the projected vectors throughout one side of one angle cell.
  return {}

def charges(p, i, b, q, d, W, n):
  t = BASIS[p][0]
  s = 1 - 2 * i
  l, h, u, v = b
  th, di = raybox(l, h), raybox(u, v)
  I, V, rows = factors(p, i, W, n)
  idx = active(b, q, s, t, d, V, len(rows))
  result = [-I] * 4

  # Scaled upper cosines for both values at each boundary
  def cs(idx):
    c, r, m = point(idx)
    return updiv(c * S, m)

  D0, D1 = cs(u), cs(v)
  c0, c1 = cs(l), cs(h)
  f0, g0, w0 = th[0]
  f1, g1, w1 = th[1]
  tc = point((l + h) // 2)
  projections = projection_table(t,d,q,s)
  if len(projections)>150000:
    projections.clear()
  T2 = (h - l) ** 2
  D2 = (v - u) ** 2
  for k, ids in enumerate(idx):
    if not ids:
      continue
    first, last = rows[k]
    a0 = a1 = a2 = a3 = 0
    for ii, ix in enumerate(ids):
      u0, x0, z0 = first[ix]
      for j in ids[ii:]:
        u1, x1, z1 = last[j]
        key = (u0+u1, x0+x1)
        entry = projections.get(key)
        if entry is None:
          z,x,y = lift(key[0],key[1],t,d)
          R = isqrt(z*z+x*x+y*y) + 1
          Y = high(q,s*x,y)
          projections[key] = z,R,Y
        else:
          z,R,Y = entry
        C = z0 + z1 + 3
        if k == 0:
          a0 = max(a0, C + (z+R+1)//2)
          continue
        f = (tc[0] * z + tc[1] * Y) // tc[2]
        A, B = tangent(k, f, R)
        VR = A * R
        # A,B and the following affine upper support values carry factor S.
        j0 = -((-f0*z-g0*Y)//w0)
        j1 = -((-f1*z-g1*Y)//w1)
        H0 = VR + B*j0
        H1 = VR + B*j1
        if H0 < 0: H0 = 0
        if H1 < 0: H1 = 0
        if th[0] != th[1] and z*g0 <= Y*f0 and z*g1 >= Y*f1:
          F = isqrt(z*z+Y*Y)+1
        else:
          F = j1 if j1 > j0 else j0
          if F < 0: F = 0
        G = high(th, Y, -z)
        if G < 0: G = 0
        H = VR + B * F
        E = H + 2 * B * (F + G)
        # 4*P*P*S = 2^50, 2*S*S = 2^49.
        C += ((E*T2 + H*D2) >> 50) + 2
        b0 = C + ((H0*(c0+D0)) >> 49)
        b1 = C + ((H0*(c0+D1)) >> 49)
        b2 = C + ((H1*(c1+D0)) >> 49)
        b3 = C + ((H1*(c1+D1)) >> 49)
        if b0 > a0: a0 = b0
        if b1 > a1: a1 = b1
        if b2 > a2: a2 = b2
        if b3 > a3: a3 = b3
    if not k:
      a1 = a2 = a3 = a0
    mult = 2 if p == 3 and i == 1 and k == 0 else 1
    result = [a + mult * b for a, b in zip(result, (a0, a1, a2, a3))]
  return result


def cap_positive(p, i, b, q, d, angles):
  t = BASIS[p][0]
  s = 1 - 2 * i
  l, h, u, v = b
  corners = [(point(a), point(c)) for a in (l, h) for c in (u, v)]
  # Consecutive rays and one fixed majorization choice per sector.
  rays = [(1, 0)] + angles + [(-s * t, QQ)]
  Y = [0] * 4
  last = None
  for j, (jz, jx) in enumerate(rays):
    z, x, y = QQ * jz, QQ * jx, d * jz
    H = z + t * s * jx
    if H < 0 or x < 0:
      return None
    R = isqrt(z * z + x * x + y * y) + 1
    A = low(q, x, y)
    demand(z * z + A * A <= R * R)
    data = []
    for (ct, st, nt), (cd, sd, nd) in corners:
      f = (z * ct + A * st) // nt
      g = (f * cd - (isqrt(max(0, R * R - f * f)) + 1) * sd) // nd if f > 0 else -R
      V = (z + g) // 2 if g >= 0 else 0
      W = (f * (ct * nd + cd * nt)) // (2 * nt * nd) if f > 0 else 0
      data.append((z, V, W))
    if last is not None:
      U, X, m = last
      D = U * x - X * H
      if D <= 0:
        return None
      idx = (
        0
        if j == 1
        else 2
        if j == len(rays) - 1 and not (p == 3 and i == 0 and len(angles) > 1 and h > 3190)
        else 1
      )
      for k in range(4):
        a, bb = m[k][idx], data[k][idx]
        if min(a, bb) <= 0:
          return None
        e, f = U * bb, H * a
        Y[k] += updiv(8 * AA * D * (e * e + e * f + f * f), 3 * (a * bb) ** 3)
    last = (H, x, data)
  return Y


def probes(p, i, b, q, d):
  # These choices affect tightness only. Signs and ordering are checked.
  l, h, u, v = b
  a = atan(l / P) + atan(h / P)
  e = atan(u / P) + atan(v / P)
  if a > e:
    a0 = (a + e) / 2
    if p == 3 and i == 0 and h > 3190:
      a = min(a, 1.30)
    yield [
      (
        round(QQ * cos(a0 + (a - a0) * j / 4)),
        round(QQ * sin(a0 + (a - a0) * j / 4)),
      )
      for j in range(5)
    ]
  sn, cs = sin(a), cos(a)
  w0 = (2 / (cs + cos(e)) - cs - d / QQ * sn * sin(q)) / (sn * cos(q))
  if w0 > 0:
    yield [(QQ, max(1, round(QQ * w0)))]


def capcost(p, i, b, c, e, w, n):
  q = raybox(c, e)
  qa = atan(c / P) + atan(e / P)
  d = round(0.65 * qa * QQ)
  demand(0 <= d <= QQ)
  marks = charges(p, i, b, q, d, w, n)
  score = None
  for angles in probes(p, i, b, qa, d):
    z = cap_positive(p, i, b, q, d, angles)
    if z:
      m = max(x + y for x, y in zip(z, marks))
      score = m if score is None else min(score, m)
  if score is None:
    raise ArithmeticError("invalid probes")
  return score


def rectcap(p, i, c, box):
  l, h, u, v = box
  if p == 3:
    l = max(l, (1610 if c < 500 else 1740) if i else 700)
    maxsum = 4320 if not i else (4224 if c < 640 else 4140)
    h = min(h, 3584, maxsum - u)
    v = min(v, 1408, maxsum - l)
    if h >= l and v >= u:
      return l, h, u, v
    return None
  threshold = (1312 if c >= 600 else 1088) if p == 4 else (888 if c >= 600 else 672)
  l = max(l, threshold if i else (580 if p == 4 else 672))
  h = min(h, (3500 if p == 4 and not i else 3584), 4320 - 96 * i - u)
  v = min(v, 1408, 4320 - 96 * i - l)
  if h >= l and v >= u:
    return l, h, u, v


def subdual(box, axis):
  a, r, b, s = box
  if axis == 0:
    t = (a + r) // 2
    demand(a < t < r)
    return ((a, t, b, s), (t, r, b, s))
  t = (b + s) // 2
  demand(b < t < s)
  return ((a, r, b, t), (a, r, t, s))


def qcuts(p):
  if p == 3:
    return [0, 64, 128, 192, 256, 320, 384, 448, 500, 568, 640, 712, 784, 864]
  return [0, 64, 128, 192, 256, 320, 384, 448, 512, 600, 680, 760, 840, 920, 1000] + (
    [1088, 1152, 1216] if p == 5 else [1044, 1088]
  )


def dualbound(p, i, c, e, tree):
  def rec(box):
    b = rectcap(p, i, c, box)
    if b is None:
      return -10000 * AA
    k = next(tree)
    if k < 2:
      return max(rec(child) for child in subdual(box, k))
    k -= 2
    w = 84 + 2 * (k % 16)
    n = 2 * (k // 16)
    demand(n > 0)
    return capcost(p, i, b, c, e, w, n)

  return rec((0, 4096, 0, 2048))


def jointcheck(p, stream, debug=False):
  markers = qcuts(p)
  if p == 3:
    demand(markers[0] == 0 and markers[-1] == 864 and 500 in markers and 640 in markers)
  else:
    demand(markers[0] == 0 and markers[-1] == (1088 if p == 4 else 1216) and 600 in markers)
  demand(2 * P == 8192 and len(BASIS[p][1]) == p and len(BASIS[p][2]) == 11 - p)
  base = factors(p, 0, 84, 1)[0] + 1
  for c, e in zip(markers, markers[1:]):
    demand(e > c)
    scores = [dualbound(p, i, c, e, stream) for i in range(2)]
    if debug:
      print("dual", p, c, base + sum(scores), flush=True)
    if base + sum(scores) >= 0:
      raise ArithmeticError(("unsupported rectangle", p, c, e, scores))
  if next(stream, None) is not None:
    raise ArithmeticError("unused dual tree")


def checkdual():
  for p in (4, 5):
    fringe(p, iter(chunks[BROAD[p]]))
  for p in (3, 4, 5):
    jointcheck(p, iter(chunks[FOCUS[p]]))


def covereddual(parent):
  # Exactly two unbranched arms at the root of the given lengths.
  if len(parent) != 12:
    return False
  paths = paths12(parent)
  branches = {a[0] for a in paths if a}
  if len(branches) != 2:
    return False
  sizes = []
  for k in branches:
    ls = [len(a) for a in paths if a and a[0] == k]
    if len(set(ls)) != len(ls):
      return False
    sizes.append(len(ls))
  return min(sizes) in (4, 5)


BROAD = {
  4: 51,
  5: 52,
}
FOCUS = {
  3: 53,
  4: 54,
  5: 55,
}


def verify_paths12(covered, debug=False):
  """Check the twelfth layer of rooted blocker trees."""
  from functools import cache
  from math import isqrt
  from fractions import Fraction
  from collections import defaultdict
  from itertools import chain

  S = 1 << 22
  P = 4096

  @cache
  def trees(n):
    out = []

    def rec(v, lo, m):
      if m == 0:
        out.append(v)
        return
      for j in range(lo, m + 1):
        for t in trees(j):
          if v and j == lo and t < v[-1]:
            continue
          rec(v + (t,), j, m - j)

    rec((), 1, n - 1)
    return tuple(sorted(out))

  def parents(T):
    p = [-1]

    def rec(t, i):
      for v in t:
        k = len(p)
        p.append(i)
        rec(v, k)

    rec(T, 0)
    return p

  def lab(p, j):
    dep = [0]
    for u in p[1:]:
      dep.append(dep[u] + 1)
    s = {0}
    while j:
      s.add(j)
      j = p[j]

    def tag(i):
      j = i
      while j not in s:
        j = p[j]
      return dep[j], dep[i] - dep[j]

    return tuple(sorted(map(tag, range(len(p)))))

  @cache
  def point(i):
    a = i if i <= P else 2 * P - i
    return ((P * P - a * a) * (1 if i <= P else -1), 2 * P * a, P * P + a * a)

  def low(L, z, x):
    (a, b, c), (d, e, f) = L
    if z * b >= x * a and z * e <= x * d:
      return -isqrt(z * z + x * x) - 1
    p = (z*a+x*b)//c
    q = (z*d+x*e)//f
    return p if p < q else q

  def high(L, z, x):
    return -low(L, -z, -x)

  def cheb(k, q):
    d = [Fraction(0), Fraction(1)]
    for j in range(1, k + 1):
      d.append(2 * q * d[-1] - d[-2])
    if not min(d[1 : k + 1]) > 0:
      raise ArithmeticError("bad angle")
    return d

  @cache
  def line(k, j):
    q = Fraction(j, 512)
    if not 0 < q <= 1:
      raise ArithmeticError("bad cosine")
    d = cheb(k, q)
    b = q ** (k - 1) / d[k]
    a = q**k - (d[k + 1] - q * d[k]) * b
    return int(a * S) + 2, int(b * S)

  @cache
  def first_q(k, m):
    # For q=j/m, use only values with a positive Chebyshev sequence up to k.
    for j in range(1, m + 1):
      a, b = 0, 1
      for _ in range(2, k + 1):
        a, b = b, 2 * j * b - m * m * a
        if b <= 0:
          break
      else:
        return j
    raise ArithmeticError("empty angle range")

  @cache
  def normal(k, s):
    # Binary search near cos(arccos(s/4096)/k). Every returned line
    # is independently validated by the strict positivity check in cheb.
    low = first_q(k, 512)
    high = 512
    while low < high:
      m = (low + high) // 2
      a, b = 1, m
      for _ in range(2, k + 1):
        a, b = b, 2 * m * b - 512**2 * a
      if 4096 * b < s * 512**k:
        low = m + 1
      else:
        high = m
    return line(k, low)

  def upper(k, t, u):
    if k == 1:
      return max(0, u)
    if t <= 0:
      return 0
    if u > t: u = t
    if u < -t: u = -t
    A, B = normal(k, ((u << 12) + (t >> 1)) // t)
    val = ((A*t+B*u) >> 22)+1
    return val if val>0 else 0

  @cache
  def green(k, j):
    q = Fraction(j, 256)
    d = cheb(k, q)

    def floor(x):
      return (x * S).__floor__()

    E = (floor(d[k - 1]), floor(2 / q**k), floor(-d[k + 1] / q ** (2 * k)))
    balls = []
    for i in range(1, k):
      balls.append(
        (
          floor(q**i * d[k - i] / d[k]),
          floor(q ** (i - k) * d[i] / d[k]),
          1 + floor(q ** (2 * i) * d[i] * d[k - i] / d[k] ** 2),
        )
      )
    return E, balls

  @cache
  def nodes(k):
    return tuple(range(first_q(k, 256) + 1, 257, 5)) + (256,)

  def upper_quad(a, b, c, l, h):
    val = max(b * l * S + c * l * l, b * h * S + c * h * h)
    if c < 0 and 2 * c * l + b * S >= 0 >= 2 * c * h + b * S:
      val = b * b * S * S // (-4 * c)
    return a + val // (S * S) + 7

  class Bounds:
    def __init__(self, k, box, level):
      l, h, r, t = box
      self.k = k
      self.box = box
      self.ang = [point(l), point(h)]
      self.valid = True
      self.memo = {}
      self.rop = {}
      self.lens = [[] for _ in range(k + 1)]
      co = high(self.ang, S, 0)
      if upper(k, S, co) < r:
        self.valid = False
        return
      self.xhi = co * (t if co >= 0 else r) // S + 1
      self.rmax = [S] * (k + 1)
      self.rmax[k] = t
      for j in nodes(k):
        (a, b, c), balls = green(k, j)
        val = upper_quad(a, b * co // S + 1, c, r, t)
        if val < 0:
          self.valid = False
          return
        for i, (A, B, C) in enumerate(balls, 1):
          R = isqrt(C * val) + 4
          M = isqrt(A * A + 2 * A * B * self.xhi // S + (B * t // S + 1) ** 2 + 2) + 1 + R
          self.rmax[i] = min(self.rmax[i], M)
          self.lens[i].append((A, B, R))
      if level < 3:
        for i in range(1, k):
          self.lens[i] = sorted(self.lens[i], key=lambda v: v[2])[:4] + self.lens[i][-1:]

    def chain(self, z, x):
      rr = isqrt((z * z + x * x) * S * S) + 1
      hi = [S * z]
      lo = [S * z]
      k = self.k
      u = high(self.ang, z * S, x * S)
      v = low(self.ang, z * S, x * S)
      r, t = self.box[-2:]
      b = u * (t if u > 0 else r) // S + 1
      a = v * (r if v > 0 else t) // S
      for j in range(1, k):
        cap = upper(j + 1, rr, z * S)
        q, h = cap, None
        for A, B, R in self.lens[j]:
          p0, p1 = A*z, R*rr
          l = p0 + ((B*a-p1) >> 22)
          v = p0 + ((B*b+p1) >> 22) + 1
          if h is None or l > h: h = l
          if v < q: q = v
        hi.append(q)
        lo.append(h)
      hi.append(b)
      lo.append(a)
      return lo, hi, rr

    def vect(self, z, x):
      if (z, x) not in self.memo:
        self.memo[z, x] = self.chain(z, x)
      return self.memo[z, x]

    def values(self, z, x, labels):
      lo, hi, rr = self.vect(z, x)
      cache = self.rop.setdefault((z, x), {})

      def bound(i, j):
        if j == 0:
          return hi[i]
        if (i, j) not in cache:
          v = upper(j + i + 1, rr, hi[0])
          if i:
            v = min(v, upper(j + 1, rr * self.rmax[i] // S + 1, hi[i]))
          cache[i, j] = v
        return cache[i, j]

      return {c: bound(*c) for c in labels}

    def lower(self, z, x):
      lo, hi, _ = self.vect(z, x)
      return lo + [-h // 3 for h in hi]

  def captest(B, groups, rays):
    labels = set(a for g in groups for a in g)
    for z, x in rays:
      m = max(B.lower(-z, -x))
      h = B.values(z, x, labels)

      def keep(g):
        a, b, c = sorted((h[i] for i in g))[-3:]
        return (a + 2 * b + 2 * c) * 3 >= 5 * m

      groups = [g for g in groups if keep(g)]
      if not groups:
        break
    return groups

  def value(u, v, a, b):
    C = u * b
    D = v * a
    return (C * C + C * D + D * D) * S**6 // ((a * b) ** 3)

  @cache
  def shorten(g):
    return tuple(
      sorted(
        a
        for a in set(g)
        if not any(b != a and b[0] <= a[0] and sum(b) >= sum(a) and b[1] > 0 for b in g)
      )
    )

  @cache
  def rays(n, tilt):
    return tuple((16 * (n - abs(i)) - tilt * i, 16 * i, 16 * (n - abs(i))) for i in range(-n, n + 1))

  def test(B, groups, n, tilt):
    C = rays(n, tilt)
    last = None
    v = 0
    p = 0
    for z, x, u in C:
      lo = B.lower(z, x)
      if last is not None:
        v = min((value(u, v, a, b) + 1 for a, b in zip(lo, last) if a > 0 and b > 0), default=None)
        if v is None:
          return groups
        p += v
      last = lo
      v = u
    gs = defaultdict(list)
    for g in groups:
      gs[shorten(g)].append(g)
    labels = set(a for g in gs for a in g)
    H = [B.values(-z, -x, labels) for z, x, _ in C]
    rem = []
    for sub, G in gs.items():
      m = [max(1, max(h[a] for a in sub)) for h in H]
      v = sum(value(r[2], s[2], a, b) for r, s, a, b in zip(C, C[1:], m, m[1:]))
      if v <= 8 * p:
        rem.extend(G)
    return rem

  # Initial centered bins
  main = [
    (-1, 0),
    (-4, -1),
    (-2, -1),
    (-1, -1),
    (-1, -2),
    (-1, -4),
    (0, -1),
    (1, -4),
    (1, -2),
    (1, -1),
    (-8, 1),
    (-4, 1),
    (-2, 1),
  ]
  more = [(-8, x) for x in range(-19, 21, 2)] + [(x, -8) for x in range(-6, 9, 2)]

  def initial(T):
    p = parents(T)
    d = [0]
    for a in p[1:]:
      d.append(d[a] + 1)
    e = sorted(upper(x + 1, S, -S) for x in d[1:])[::-1]
    return 6 * (e[0] + e[1]) + 3 * e[2] >= 5 * S

  @cache
  def gap(a, b, c, d):
    if a > d:
      a, b, c, d = c, d, a, b
    if b >= c:
      return S
    x, y, z = point(b)
    u, v, w = point(c)
    return (S * (x * u + y * v)) // (z * w) + 1

  @cache
  def reaches(r, box):
    a, b, c, d = box
    return 3 * upper(r + 1, d, d * gap(a, b, 2 * P, 2 * P) // S + 1) >= S

  start = (0, 2 * P, S // 3, S)

  def children(box):
    a, b, c, d = box
    if (b - a) * S > P * (d - c) * 3 // 2:
      m = (a + b) // 2
      return ((a, m, c, d), (m, b, c, d))
    m = (c + d) // 2
    return ((a, b, c, m), (a, b, m, d))

  class Crossing(Bounds):
    def __init__(self, k, b, cuts):
      l, h, r, t = b
      c = low((point(l), point(h)), S, 0)
      self.valid = False
      if c * (r if c > 0 else t) > cuts[k] * S:
        return
      if c > 0:
        t = min(t, cuts[k] * S // c + 1)
      t = min(t, upper(k, S, high((point(l), point(h)), S, 0)))
      if t < r:
        return
      super().__init__(k, (l, h, r, t), 1)
      if not self.valid:
        return
      self.slow = max(0, low(self.ang, 0, S))
      self.shigh = high(self.ang, 0, S)
      self.r = r
      self.I = [(i, k - i, self.rmax[i], cuts[i], isqrt(S * S - cuts[i] ** 2) + 1) for i in range(1, k)]
      for z, x in [(1, 0), (0, 1)]:
        lo, hi, _ = self.vect(z, x)
        if any(a > b for a, b in zip(lo, hi)):
          self.valid = False
          return

    def chain(self, z, x):
      lo, hi, rr = super().chain(z, x)
      g = low(self.ang, -abs(x) * S, (z if x >= 0 else -z) * S)
      for i, h, m, u, t in self.I:
        y = min(t, m) * abs(x)
        lo[i] = max(lo[i], min(z * u, z * m) - y)
        hi[i] = min(hi[i], max(z * u, z * m) + y)
        N = min(g * u, g * m) + (h * self.r - (h - 1) * m) * abs(x) * S
        if N > 0 or self.slow or (N == 0 and x == 0):
          w = N // (self.shigh if N >= 0 else self.slow)
          if x >= 0:
            lo[i] = max(lo[i], w)
          else:
            hi[i] = min(hi[i], -w)
      return lo, hi, rr

  @cache
  def arcs(i, c):
    ans = []
    for a in range(0, P, P // 80):
      b = min(P, a + P // 80)
      L = (point(a), point(b))
      z = high(L, S, 0)
      m = min(S, upper(i, S, z))
      if m * z < c * S:
        continue
      ans.append((m, L))
    return ans

  @cache
  def off(i, j, c, z, x):
    norm = isqrt((z * z + x * x) * S * S) + 1
    return max(
      (upper(j + 1, norm, high(L, z * S, abs(x) * S)) * m // S + 1 for m, L in arcs(i, c)), default=0
    )

  class Grouped(Crossing):
    def __init__(self, k, b, cut):
      self.cut = cut
      super().__init__(k, b, cut)

    def values(self, z, x, labels):
      h = super().values(z, x, labels)
      for i, j in labels:
        if 0 < i < self.k and j > 0:
          h[i, j] = min(h[i, j], off(i, j, self.cut[i], z, x))
      return h

  def tailcap(B, groups):
    k = B.k
    r, t = B.box[2:]
    c = low(B.ang, S, 0)
    L = max(S, c * S // t)
    hi = {}
    for i, j in set(chain.from_iterable(groups)):
      if i == k:
        v = upper(j + 1, S, -S)
      else:
        h = k - i
        m = B.rmax[i]
        u = (h - 1) * m - h * r if i else -c
        v = min(upper(j + 1, m, u), upper(i + j + 1, S, -c))
        v = v * S // r + 1
      hi[i, j] = v

    def keep(g):
      a, b, c = sorted(hi[p] for p in g)[-3:]
      return 3 * (a + 2 * b + 2 * c) >= 5 * L

    return [g for g in groups if keep(g)]

  # Unsigned little-endian data: witness multipliers, instruction table and stream.
  import struct

  raw = chunks[-1]
  TEMPLATES = {}
  cursor = 0
  for k in range(2, 8):
    count = raw[cursor]
    cursor += 1
    row = struct.Struct("<" + str(3 * k - 2) + "H")
    TEMPLATES[k] = list(row.iter_unpack(raw[cursor : cursor + count * row.size]))
    cursor += count * row.size
  length = raw[cursor]
  table = struct.unpack_from("<" + str(length) + "H", raw, cursor + 1)
  data = (table[i] for i in raw[cursor + 1 + length * 2 :])
  from fractions import Fraction as Fr

  def inverse(X):
    n = len(X)
    M = [list(map(Fr, row)) + [Fr(i == j) for i in range(n)] for j, row in enumerate(X)]
    for j in range(n):
      p = M[j][j]
      if p <= 0:
        raise ArithmeticError("not positive definite")
      U = [v / p for v in M[j]]
      for i in range(n):
        q = M[i][j]
        M[i] = [a - q * b for a, b in zip(M[i], U)] if i != j else U
    return [row[n:] for row in M]

  @cache
  def lengths(k, cuts):
    out = []
    g = 10**10
    for row in TEMPLATES[k]:
      a = list(map(Fr, row[:k]))
      nu = list(map(Fr, row[k : 2 * k - 1]))
      t = row[2 * k - 1 :]
      l = [Fr(v, sum(t)) for v in t]
      if min(a + nu + l) < 0:
        raise ArithmeticError("negative multiplier")
      U = inverse(
        [
          [a[i] if i == j else -a[max(i, j)] / 2 if abs(i - j) == 1 else 0 for j in range(k - 1)]
          for i in range(k - 1)
        ]
      )
      A = nu.copy()
      A[0] += a[0]
      B = [Fr(0)] * (k - 1)
      B[-1] = a[-1]

      def dot(x, y):
        return sum(u * v * U[i][j] for i, u in enumerate(x) for j, v in enumerate(y))

      V = dot(l, l)
      α = dot(A, l) / 2
      β = dot(B, l) / 2
      C = V * (dot(A, A) / 4 - sum(v * p for v, p in zip(nu, cuts[1:k])) / S)
      D = V * dot(A, B) / 2
      E = V * (dot(B, B) / 4 - a[-1])
      out.append(tuple(v * g // 1 for v in (α, β, C, D, E)))
    return tuple(out)

  class Extended(Grouped):
    def __init__(self, k, b, cuts):
      super().__init__(k, b, cuts)
      if not self.valid:
        return
      self.ext = []
      self.extension_cache = {}
      if not selected or k not in TEMPLATES:
        return
      r, t = self.box[2:]
      cen = (r + t) // 2
      a, c, f = point((self.box[0] + self.box[1]) // 2)
      x = cen * a // f
      g = 10**10
      for index, (A, B, C, D, E) in enumerate(lengths(k, tuple(cuts))):
        N = C + (D * x) // S + E * cen * cen // S**2
        rho = isqrt(max(g * g // 1000000, N * g))
        # Affine upper bound on the radius by AM-GM.
        d = D * g // (2 * rho)
        e = E * g // (2 * rho)
        h = ((C + 4) * g + rho * rho) // (2 * rho) + 8
        self.ext.append((A, B, d, e, h))

    def extra(self, z, x):
      if (z,x) in self.extension_cache:
        return self.extension_cache[z,x]
      norm = isqrt((z * z + x * x) * S * S) + 1
      g = 10**10
      r, t = self.box[2:]
      lo = []
      for A, B, d, e, h in self.ext:
        w = low(self.ang, (B * z) * S - d * norm, B * x * S)
        u = e * norm
        p = w << 22
        v, vt = (p-u*r)*r, (p-u*t)*t
        if vt < v: v = vt
        if u < 0 and 2*u*t <= p <= 2*u*r:
          v = p*p//(4*u)
        lo.append(((A*z << 22) + (v >> 44) - h*norm)//g)
      self.extension_cache[z,x] = lo
      return lo

    def lower(self, z, x):
      h = super().lower(z, x)
      if self.ext:
        h.extend(self.extra(z, x))
        h.extend(v // 3 for v in self.extra(-z, -x))
      return h

  def apex(u, v, a, b, d):
    A = u * b
    B = v * a
    return (A * A + A * B + B * B) * S**6 * d // ((a * b) ** 3) + 1

  def above(H, G, u, v):
    # Upper convex envelope of linear endpoint lower bounds.
    a = max(H)
    d = max(G)
    if a <= 0 or d <= 0:
      return None
    i = H.index(a)
    j = G.index(d)
    if G[i] == d:
      return value(u, v, a, d) + 1
    g = G[i]
    h = H[j]
    hull = []
    for p, q in sorted(((l, r) for l, r in zip(H, G) if l >= h and r >= g), reverse=True):
      if hull and q <= hull[-1][1]:
        continue
      while len(hull) >= 2:
        (x, y), (z, t) = hull[-2:]
        if (x - z) * (q - t) < (z - p) * (t - y):
          break
        hull.pop()
      hull.append((p, q))
    l, r = 1, 0
    u0 = u
    z0 = a
    s = 0
    for (a, b), (c, e) in zip(hull, hull[1:]):
      L = e - b
      R = a - c
      z = a * e - b * c
      U = u * L + v * R
      if z <= 0:
        return None
      s += apex(u0, U, z0, z, l * R - r * L)
      l, r, u0, z0 = L, R, U, z
    return s + apex(u0, v, z0, d, l)

  def pair(n, H, E, P, C, target):
    L = len(H)
    ds = [0] * L
    v = 0
    for j in range(L - 1):
      a = H[j]
      b = H[j + 1]
      A = C[j][2] * b
      B = C[j + 1][2] * a
      den = (a * b) ** 3
      v += (A * A + A * B + B * B) * S**6 // den
      ds[j] += (3 * A * A + 2 * A * B + B * B) * S**7 // (a * den)
      ds[j + 1] += (A * A + 2 * A * B + 3 * B * B) * S**7 // (b * den)
    if v > target:
      return v, v
    t = [n - abs(j - n) for j in range(L)]
    X, Y = P
    U = [0]
    V = [0]
    best = 0
    # Trim ends with no possible gain over the baseline.
    candidates = []
    x = y = T = 0
    for j in range(L):
      du, dv = U[-1], V[-1]
      useX = X[j] > E[j] and ds[j] > 0
      useY = Y[j] > E[j] and ds[j] > 0
      if useX or useY:
        candidates.append((j, x, y, T, useX, useY))
      x += ds[j] * t[j]
      y += ds[j] * (j - n)
      T += ds[j] * E[j]
      if useX or useY:
        i = max(0, j - 1)
        for l, x0, y0, T0, firstX, firstY in reversed(candidates):
          if not (useX and firstX or useY and firstY):
            continue
          f = x - x0
          g = y - y0
          while i > 0 and t[i] * g < (i - n) * f:
            i -= 1
          a = f * (i + 1 - n) - t[i + 1] * g
          b = t[i] * g - (i - n) * f
          if a < 0 or b < 0:
            raise ArithmeticError("ray ordering")
          if useX and firstX:
            gx = (a * X[i] + b * X[i + 1] + n - 1) // n - (T - T0)
            du = max(du, gx)
            best = max(best, gx + V[l])
          if useY and firstY:
            gy = (a * Y[i] + b * Y[i + 1] + n - 1) // n - (T - T0)
            dv = max(dv, gy)
            best = max(best, gy + U[l])
      U.append(du)
      V.append(dv)
    return v, v + max(0, sum(s * (h - e) for s, h, e in zip(ds, H, E)) - best) // S

  class Sharp(Extended):
    def __init__(self, k, b, cuts, I=None, angles=None):
      super().__init__(k, b, cuts)
      if not self.valid:
        return
      self.extraoff = {}
      self.prefix = {}
      for i in range(1, k) if I is None else I:
        bins = []
        h = k - i
        rr = self.r
        lo, hi, _ = self.vect(1, 0)
        xl, xu, _ = self.vect(0, 1)
        c = high(self.ang, S, 0)
        step = S // (128 if k == 5 and angles is not None and angles[2] == S * 50 // 100 else 32)
        for t in range(S, max(0, rr - step), -step):
          v = t - step
          if v > self.rmax[i] or t < rr:
            continue
          t = min(t, self.rmax[i])
          z = max(lo[i], v * (i * v - (i - 1) * S) // S)
          if angles is not None and i >= 2:
            z = max(z, v * angles[i] // S)
          Z = min(hi[i], t)
          if z > Z:
            continue
          X = max(xl[i], -isqrt(t * t - z * z) - 1)
          # lower cos from tangent family
          u = h * rr - (h - 1) * t
          if h > 2:
            for s in (-3800, -2180, -440, 950, 2450):
              A, D = normal(h, s)
              u = max(u, (rr * S - A * t) // D)
          Y = u * S - max(z * c, Z * c)
          if self.slow or Y > 0:
            X = max(X, Y // (self.shigh if Y >= 0 else self.slow))
          H = min(xu[i], isqrt(t * t - z * z) + 1)
          if X <= H:
            bins.append((t, z, Z, X, H))
        if not bins:
          self.valid = False
          return
        self.prefix[i] = bins

    def values(self, z, x, labels):
      raw = super().values(z, x, labels)
      for i, j in labels:
        if j > 0 and i in self.prefix:
          key = (z, x, i, j)
          if key not in self.extraoff:
            rr = self.vect(z, x)[-1]
            self.extraoff[key] = max(
              upper(j + 1, R * rr // S + 1, z * (Z if z >= 0 else l) + x * (H if x >= 0 else L))
              for R, l, Z, L, H in self.prefix[i]
            )
          raw[i, j] = min(self.extraoff[key], raw[i, j])
      return raw

  def set_angles(cuts, b, k):
    c = low((point(b[0]), point(b[1])), S, 0)
    if c > cuts[k]:
      return None
    return cuts[:2] + tuple(v * (8 * b[2] // S) // 8 for v in cuts[2:k]) + (S,)

  def set_B(k, b, cuts, cls, groups):
    slices = set_angles(cuts, b, k)
    if slices is None:
      return None
    if cls == 1:
      return Grouped(k, b, slices)
    J = set(i for g in groups for i, j in g if 0 < i < k and j > 0)
    return Sharp(k, b, slices, J, cuts)

  @cache
  def choices(g):
    k = max(i for i, j in g)
    Q = max(g, key=lambda v: (sum(v), v[1]))
    R = max((v for v in g if v[0] < k and v[1] > 0 and v != Q), key=lambda v: (v[1], sum(v)), default=None)
    if R is None:
      return keys(g)
    L = list(g)
    L.remove(Q)
    L.remove(R)
    return (Q, R), shorten(tuple(L))

  @cache
  def keys(g):
    a = list(g)
    Q = []
    for j in range(2):
      h = max(a, key=lambda v: (sum(v), v[1]))
      Q.append(h)
      a.remove(h)
    return tuple(Q), shorten(tuple(a))

  def plus(B, n, t):
    C = rays(n, t)
    last = None
    v = 0
    p = 0
    for z, x, u in C:
      lo = B.lower(z, x)
      if last is not None:
        best = above(last, lo, v, u)
        if best is None:
          return 0
        p += best
      last = lo
      v = u
    return p

  def pair_bound(B, g, n, t, p, select):
    C = rays(n, t)
    H = []
    X = []
    Y = []
    E = []
    (q, r), bg = select(g)
    for z, x, u in C:
      h = B.values(-z, -x, bg + (q, r))
      e = max(1, max(h[a] for a in bg))
      E.append(e)
      X.append(h[q])
      Y.append(h[r])
      H.append(max(e, h[q], h[r]))
    V, U = pair(n, H, E, (X, Y), C, 8 * p)
    if V <= 0:
      return False
    W = min(U - V, V * 3 // 5)
    val = V * (4 * V) ** 4 // (4 * V - W) ** 4
    return val > 8 * p

  def grouped(B, gs, n, t, select=keys):
    p = plus(B, n, t)
    if p <= 0:
      return gs
    out = []
    tested = {}
    for g in gs:
      q = select(g)
      if q not in tested:
        tested[q] = pair_bound(B, g, n, t, p, select)
      if not tested[q]:
        out.append(g)
    return out

  def stage_tests(m, k, d):
    t = {11: {2: 6, 3: 8, 4: 11, 5: 12, 6: 9, 7: 7}, 10: {2: 6, 3: 7, 4: 7, 5: 5, 6: 4}}.get(m, {}).get(
      k, 5 if k == 2 else 6
    )
    n = (
      12
      if d <= 12
      else 15
      if d <= 14
      else 20
      if d <= 15
      else 23
      if d <= 16
      else 26
      if d <= 17
      else 34
      if d <= 19
      else 42
    )
    return [(n, t), (n, t + 1 if d >= 18 else t - 2), (n, t + 2), (n, t + 4), (n, t - 4)]

  def check_code(B, groups, m, k, d, j):
    if j == 0:
      return captest(B, groups, main)
    if j == 1:
      return captest(B, groups, more)
    if j <= 7:
      n, t = [(8, 7), (10, 3), (10, 11), (14, 5), (14, 9), (14, 15)][j - 2]
      return test(B, groups, n, t)
    n, t = stage_tests(m, k, d)[j - 8]
    return grouped(B, groups, n, t)

  def make_B(k, b, cuts, cls, groups):
    if cls == 1:
      return Grouped(k, b, cuts)
    if cls == 2:
      return Extended(k, b, cuts)
    J = set(i for g in groups for i, j in g if 0 < i < k and j > 0)
    return Sharp(k, b, cuts, J)

  @cache
  def earlier(cuts, d, k):
    for i in range(2, k):
      success = False
      for c in range(cuts[i], S, S // 128):
        v = upper(i, S, min(c + S // 128, S))
        if 3 * upper(d - i + 1, v, -c * v // S + 1) >= S:
          success = True
          break
      if not success:
        return False
    return True

  def addon(B, groups, m, k, d, j):
    if j < 8:
      return check_code(B, groups, m, k, d, j)
    n = 12 if d <= 11 else 15 if d <= 13 else 18 if d <= 14 else 22 if d <= 16 else 26
    t = [3, 5, 2, 4, 7][j - 8]
    return grouped(B, groups, n, t, choices)

  def collect12():
    groups = defaultdict(dict)
    if len(trees(12)) != 4766:
      raise ArithmeticError("twelfth tree count")
    initial_count = arm_count = deep_count = 0
    for idx, t in enumerate(trees(12)):
      p = parents(t)
      paths = [[]]
      for j, u in enumerate(p[1:], 1):
        paths.append(paths[u] + [j])
      h = list(map(len, paths))
      m = max(h)
      if idx in (4309, 4601):
        mode = 2
      elif idx in (1677, 3151, 1782, 3253):
        mode = 1
      elif m >= 9 or idx in (
        285,
        508,
        630,
        685,
        706,
        713,
        716,
        717,
        889,
        1097,
        1216,
        1268,
        1289,
        1296,
        1299,
        1300,
        1529,
        1576,
        1596,
        1603,
        1606,
        1607,
        1721,
        1740,
        1747,
        1750,
        1751,
        1797,
        1803,
        1806,
        1807,
        1818,
        1824,
        1827,
        1828,
        1832,
        1834,
        1835,
        1837,
        1838,
        2064,
        2186,
        2241,
        2262,
        2269,
        2272,
        2273,
        2417,
        3289,
        4705,
      ):
        mode = 0
      else:
        if not initial(t):
          initial_count += 1
        elif covered(p):
          arm_count += 1
        else:
          raise ArithmeticError(("uncovered short tree", idx, p))
        continue
      deep_count += 1
      trunk = max(paths, key=len)
      for path in paths:
        d = len(path)
        if 3 * upper(d + 1, S, -S) < S:
          continue
        if d < 4:
          raise ArithmeticError("short mark")
        if mode == 2:
          nums = (50, 62, 74, 87, 98, 100) if path[-1] in trunk else (59, 70, 100)
        elif mode == 1:
          nums = (57, 67, 79, 90, 100)
        elif m == 11:
          nums = (13, 4, 6, 10, 14, 15, 15, 15, 15, 15)
        elif m == 10 and h.count(m) > 1:
          nums = (18, 9, 21, 38, 55, 70, 85, 100)
        elif m == 10:
          nums = (20, 20, 34, 52, 68, 83, 100)
        elif m == 9:
          nums = (29, 40, 65, 79, 100)
        else:
          nums = (36, 55, 75, 100)
        cuts = tuple(S * u // 100 for u in (100, 10) + nums)
        if len(cuts) <= d and cuts[-1] < S:
          raise ArithmeticError("insufficient thresholds")
        for k, v in enumerate(path, 1):
          if 2 <= k < len(cuts) and (mode != 2 or earlier(cuts, d, k)):
            g = lab(p, v)
            row = groups[mode, m, k, cuts]
            row[g] = max(d, row.get(g, 0))
    print("Twelve labels, initial, arms and path checks", initial_count, arm_count, deep_count)
    print("Twelve labels, profiles and groups", sum(map(len, groups.values())), len(groups))
    return groups

  selected = 0

  def check_row(mode, m, k, cuts, row):
    make = set_B if mode else make_B
    apply = addon if mode == 2 else check_code

    def rec(box, d, gs):
      nonlocal selected
      gs = [g for g in gs if reaches(row[g] - k, box)]
      if not gs:
        return
      token = next(data)
      cls = token & 3
      selected = bool(token & 32768)
      if cls:
        B = make(k, box, cuts, cls, gs)
        if B is None or not B.valid:
          return
        gs = tailcap(B, gs)
        if not gs:
          return
        for j in range(13):
          if (token >> (j + 2)) & 1:
            gs = apply(B, gs, m, k, d, j)
            if not gs:
              return
      if d >= 23:
        raise ArithmeticError(("unresolved path", mode, m, k, box))
      for child in children(box):
        rec(child, d + 1, gs)

    rec(start, 0, list(row))

  checked_groups = collect12()
  for (mode, m, k, cuts), row in sorted(checked_groups.items()):
    if debug:
      import time

      start_time = time.process_time()
    check_row(mode, m, k, cuts, row)
    if debug:
      print("path12", mode, m, k, len(row), round(time.process_time() - start_time, 2), flush=True)
  if next(data, None) is not None:
    raise ArithmeticError("unused path instructions")
  if len(trees(13)) != 12486:
    raise ArithmeticError("tree enumeration")
  return extend_profiles(trees, parents, lab, checked_groups, covered13, S)


def short12(parent):
  return covered12(parent) or covered11(parent) or covered8(parent) or covereddual(parent)


def certificates():
  # Numeric choices only. Each record begins with its two-byte length.
  raw = lzma.decompress(base64.b85decode(b"".join(ARCHIVE.split())), memlimit=64*1024**2)
  pos = 0
  while pos < len(raw):
    size = int.from_bytes(raw[pos : pos + 2], "big")
    pos += 2
    yield raw[pos : pos + size]
    pos += size
  if pos != len(raw):
    raise ArithmeticError("incomplete certificate")


ARCHIVE = b"""{Wp48S^xk9=GL@E0stWa761SMbT8$j<jUvo{r~^~CWb~ekZ)OOlhm9fbQvz9m=uSo(6mtp33_4pv%o0wr9Cco+;d~P-uV&^2eB?08n3bo_+bPPHWdAc&7R~P
kg2D6&1&Bn#NUKdN1m8NyL39Zo|z!Ca0p&OJXg<_EIND9ImJq4ZP(vInf}}<HxT8X%4ct_MU3J(=Ykp+ztv)8pd_p1Q{+<FA5cQKbPnU;phe`BJJkDB@jidl
@;o1;_yp}tV<<DExDJXQ#8!}$%gDxv#QFJDJ@csE7{%jTZJBJ(7$@PV2)QK<2!q}!o4}nJ5p4QezpG17R->=+E2t#RA%JO0jGSmeSdU3$m=>t)5?DfzVGCCH
4*y%2CkJXcMfKw2QD_H$pSNgtn7MV}gN8F}2DOGqmuSWi(&-6=u{B-0O9rlHRVz`08NepV2RkbikN962Ab6*rTHXp(&m@^~a|3aGRJzjE?ia5w8tE^Zk0;&5
x&Ny)<@8mV3JX0+fd%x8yHJg-4KC+)u`4Q+)8p0W1mcViS4x;Oau$X6V|dhUAUkmMQ%Ht_>r8u$A`F41;Epfcb6@?NtP(i0poqNzM^){dgOvCqDV01HJ@maW
CfkFE>p3;Q!G;croT?~zn&LBwV2ca3>oJzZu$3@}#ya<NVdx|h0yMqxa{jqi0W5Jm6@nyuJRho29y0hm;g7tNxx+1i0^R@4*OfZzg2hHCsyV3x#32=Co=E7%
VAdSL>qz{JQsxJX#L;QflUKK;RUL!ju9N&de*TV*aEcKV3d3)p6z<@FP3gmCJp%Vgucd7W@b7~>W2S6JO}^o=Q&O_dUQyZhMw5<!*zxul(SRqvlqnn}qHm==
MBn9fu2?+=R$pKUO7eNqxxCk}o)H_#a`ZjM4(BY!01kkeIk<MZqpv7V=V8o#()Jq8F8CZ-C*VPFg3JHPmn^AoQHL|LPN86%twW_vV{Pn>t>XcKtsVZN@zOyS
T;p9n=iQ{t>5z=gm3w;dG!<SYhH?b_1MT%o4dG>mmgEw6nVo(d5jU>TWq;l03C{&WYP#Z({*n1%$RGa`z6u?(T@bXx!-u)rc?ABlH8z=73{NC`|7@*haiFgj
uKl8UK`If_?6Pk*CgcN>v?UE3n4{~)!QzVR>Zd^X7J=-GV}4ft@KHGyCpM`GN2(JXBuc#yJ6tSveMvG!EL(dPYI$}nwjT%ihwDWa$2YMI)HnVcK(*8utzNU<
m9Mx^pY%%JdNfjNMFv=0@*twoVR}n^e@YCzj8qP5`*Y|*7*@CrDWQs~C78)1S*iAn17I~zhJr*9f2N4Jq=%HTKHF@&=&$5xw&tvuQ*ou)So56Y$eUJb7fM6n
IRw$$r%?s=2C}_;Q^p88lcD-h=8Pn;!coYzrClNWF2~)afkO4}dIMIZ++OT7M4YTk#@}E|>O3%_wxS;|g!LlZk6q_38;X_QG21QkM8k?91)0vz>;U9vZ5kYi
R*}uJRpX<8XEM@{`R46XlC0rv<rKA{zRvu$#G-=ncSX6itHn}%<5(L44_NDytcC!D1Tn)jJ|2Mh;ER2Y4;*rezTZ?n#(?bSi0n#WD0s1D4)1|0Q!@N-<;O^=
HEcD)NWtXch-`Q6Lih4-ESWY0np}K#>Zy9o>V#-99gxE>@4N;dIsE)!Jw=KP$|riFDn<ZdgGR3Bx1^+N<>1mvUR<4*0@LN^oh3xyo}Txg&ZEbqs1AgO#se3F
%6(-Z64C1#U>2Oc-(a}gclA1%iIS?!(SZh%@@<LAFlCn9%Y(xsv3cbI*{=Bk1}xe+tob1oykH%%ZKoHfspzt+FSv38rTkX@3pKDNc%{`0u;T<DwV>S)1nvb_
f!p5f1ZYyO_~u^`NuwU9)O9ZQi=~a8Ay-yG`AIV$ggf1{5eW`QvisrPm?Fef#R;C>Mf}Wwz~cC><msvyUNI6*@<S!6b+z)-*FILtu)%h&)MtYlGHmu4MhCen
-@phlB+4^Be|Z&U)3*z{+jyGh0;pRi_vYP5J}u}wOV7DU?)-tx*$1l)EN*gLK!PIAE&XK^ROE`J&+a6*RM5f-AHjSV*cZ=wTzmE{5kg<B;?^W;!AFXgQfOdQ
8l{cnSEP`VC3hA$GtB!hMq_e0<|EEMduR}@x<^SqDiD{K_21;|zvj>Zv9M^~bX^)CYu81-%E)Cr-nw(|P-t2KQM_o5#6Jb7h_7-6^8LGso99wQe?H$0sDo@O
!m1<g6Q~MSbvJsM?A{hmr{tY(fqfs2g_r02!+*hq3*IL1lV}9OrmW*mKoN%iUblNc+c*HG#kAwBwE-<P4ei05x%yRBi5cn6x*;k47!{V}o9hyNv77qIm}!DF
_)X>Iq;gK@&q_)Uf657@>S@X*Zku|qBD`?g(6SU++!kZ|v6!XfP8KhQq`Th7*z{JOkq`sPb5sn2Zh9g+c}<dk_|qV_zwIr@5`iy*{>}#Tc;!V7h83b_<BPfy
pajSuJ$VpI!;I+PGoV;PQUuwJ7n3TF_pNW>H+v5swic7NCsw2!p0_a?$1GctHzp~~mk6Xt(i#1GuU-6c%2EHr9+KSeTpw%4C1Ph<nE{8-Uh(@OdbxmlT;ki$
Lr9oLO+(<N*r)^ZNo$Hg^e<cvDpU#x9Q^8GJ8+8vmhD)Z@;vgpS9ipAW#zHG>^9ZRi-Qzxo27+r^6{)MhH^PD{X@4Zfyg2EReq|liX*teC}MjiQ5K;ODIk$f
fX)`1qx}V;RXn4juer;dtMqr6?mpuIZEqt{?oh>+%>b)$+HuZSMS>Pw-wM=WLnNfammlnPoeq=LI=UUm%h{SVst*EK6qUEMmF%}KBivo=!=yqwZFCKJz;_Sy
_4WLp7g??ekCZl(7CIQgQbGtNm6|<hb?9fIn?cZ&y%A#iTOjm|de;$>9-BCSmP_sjV2;Qu1);NApI!x;e!uRi*MhyMk%q#Q#vK$BXLUdq%QDhVkQqj$)|_CY
3Uya4MkDy{7c4>QoBuxHi(MB;>=~HOQdM{{O%`E5(&WA_PuG21dVA@hqHpjml4HTC&4-$&-A!0eMJD)mq8=peEZjXV;@&K%1OdQ+^A^r{T6P5|?9aMd<t7v=
1jLfYpVO}pjhB(OUh@p!#`2lYn|GLcTe@NOKc!3M(4EayO>NNwCn04bpM~HugGa>*V>VHXQS1xWg?FdO@U{B6xw@)aInRc{1pl}TY%HB5(*7QSV+)fam){39
^2^^ee9E)#p(r(re&Y0LESUvM*sqy0yg*y?hAzUR#bO`u+peX94_Rm?djHnyI^t9i=4SC~;=5SUM=u}ga)^RzHg+-P=t653DUKr$;4xdS!YBXC3c{1D5WlDy
;5?WF4Mw@<J0IvY9aGf#m1-qj6f9($E%%K*L27JjM6;DOVJD%&rY@>jl>_8=@cP$Ql|4zA)Xow6gX-vmYY7nL9EVWcwA+Z1JM3usv5thcD7rhSq3IATrhgRL
o1GN2x0i*u_UfvF`zyl~H;krd{eWiDCL+pY2exu=q8Ez)2z-piYI(b$QX7iU7V$(Md@98Py(U(3p~c;b$<?Z3frnTTo2SPKHkREd36?r8^v}xnvEy`3?fQUa
+4$)3sceGs8RWSMR^#l*Pj&Ls<WeOSF%f^tZ>Aj=@Y>ez;Np%DadSq*X>d?<k=t$pC{+ts#tj0nl#r*Pbc%GoUVP-nblQN_I8+qhVdeun)hD2{I{A>Tyq}#x
I#6gVJEp+oTSuiXaL-XJ1mCGyEue5OOn?ZaX7@b~93EWe*JfKl)a0a2waKgWP__5m4B1#5>`0>~xv@3C84;#Ed9HriD`Wn;Xf;Mb#pe#mURS9Fukw5w1k*M@
lU=OQj%H}%mAh{i3O`0)tF&)gGNBIlf&tBI@U8jq!Pd-N1ViCHdA3hZI}pWX7iHRwE>`{H$gr(^CAHUB_$l59kUYj2_~;A;uE)a=F2QTe-bz78+t)f0G0qiH
8f!>cwVKM|cZD@&9+K}cAH0Svdh?FLX6?)O_E(5yhirp#We|37ds)3E!6O)gFRjUlq|woKK{v%T_T--V;s3jAki@~u@x)WoV3apZ*3mFOdFaF-4lzOW{2BcK
DFSwQrAQ2^arkO_xn|+rnl_6J#_PKI#jYu*&)Wj_fvN4Y-Hz6aje?7a+9^hZCunUq)0+p}hY=2Kq<R=AU7K7uL*3Yd19zdGf%f1J#>9!t2P@t|_&ob#y1$>>
`J)2NU#Eh(fh?}WpC*szs=CCIFmK!DjN-A%&%%QOt+#Da)KUbvXX~)L13fWHg13B}-LJ8RAkvN8oRW9ja)R#q%t}$20PT3RM*5-eD;SgVmhK8l<GY`cF4qY4
zA5-0Z79Zpih5f#_BljXE4ao*=5^*oiTq^Iob7yUm9AUW0+sZG!DUIIy3m)cd5AZH>;_k`_+ly?G}(j(H=31`Cyi^@Phujoc!>JbTtXMlFIQ$y!8#1*o#`>@
E!48QxK2pM7Ar?}8TAH+cdAL`Wai~8mdxz8T&r<UPg#=Vn)GsdxZ7{n>`|2Z(PVAeZCNxYFcHtJgMV1fizH&3!_LoOqyAth2EV@$*YR}onT_CNkUjKiD0(7X
mZ1f<+Br=ua7<#1>ER_8p@Y#zeAmaR_y8>{1+yE$(+$a!3dH*nLS?07`TWMqGAH2@J}}eJn&*=fhm9@n$^W*saLf?|(F@ooC`{u4pqHLhz}(1(^fVdG+)hwP
l-!mZa^2=uwZ^o**gzv1#!|g!P)xp5T=Z^H5a~9c$`G~r`gg5|^p_J<>BZiCW(c{LOzqYD$uefvr6){*Y-=(n5JcX%VWeL$7t~OkMU!vy9#pML@-x1+T(0R(
p)2!|OSU6ii3ab!ch!mso0&G62L@|}U1jTek2BL*q^iV5gY9nQOxJStLTl)U|4Sj8CXM&70!DMvvIl$=y@?B~>MFuy8E%eY4vDQTf2Fi8vfPH>ms2h*!1${(
vvvDhLZ0`ID9TE1=AW;E^23Ml?v3N;XGsQ2fxXgqfzNoLaRE}v6i9Ik{KW*I*YC|i$iwYSXRzZ9VfVRXE{*#ED+!?%Upv8<F~>6#c|zJ5H?w?e3yX>75u$GZ
W`xcE-OiF!@D`6PT6NVi|Au$-SCT`qPdRgpW-8W&`4jf>T4Plvk@IjDK;hs0?)ES&3#`7s7}jzhQYi>r>r+Ea*fz}y&Cr^-)cfpIFm^98+zQdW;AF%x=i-U-
R!xf(v~G*0SA$Z0%zBNKlQwQpLqBKhw<Wa(ULo0~zadGp07dq4xHirE<CA;sTioxpvT27!4_un8ojbJZKN(SPE8FVxeej(4k0CK^zldsJom8)~p-Cj|tv`*c
VLzyJ7TaV0orn+Y%Dw_=Sm#J&X>Xyn+1sjl=^VJGF5*0>AKuEx#4vPPYa!xPIWES@oGos~QF9^vLgqpy!2iYzWs-vX${c;zedP6Ocr(aJfc)1%n?8=+b%|u4
ZO@hH^?4SfI@HU?;;+$5lc(9YhF-z%_I?%97khB}_XNd)>HrR<gC)6>n)i7Vv!Dj~0_XyQN`pk+6%!Vn>K^C+$4qwy|4AOvIs>PzA*Dy_raudTX|3VQPj<}6
B>CL$wSr%g{#}3nzrCGLJ>6wer`^eYBN#E_pGdV>Bi!lr!auC)$;H6{rhD3?A%pz>H(m+rY1&)#@s9Y+2kr>sPXf`Hl>zejH5)+W_^Na0y9bdVV}4>JNnb{S
L|JMAsP;d5R&I~R-tT(RMR3AtHmCYR;IG*DDd1rx$BJ-Cc?t2e)!%xmEXNihT$Y#Wp!<#XYZ^S@iMiseb6NqjxMCoE;M}rKap|J7g=ytZ3r8$nKtTD<%K^}>
{v}d{Jo1_?xjjhE7TcvQ!lv`}A2bBjyHcXUDOnz$2S#R{In#;fnE}{P+uo{}6%2|*#-zlT0F(Tp70D#qxpJo~Kh^GJfHU|;aniu%N<YYZ`ehPNjImq-dWWZ&
7&uX+Y9MT2lF15){5bC^k|=%u;OLWZ^}X}Y|4SD8l$aVwuNw|VPmkWs`2Bz_ejIj6o~9Ra$Dhop>67lR0kFG)@M<F7FrY_w(6cDKL)LLzd<M9OjP>1eqkEmB
|J&#T`^;o_%sf+ANn@dKLjRBck|1J{(0(WW^}Gx^M)>9eWja}T*s=rI2wmpKrUj_*9pMtPpoxg?0A~#)`N&J}(<jV~Hwo)S!mcIF-=LO$G}FP&dqahTz&tl=
^i3#j$KZZ0N)r1BB6#*PS|yFFmm%d8Ne-j4UfK5vy;T}xu><)3nVA)~pZ)LJ4Rik!z`V;(ed2p$3Sd~k3D`9NR=+EBNq)CiLHR4ADQMyvuB7qzoKy20UQsb)
|C*k@jH2YgekG9RP`TDCgrKha(Dg3HAiYo4rWA2hmurQ%GZk~p+P&ZCz50pT4Z<E2=QFVOLw{-nFXH(ub<)GUWOV;%g_X;WcLOIqrewf_0XhTa|8%B~zYh4?
MZD9S5R>g`M`WSD1363Yx-(G6Wkss{%73v?%zyMWQcP~~B<C^t{Se{*yPOfk{hFMi3T7utdn}aGK9~wPy)1I~pJ#8MDrITc8_SX~N7?FRU_(DBWM5ATYU>W}
cI;wkMDlplxKB!G71l8P=l;MV-g<3g<efDfKF%S#HoQ@EXjY;D1h(Ha;F~w@hE^@DxN*a68u{?19M%hMYv<ANJUSl#2Ki+=WI@=V>4M94Sqs&~e$p;0M3TUd
Z(_@?#b?7#Ae#31u$t5-R+<HtRv(=63GZXqs6r@L(O5n0Qc$mbU-|(KV+&?PR<T*16f26=-~zb|S8(ggKwdw_`av`$9L`8J!d<y*EY&uN#x754ia7CI=Do|V
)CGuVu#?egK(%$P4s+Y_?+WQ#fqqvP(=x0?rp=>Z+j{Psp_n4L)F5@t2Js(zt0v`Z_w$*!nQf0T!=oY?M;b!-Tx!O=xWOxh7nAHEkjv8}jMTJ-KfnW1X3m~S
?;YN>LUHkP0kt5=m%=qfi}y4r`DsgM2EZDR<MftypFHgG_9XI`y;~A<aQeoOL&x>H;~ukxzXu+>Qlsdvig+j_b<AoO#kI9IBd@|{DKP_^r1ml@%##bSg8&w{
4;CNNUX=kWYgcLD9=WZQEpJ%!N6I@f$oSmIX*^#6_IbfMulL#}z?{=<>S>3)P*Qi?|JWK-`p}!diLyMMbE_m=tqdjxeP5zL;BpgwL?jl+x+o9bfx98M>tCDJ
4i4Bnbzea)^ZS^Z5nci|&JQ<Yyi1z4eB_7(K1+68e8zdM^$QuM)t?fQ-V?Jl<_d3vhEAQs=9&0y9ydjUCMC8k{|^dY+a_w}57O>i>cxMjSEeL=@SSH+$W-Oh
`Kl1Fmh_x)66bH$RVuK{yhyOrIKem~V5_-Q3$_x-&!|*&Gjpx6M%}z&Xskh(ib%jXnL?-}1+-*D;4$v!xWKTelfS^3WCzAoHl{KxnSA<F2u0Vs1j2z|f7$@*
HUCEQx?^Ny7o-k0K#Fsf1I~QN5f)Mi4KZGIH*Sz2%W^BvykXv%0dFc#j3?T)aJPlx-vVR(SNl6!NJ~>wzH^Qwt!8Ndl_OBvSMV`O!2!31&F}p8m$ZE(%a6;>
Tk$5P88H>FTx!5TDPU;w13aGFvbtm`{9BDQ8yCv>Zsq~nTbZt*LnU1q=nmwFc;9AE3g?7YmmfVW?LRHxF9f>IjLt-)^vKZ>`3HVr4P=_}h9Lkip__M4KnJ+h
mQI>=>vQjAW0~UJu^4!2<lN>cy3!md=Fz#=Zm^*K5%rNE!RURWn>zs_9MeFSWUIft(d7fPJ0%>%om3YOiIH2|sf}OloVP5Lg{#YxS~!%kfC}2!mOm^0dpQjZ
A&)#7A4X=Eq=`k7zkRC7Ct160tS_Vh=$2xX@H=;p{<YrQpxv>pRHzy}$T<<4dJ<x$vYX%=4C2#JIuc3Zyn#{37U)3n%$XK8fnG+ek7NxX-N^oM;Ls70CJ&Hv
dw=udQ|UM;kdWb9P`kf1XxJHPVMh1r-r~F!9|JaMKoH-P;jH%YrQ$3X(CZbeO*uJN*55ne7kZps@OZKJe)*#(VIO~gU3_0mCQqx10mF-o;BPVS!fniZSF`1;
O}&snUB9y^==|bH*q6G%-MeXJ&%cFr+s~BKCYpZ1OfC2%0djpX>Wtu|zBO!oACuq0sa@tJ>ns6al$3fX?T)=b8F%z$*ooFuE|X*MD1lsrORBtF{j5wVTxGO+
!H*cJ5g<cPkOf(#c3ynQTQ~y5@qXrJs}lE}fw-YL>StZ@lNnLqPHOa77gm#>dXPc=8dnEm0EWc{CoX=4W^j}xpHwGjLz)@E`WC4oQ?vZDcL)4#rLlDt7+K9X
OVUK9pO~gQ&Qr@D%tfUzIC)p}3R-k7&ILT?%|BQe;K#8gBaoO4`~5-B3SYv4Bn9`-NNZZdc8c7F7Wi>%!LY9N{$5u`Uk^O}=I(CDbaZ?xOTyUuRbH8N^~DLs
hzG-1DD_A}SX_eOBo?78<vuYKn==q)YDa<#@IlW;y31@EosG9%GKQPmgtv}O7gl#iCC68x`e67E_WU7A(#1WK#(OAhwFHH9SZ8ZwP7v|6X?mIium)z{YUnuE
@x|IA>h#^Qh&OQ<5xy_bZaZJlpeHY>X(VMP6EGe)iw(3wJ55G3vfYg#_Ndsr1VTv@4tE`E1X>-x@ZeqXkYU{@+SE3XtO*8eC+fk`4w?FL7E**yDUD6s>FtW>
0fH->;kg2F_jT6DI}5pTJoYW+;?R7VBMSO6bU4Nahb2;JGMyXAU3Fl}7~Xc!U9TJhSK$q$w#0pvrzybF4(7$voFC82dOl$6Ph7*sMabl1)%<OAZuFT<&%j2{
2aZ6582lGGz~^it$b1BQd(%6c8N3@Z?(!5<aP?QN1pq;NrKm7!EZOLUpQy8OQqefO?utla6snY0fo*@9|72>avJEls7TUsTD^0eBn7$#y7@!+7bE^IHCNh5Y
ej*bV^1S~LY)z?8_f~HXPPv>wf1jxk;t3cbelNc(4m7t9A<e91GxXhIl115v+z+GVu3q4ld_F}7Kv}(ty2yr{GHLLK*)fLUut4f|2!pR^M|1u?8=JZCq9Kc}
AomKiS2QF%nrU+WvCTy#*(Or^GfG92gkU5OU}Z?1r2Q66$co6DK5_d)>Oo^v7pw^OSd3DnM>nd6Ibad^5MoaFN^F7yMivuu%nh=mz2AoO%25Nc3hR15isq{o
`-;!w9!j|h>&Y+nA{auU;Hpm@J8i_cd=b|;7Y&%1vBv5;F6<yY?KXv}%mvCvB$5r4iHZ4&6R;LvWY%;Fr9!eW3bHss-I56g4`o_5?%RxV;sC{W6S|SdFX&2+
T_V(J2vc?En4j8*=t2DwkY+nNKQ-Xf@V@8bmFF2e5At8Caxa9p7P}%2Vus|d83I09xRCr&lQ$wYTg=$dsI-yq?*XS1LcfEKJ4*1XkOSV9(aELkkxz%;mFwhz
%u&w&RL}EaQm4HX<%ONm4^Dk{{19zPU7M<LLoe>U*r$46zKkZ>Gva#p&oFoZq44)d;v6teyvF->q7ztwUu;M0gh7{S<H1-o9zuey9&8B&2aB5I>K>;hmXPV>
3xAL)ij6B#>29fIl@X30m5@+lO^Pq5&NQHB2%<XqVZP?Dg3I6Kt4xm#L<kjKP)L%V7^H&2mW&PUy2f8zrmmYa5a))VF)ozo0@myiWO6aX`Cw19sn^dhdC9TW
7C^ss_CZJGt18>XeTEvPvKOGY+}1`mw}TQSqd*|X8?Jxz9K{%b0DS}+M|^>>7&=YRp#dI_Rak<EYF88jXXS8<Zvo}wQ(l>)wu0SFrGy*gWIPpquh<q6H=cIQ
S)F}>c*!11)pbeMd76cXhFd2bz_P4uvEI&y!4yO7x5qdR4W<^Eoqmrmk!m{NgyZEQUxyl31LH*5Nq?(Q<@WGol1H>w>w^Tm<=T?%o`8UA_l$jZRVs*Uduq|G
*tUqW1J^(uJH<H=`(x^}cE~t)L~fbREUL2w+!E}=pHu`qBCc}(NJbKY;tF$&IBd@PJVz043<J_x0qAtE|AKyGC5)}1&Ucx@{*JG%gp6rnK+rtQ-sl{{d@hyo
z&tpNfj;tXjUSuvKXu3o`7A?<$L7_sIt@3lYQ>j2+?@Iv1_I2#coj_<sk4&E{IAufSLK4#@ZopN#!38rxH?{WQ<~^)6|uAph!QyP{to(3i$A7M-Z+vtq~6;7
TJa_{GwY$CD-%9^SFfc9J*f^zdQY?NM*%w5{#e8fcr$GW%RVSSA2D?qhW~P;)a2OZ;QX>!KPB{2ZJ&}5eXG6WDcR*Bc|TE994GFa-eVRbAGKSZ&lPLNRkN4x
X!|{AS?Re=I2w$j@1i0e$yJo!a|2`+`K<(k0QBP)V)+*MWzl|i$SrC}#H^sEdl2#a&m7@Qm;6NQv&k}ZwO7msj9x{zma)S<Oaq=5!-!xaBKPfL*l{X{*A6a`
tzCVrOwRL~XirB$|DSkZ;|$mg>^Pc|9e&c!X&<UgSSm=yCfon=9AZbD<m!FT9(lB0uuoV3XjY4}!)M5tL<HR5R&(mroins<yq<SWw_BV7A<0_ZU$Y@L`uI;K
O@5aec2Z9|mOQ?p$mU=4ow4(>Jz@3W;P>(j1}~lcRa0j$da~#!PR>Q;``tX8L1#l?=Mq(TYpokZzom)U|B@J<Z$Q+C+}PLaZRh)HGa-ZbymMW6v3c|#4gdtn
84p(^OW&T<Xja{V2vC}fYN)6IqY^P-&Go5No@qV{I`jd%QRiqYJg<o1u^?qu)3}B!n9~W6a|}AiEt&rU#&Y#jP|x)7-XxuDlrtz@6k(_Zh`!4PEIv!+l52k<
@W@&!_bKfM0!<x&4{8=0T5*0Z@6QPk($wguQGEEehfS!V$|0q01YX{ojrpLQlxa(MKV=lt>(5QLj30@1`M^}wJ6=r}v@(?rOn+>L_Po(4v%ekC4IOmoM%**h
DFaQnVjuO}dFHa`)9HD%9C-sVcuiv~=gO8VbM-4ZiRrI*AnXmFj0G&tkzJ|ruc9ZXZ>#COw(SnnLRO}FodJ=Z24tt}Cj>-Co|hmZDo&#9^q|P^M@2p{M`kDL
>iB5<F!EcYijYu{gxYz7?6g<#p4YDKg|&%yUAN$NJ0I6$FL&B7i`NhHJib}kPd^WGdA7gN|7GHePd)BGo?;B~0<!Wrf33s|z1cK0Ec={TxrMIJM$0kNTQ)@(
;pLdJKwao8kK14qAIfJO@)?jF&<0T$2sF;URu37hfqr_9>d9=!nG%RgW82S!A1TZM!es{sk-kduxQwb_Yn#lg=*#_``>d&9ObMDS{<?CZ&ZiKnEGS5#y;P+`
-4f*IlG6qCe4Is|o;>-=R|+!Rw$TGm`Xc(&amafF-uKs=Gkk{x(55)L=Q!vA-!WSj+#TfGu*1UFkNYrSs3qEG3{%$=$ykZTheB^io=vY0k$IkAj*EK2R)cne
JPREkA%q#6Bxf154`~D=_xWV!5e5fl?{&I3k<2As(;TwIDGCGejUB-cUNpSC+=68EmX^<Q_(%f!y=vJh<8K~PS^8-y5J37o!z?cpA#O4ZLri?9^Ghcy+~xG;
Bla^zUWsKn%yB))J4O2uF<m=EBa!Kx<K+ZHX6Cg!S>>N30g)O#eQMY2#?9%(1BN&uR|Rq-OqusAj0}U!pL|d6jL-1Ws)k%-m1DDr=ySJ(1#+cFnaTBo(-?PK
?p>Jv$l_LDKh$S&NoKy6QKSdR5YIElMh|so>;tVt(n(|mm^o9l$Jm&ouV$^~S+ma3O<N4+>_q#_Mm<rV|CjNP>P!4uWqCwkRq7Tcu_C>YBLx{J>KMz&-@pJ*
SyO1xT+Bhgr~VE<sF@(hC85)^3F*-qRSY9noU*HyY@y-5qV;xEdE`JbUtCM+)gI{pj9yv@{Nw)!ec|aLTVt#XsW93|{D{_wXqJP(cRv_R&ec8|wm=qxHQc0c
=UxHPE{Ol*b;ki54f?x!5{=2im}V2yeJ+-avbiyTr#5HnVb;kPs_J>fj7R8)|Aw3UCR;MBtPs~ds+3O3OP?g`46)rLv~6{k`dp5Aa~!k&Uc@MhXTSy8RXM78
)+BRAbMk<xn5cSva_bJr$}y5NaqYvw(Uk!Ugl9&e@IK&eWC7zV%BvFrK|gE^L;qDvZV`T&!T((#T60_CxeP-5m^b)!$<Bs@^ByXHanU3pm3=8aYGV_Jrq4uG
ex&LNQdi3Wb09c(!^-#y)k(cYR}D^Z2Us&^XHFAlt*-7<=h6!-U7tmvbBtPBA@aGM!B`p!-^0^(?eAIe&X7MG?XBiJT7ORq3=>ApYJf>kU1#MRR<>DZd?=8d
D2~8uR9u!49Q&oJHuA=CA?;2&latz}*oT|L`<<M%kUskICwWNW%cUGAH2Z|FvdGm-(56Sz5u+XmLH#_Z&X)tobP3bqU1KiuW3q&4ty!Vk6rxUDTs^Gkc|iXr
tt~y(cq^JNvtBh%-P}F4Ecn3Te|}>qJZ8I{JT06AJ~$vW#i8L{jZ=q;c%<=7_$hRZ5e-w!oPUb`xpUP0VFrkEfxAWMzm)-vp2cPegw3sz;L<dE^;bscQ-y!v
M_nWqf^R1|i`x$5)<@|}D?XKGPh`Yy3>x}<L|5*Z5D%a#=}S#}KQVH`g(7k&s@)<FIF@O>Iomt#C6qsbnHCMfieO>LIg=WgQHAxMZatmz-9px>a<_rggwv6z
QRTHL8ERt_P{G*guY-vEHJP(_{_|ix#pg9o3<}{slHh(l6og+xJ*8TfUl#sK&=*5_-Oh1Sfm2P@92|5#*t9GA9!)^OFp&9lEXECo-UK{OBnt0c7lO9h^Y?+r
x%$Jvb~Us_+sntRS@;$PDWkqF>6kL$t{OzG-5iHb2x-T7q6K&+Ulp)glv+dmp6?ChlMpy|GGpQz=clW(fFIcV@;L@<QA&|eo(#zVVVr-wLC7E#sN2!P$Oi<L
w%2r#VczCQQ0EUzlozj+;Ms^*z6K6-QbD$8M#y7wtZLmC4FIvf{Tf{R)%{=*+Tuz`GX??gS`(hIy$k!M-MdE@reFo1dc~fl#lS)-5rQ(q>bH=_b}pfl`2-a}
G9n<Wa+FVJhfY4&VD5t&ALN!H*Na+j?6gFVdufC@znIjIIj82p1rFMUkN?6<K$Zkvg>i2jeuP>=QLL${Z^r>i<(a+X*<xh70mpqdQCF(-O4Zd#y2v!;&{M3?
y-Pc~f8s<44oT4VUy{(^cM$M(C}13t2ML_hd0ZAYNM3|lSyDU)-a;{?22Dae*_y2=Qf0C5lv+~O{0HRN!<JFs#p_oN<>)hhi7EBs9wjHzZl|4N!+zKv7vyz2
kn-Z+um$hY*Z%AN(1aL-eG8cP`sbAOsn9IU(Je%IhV0#CC?gMJHku2`U9Hupo`1n^&no)+^Nv_B&Q|n@v3d0r7t9pa-W0ACJU;XGemO2vC3+uzP_1h;skec(
vumci?0=9T^#|lPh0F~4r41*r8_))sX#Os`;EH*keX0orI0(kTm1Ctk$*1#+>W@QnQdr;H8vT-PV&Cav3pgIC$q=cQvVRFPxLWL)H6Tj_%A_{ltv%FZw#z<*
`D_*9{{8=F!K6)5@dU3|EvFrOqfz_pu_*wFTmKHW^GZei5#DS7QP2PcJIw4&s2Y7+KFU>(FmLU>9sD4Eh?b>&g<4oi-&#Yik!5I@dfb5STZ%s30t7>kN~#2w
0bmeYjKR_URenZEI*-)9Eezx#vQQw43c-ZT0o1(dqKR*Cd^cG<6*k5B=fMyG^5@Bf#p*a&-5!{vVS0vW$}qy7TK_C@T2mXaLGn_I_+N1{x%LwC6nSZ82FL{q
^_gw41@o>mMed^TlxBkbds9CmC9i`t<=#z;QO=EJwqG`&5}r&4VRPh#+>dYVvjjj3{p5pad$LYJt_h8ZDe%vHZKUZv07^YEI=2ua*&K1wHug?J?+}`rud^bK
R-M{C5P^tdZ1mP?Oy_At5*^w@HYZ7VW_gjuB_D)DW6=is2R;t?teh0}9PQ@a6!3qUR=AF%n}ID_sSR0!_C9wV(ZC-}_cm`wt3KY$$Wx+nz!-Lh3yAt-Kco#H
Pk9#9qJk>sK|RIWk#IY$O7Zs23SVkrm%mTqRmM2aCtlZ^O(g&{M_nK*DSgqU2s&u5t}es_@xiifo${%6I~Pffd$U?FXd|9lY!hp8XY-+S2ut7^2b>q1XVECb
=R(tgW69Xs(?zRS9n2kK$(EfhiJ5Wh1ey6tq#h*G>*PCRi!zG|7;0kadgrFUO29$uX$zgpM(Dm{Dr{SJk$w?au#+~T_7SV4J9{K%qNC^hmb>T<u6L%x>?c%b
+;vTRcnoCJ>-Qe6PxSr-pWu+LQkLo@(o~-ea-lEn9mH#W-Ux))KDC`<(ND(Y=DtJYI$OM9{Fj^U!)?DbRmw3zqtUAcWPn+bA+=-5;Us>^ugG`I4TpH1{{icy
$$GLJTo}2aTG8qgfbD9?4*b|a6qYE;+y&HI+j*{{9;)MZvg0_T0ehu+@_nTn`#^buB8?xHn??CU+81EAN~j5L%uPFK>^)98AxIoV=x65jt3&f#OY_xKVNfSv
5Sh<hjR1_i2-`CWgRr{I66EKt>^AkL-am+^l@(59IXrX7X!Q)fp|$WEAKrlKln8e!dZp(=?F0T#FG<YETFQlIfd%13PP_T6#putjK*59r-4fCBFA)Pt+rvP-
Ywx5D#I`}TBeK=L-#yF=zxc=10U1ArHxyvC#ZV%%^crvm0OQ%1M~sH^N)t~#G%JdpkB~*J5V;mBhVI>sndG3fG8NHz$MHaIa+CJefNJxvty>!;HNTc&YYBTE
eVpG}(#z0H3Qw`U-i$q8<gWD5j28N4J+PT_SGCvxOzYE}rn*~|xNLhz+NiuEn%WsXgfg!cQgOILUJd3qHEI86ttEHqV<Uws;P>^8Lc&tP`tjn^(o^Ew2C+T6
M^Cxf^hqda^M3o!ce7#-G&S<6%>5&S;gBtw_fY70#jB@1+%+CFvqsss-#1Ec6c^c`4Ec0?dBRlSZnon3E;Oh$>3I)o%A53#<G*T9L1+bM5^5ztAjZ}Vanu5g
uq|7fz!k+yl*WPI7jWxZO-4PA?9MX}e2nP3!OEx6E^o=&TRx7pKV5GOAh2jrWM3|<?@<UE=g%~X8ksW0b39P6KOf@FY~X;ozwtvYN(e6F-&iK7(jcx8Rm(ol
@{*J_vc(nsLO#`RtdN|cvf?_=*>8-uWpFN0P+NGdVZN?)RJoQK*NGeW)xI{e7Xq73W^`EIp^SZ2U$W<jp={o*=&$c^(dZr>CE#?81LZ((?~_9}H{&U{_o1Ah
PzkoF2co+S_3b|nxqrQF@?+lKJkx7992!B+s;DoU!$%?u@{OdRq}~ZhPOyx+n#{d6f#=a!KV<*e0EYjpje?3xQLaOT1j^7seAnDW&l^@YBZZVH5NwI29-wB)
Ox!|5f8rv%NvNB{+J+v+%JQ?;i{!C&EE5WtTB0Rx|DYhuj(7&(1v*H<dn=gws_Fba5U`shW!{$?hWYHI7NG<u7DQQ2<s7&!bK%|g4!5+DOWEWQ7!aLf>;*v7
u!pe;!3>qz#34P_>TjoUH6qc1C*cWtLv?FfHdPj-jC{+$8)9^u+SI~uMobf!)Ln+hg#K7|!u&juCKM$<<A0|?mu3<HIjXu9r!pX|ijU5P`Lw%RRs|qD=$d~F
vXwxT`LO-KT1|cdk-ouaMfeaEnjIth0*yquMc^cM)Q-#OYkH}tvnWDwrFhqh^3!MlCBlzBG5RSOdS~XoJ`dHAekf(%PL<Z44Ui&7n5QbG70h)|dz1t{114tr
bs^?))Cx`YGQE$YK_5&t%Y7OmOzT3ygsUI69G=U!uLFwTw0o8mD$ha*a+vd@Qo#h-gA1d_Re}=M%>+q74B$49DJ8s6>7rlVT{ncoI|zAOltFiYMmbftk(IX6
>MWw%xJwku@LR*0x#Ph?9Nbeg)l!;Ho(gD--^Qax3GX^~@dv^gKh!TKzymWzM&m2AV_`6Nrs<y{JP6J4sLbGsZj-{d<_#~@?6QZ=0!Oa22x1awCAXG7w<&-_
j<%+Dl1>F?aC1u5CXzeBU_O+#zIiMax(aQo?33sEy-Sd2CBKtj`u8WWmNUhKuOTz9+qh<_nNM3M^zCIJiKso5b(CPsY&03$!=86x=_|n)HlzC;sr=sLSX;mu
z}N8eM_NJXB{+T%X$<mQPT`yeV@7SNMVhrP+To25Bdy}4I1vhyVciOe>#T@D$TsSTuBhM|jYYwj0bg`4lB4BnOB*=L=alvAcGlQOaW8Vuax&;FedyE8H=y#F
p;nwQCpuFgfKG>E^Likf7i5xd#Mn-jsF3-I5zx$;17pS)CvWO!qn82IKh*JA6Fh5%uyoWfo6d}RRMjGlCQeC%sqHsJWyrUJ_~AU(-J#Rad~}y)!i|-W%Hgz`
CIzE;aOX9H#<U}AO&0LC>Mqo-1Ns`)M7DY=tkc`El9YjH=#3S#XB6fbEnAhido)dJlp{B=wkeCr%sa1->I}hr`k`r}e_~u>=im8^eZ!Wx<F|-}SVzM0JDfu$
0Wb-Sc_qcz;B0OHAoLQlw*D|>C+bBr*t8DWyO$J8_d1^k1`nJLb&gU)8`<K@m(mt3hG`=?_42JLV?VS!hBJom>BYQ3QneXcNq<%m2Q$guL~KHE)=S5^D8*s$
U%>$ylGB9=d@+{)$AS`cN2be8Xe$J8H>|<Z>?|49BCH+!V7O*9st)81G(TPgo1X*3Z#BeRb#{-QsA?1zAQ#;X$#hevV9#<m(ELNh7FeMNd(L9|D?uW2N+Jka
#jhMQx~_`elB?N|IVak~uA&m{Z13^flTgY{BHJ_jpbfwP7R&Mx@PmDYi!B?RxTlnxtUqUi)i`9}@fWbQy|$4+M^9LcL-p9CsfXM6UUd2N*Q~U^g#&D5sVj1_
d2F{xqdfF$*tGw5c(Oqk@METKFl6`M@YXPi&7ziYQ|%-Rssx_QN#iB^5G7(e6I-X9)1Xu=0czWztaB@G9a1@l{gRF3AuDkD#ZtT&r&2UAp!1imu?8Bu4V(pW
c+|zPmluyXtqsMo6T~kM4^xbcnoV!(S_V$MX?}-pOi&`_S*<4XAt5u0T+4BE5z+3zvDPI-ZwUMamx+vAj3cew-&6h+$;5Nj0v>6MMLbOFPiDxtHhH@Kb=hkG
?Br$MC}243H<6>VWr&|o3e-Il{bwITZWNtbj3lLltw$Oh4I$~tEb41>&@3X}t-EPRr!l+K$n8j;k0vdbmDS3!Z$|Fb3V%aA>-XOwDt>%f6eTb5f@xdS-?Gjm
6w8JCrXq|D(7imv3=2Vs>kE#fj(H6szziLM+I}oiwi6)Y;!+|7Z)H!JkCvLEA|PrZc_~zayh;vl3!}&^*>D{D=Rpon)yZ4sV9Z9X18qwYDqyUvT?(KYK(a4`
-~98v?-Z4ucoLR<Jra02{~zdjI&27v_ggYZunVls{n3gpPCF#-CO0keTN>f4sz%RN=!7+*7LQX6r0S#wIjC5Y9+b_Jk|ERI8W{id1wG2(AjdSPv3sEmovDdZ
c@BuQGWsCAwQAnxp4pTjx#_O^NASG_q4FEn5Qjg{BUzL!5CilZ;)kXD9zm=XXwj`V181HU=QTWLB}kUu8a8)MN4I~Adm!LA_8rD5g_|iRbjup!9WsGm8>QPd
350eNFHMo<Xp;5)@WX`W%+T7$m1()Tl<P_Z&{SzT<fv$Pt(=^|C%>-U=8^Kws8TveXG18d^WJ*g2bIvtFtY8h0heJUT3ftzQfeYRsaCjXqdItF%SGoKL=9SE
Ie%FbtuUBf_L7-~pQfe<`F^vIrYu`iyF)&0DYEz3k3XG*hdVSDHB$`F+~RMk7?|wx7O+Ip-IGY=NFj|_+AI+#S>wEX`xtj<IA$x`;rCr*Z9^=1)V;y(>bWs~
M`Du_7W^gMCX>{Cr+KSpOaic^t^f~A$*5Rl?5V!nh~Uj`nyB{`YP5L0+3nOsdu>2%^z6VsR=^W<G2Pa-{^=lw?^dDzMRSp{5ddo$-QwJ`;9P-9CJcjd19YJ4
lHZ*w6f*kIDm>o1ZW&CiXb>Kg9VNsXMIQwzNw{sP!t~OX{6EOC6jk8T-EOB--~q#3154n&JKSV$B|-QF1bOZ3)4<rg?j7;PkhjXW7Rw8cq!?u(1-VPFM|xb?
0Iu>XEtaUAlc_V=t|JrglpB7o{TKbL*Iz9LOk_<Ts`*h;6IGuz3jFd9RAFJ>r9zNL0m=-8=#VXYONR0r=0t4m_*<hNFUJC()PKsce2$JaG6!-LW~Odl7A7Rp
5-Za;mfwRQQwVVe(hMPt=MF0V3{u$hxeo(TVa3M~+Jg@-LM=rwcnXQWi+CZ5Ije$)fBJK=1P(z>euN}P8<2jJ9Jm={f(b19)HlU_%9N#lBiKs*qZ`8g#X$UR
!h=!&wYm}ItN?G*`KRnx4$C~P>jn5>mmX?8)cIJf08G-LfB?Dy3@;61+s{&}-amo4?ZfcB-*7>h#l}v6^eD+TR!bF7zwx9aoQ)729UrGmZshKz(rdyU^}Oh`
y;olvQkn#HMs@WCjEjQzpATXLMWj?>vAyT*E&K`hUp4&8M*ETva{H$7@7uJAUJt$9PYRuQG{VIeX^1h)fBf)_<R0YwOl0c3b}{U%BV%;Ct75ogU#gaae^!av
_^d1;CjT0AI5cIq9bWupQ-h46yFWI<PWeNd_vrAnaZ;J**+26jb7x;_E4Ygxqb*}XHj9RnZ2=gS{K0Q8wgsLXb-AJc<@=r@o<k}a*i8CHG+=9rfCKRO?!d+)
Fr-HkJ&lB+6Ll+UvSLVe7*8V%AFwJ%K(1glJG-7aXAAhPv|c_K)wQ0IXg#;d6*b4y3ff7g8y5baajGtFz+Lw1eT1{Bl+7)M9yoXL_<v(Z+#?p6G*m(BicXjJ
Sf;_}@zMYi^p8o@LhsS<TTTH3Iu-q_WJN2v2~tWgzQS?p7#5~}^hRm|a)sn-?T}g$9_G;jCY@YKhCylVfr%2cQ|tyq0-HN}?P$4ngPd?2>Rg0ERN3h$;5dzY
!hU+M(pES({=tqS!t?TNQZCE}7pMplR6u79DiuWIkO)ttMa0D6{Byu)<C}b4bHp5$AEfd7f7p(Um&~Z<u4<N&<?ey_E09HVADXmW&z7MUH;m|CJcA}k(Mk~<
Di|H(<SOauEs5xx+AfHR;7maCwT<CnLtnf0p()z&qUiSuUQ8ceel*l9-T12Iz-t?<s)0%c@`_=k@VS(zz2yULu=cwWN)01NCi#OCq<^z3N!cYwdn0P0P54)*
-4}N`3Om1#6cnKjM#~|K>N4{r_4E=8SEi_4^iay4I;F)DYC2!JU;pfGXMZATQlB33LyG4Pmu*J9I|;vATCXUyEI>J#1oY;^7h!AZlrXuLUj*H)AdGtODRO-I
==_3Kf`+L18&T*{B_C*|Jb&y1f?gv&pc(YOI+Wa)yPo7TbAHFx4e@Z}A3gDTM2~lR7R37L!BBp=RH*bdd_m`vI%4pHWVty!*Nfy7rH>=0pOQ;}$5xR39xK?L
&R3Amv%D+4OmsD8Dtt3h!d8TM`iZ*qF?<$d<d}yQp(UNIaQITH8j~;VijrZU2k-@Hd7W_R%08%Zz7Bi>bkv4kBQu$QIjYq#8s^`9k!u+;fR9#A3?UyI*OLz^
F4tVnWVyva3L$EzVqJHxW-P+*r?bERr5V2WM!2a6)dKF!IK=zqG2rY)=$M{3fMWeG>j?m?@3A$>ZL-o$z!Bg(%oNxWLqrBt$%EKrT)C!K%<&L1KCM|Nkzi2l
)q5Ga<CLd>GMs;H=ryCj{M49i+0Q!yiZOVVl`-KQ@Vxo>39-ac1TDGtLeSfYL1h%3BrOJVRvRpI>OKiEGN*Z3{0B~_YCf1y-NY{K#47~r%9E=TN{O)G7=tFQ
Fu57+P&9=v0k}dgHiQ3yJI~+6LH+}*emRhh%#Kxwlc)mAj`ndG6wDyJ58Bc(TikadjA&9bZ%{djjmW1-`39}G@1CINcR!_Sz*miFaoM#ZwuWS~y7K>hG>dfg
g$_t0;%DmQ!u;NRM@=jf#Y2rEo53oIzH{Cv?2qBbW5zvVGNl=;;G;A-i|RIS)!cKDimUWMT{hx7f4w+fnHn<a5NlcP`9$Ylyg>Jna;So1m~kt7`)fwuWJ7ZK
hdL-G@)sOvs5NgLD;i?4AOIlW>_@a#(wK4oxjMA3fMr1X9(d)CWN(5h=Y|5@*rm;}ryGs<g1Pd}{P+xhky8w#)a08KZXs8Hn0;PmogeCpmW?NF9s#F>cq$xz
@2I|l`<(CU&zVL$F%7--W7@q?>5o+y&uHZjIh!I;NZ7GGM3mQOZOI=+Dz3=Xn*K1g1l%n^S}Q<X>UXKD7_ho>Y`~i!7)&a_C(ks@N)TH)+I3<6YM;4~n9RF4
X^V!BkU)*mPON#vI~J=yi@j#Jl?msUoY6#)XeDks*2mC+RK7)>*e@}#0NiHISTCK0U7e|PH|$=~W{LlA3I=%WplVZp$ouFS@3Vr(IN6O!ls0{Q-CY%b+-y_q
VoJ9E?tyxvhttE4S;jH!+j*<K84;y3yu*MA!EOZ7)I-`N6d~dacTk75Wj_msyvNq|3a4R|7o=~ni<r03EOQpCQKS^JA^i_ZQ%Cq~&rjga#>&rfO$?j7M>Uk<
)3)c~v1PrtYuIAF!hDFjli*p8%+AbML23g_CA`(O;u6mjF~A-8$XPX-x~GFM`}jgx!yiQGvWkaceU_xTBq@sdHb|KQhLQOPaM})c%O$wvH)h1gf1+=)%bh#`
j7Qd0Q#3eeWn@6Py&APl)+ZafcKJS6Q}IX{=g)2ZEed%0U+uwu6>2WwInN6K{Pq@mO7yH`1=23vDr#b=f&cJW=yV2Wtmu)7ks;ZC>0UYtno_#l5*MP5lbKxf
m2q_pEh!7l6+p$cP)^uoD6w3$G<^l@C+WGB*5=U$p~WX35VoFKOdXA<#tm>IMk}g})bzNO5iZj^i$7?w#$H$2Af<mb@Tyk<Df80#N$<vDQAPRJ(j8&*-de9Z
xUb?x|B$?Eu)6!RYR#-%nPg6vZ)<4*sz^qH&fKd%8Ale?4vn*&664EgHBJ&=@*^D3hvG$7-LloOfh}+?LVU0*JiuAO9qypi3|4Tr62WT;lTMr_RBd+qh<uRA
z+%V?pkZR*Qb8MVOfPoPN_y>MZhV|y_|b+cd?!9%nm>qp*uu^#7Y3_s*oO1e)V(&#8Z`{j+JkQF*P7sG5Ix09p5D_Q6l%5f35~*b<X??iNLT)KOf$}n=&6Gc
$3g(0(Rj2X8t^qqyD@I{%1aIGxRa){FhB=$OU(C&xfKkMszDFMUO(Q+w!tySb7h~cDA<f09>lQ$V;{0swjhrkjHv^NVUFdEhuSn1T83|#y!p*#*XX}o%29V+
YQYo&lFx|Msft8RnsX8ek>vv9a=0Ewz!SbbS$tS1eUl&f#*(7Xi|L5A@U}o3dR1$ZLbZClVl`eXO9;brD$Zb^>vvJKYRswQ>f(4h#J5Cw`(`ClZ>rYD;VTWn
hUfPAHG@3q<p=td!HgDZ$ByeD)K|hg+$n5BkN|eo{h?9u0S;y>@FEdOpF%VOuQ|)BL&=LCEPWHl_x5}`x4Qd~4nX~|ym|vct}1;vgfz9j@G^j^oSkdy2Js@(
J?I6>xTcUjlwD2!pFRdv6JULAEA;C(mMjNf1yF+=Cw{=tpSjZXY<eA2MJMjG`KYE=^Ffxm=<4wNThDrs4r~r$eC7IPcSpYFLScz}<D$Ukz3OEQbC+ywkM<ga
Dy1e|clwW%s!3O6JUhfCUz>{54liDt;@(W0P<Bc+@+oxCp;Xe|x`J1rag3|%h2J%0?+4oIpRd_=Dvjs0229_;W@^p(AD%#D^L!oGe>aw*gJ<#0MaVcC!N$86
3ke!!KBURUGe1|~YBPtE%Vg$eRm`W#=~L?6*K5y9y=ysKX|ed5lBIH!8WPKsrlZtncZ()S;V_lEV&IKOicvZ}ai}bgb)r!AgIlYDE7e#vCYosP!L%=K`-oLy
q+LTlBcLdd2T5X(U*0uy+aGQ;%r_%;J0)j4TcG_>*nIhoY!Ydl6@?Q+qW>3gC=kM^@iz+kZ-+7vXC??NS*Lpt>wq8mAtM1wI~xW|^4WB{87bwJ6JFdFzpO-r
b2b<P>_tOoos3L&dH~j9`upASOOV)y{x6p;A{Ie(ukpsv*8M;3z?Fo7-|P%j4`{pD_20S)4fdAw>Z<2K@!m4=^_tCG)oaQ79QAVM(R@_CZhHDTh)M%RNEP|L
74q=eXi3-Xfo8!bRv}-Bw)dZ!PABd3ecYHHTO1TWvNL$~DOB<$Jpz;Z*Og7(1_6v_5g=8|hRct*ES1Xu7Zl7lV$N5eV~l>yl%VNuIJaN;ZLM^1oN{VL>3@jM
iem*e_*|=3l;B0CP}wbDgD)WqZg@T<e$cZUl=IK;Mr#?fDLGDt6~%U#<rAditOA1_!A^P;{hKEtgd}%alMFkwqaWLDYv4ILo#SA13{SGP&|GKUuuothy}xUF
do1tAAP~>AuhGoil&RqB{o?czRX+f(P#VE2PI-H2!RY+Z7=~ndKrVKwMTrgf2B@@zjEB&{Gug+&_O0S7nrl2PdOd+&0|zBGb9MRA^f~zw!mUo?2XzdNK;Q1@
`=8sLK((ew!(iDL>@u5Pat9#<t}X!5Gcq%MwM4q&Gc3fV?<9Jg2)Z4Kdjhu66WhKnBd^XlT3h+2nznBFVqvouiHY)Ua|VXPqCz!p{CZQ!ax=!NL8cgAVqi}l
cj5ab2Zl9MAyq59T64{^lFrJ;w~nFYx)fmq<u#RG$kQ`yk(XWi_%ykny@>)X2V2UeFIa{Yp@emn*<A2G)rP?8b!B%?IZhgMDo5MuhAX$EaR^j*Sl6G6m;+ng
J0sa%uK>}8$S+Q4H475HI8cCL(b8nzj`C~vV;!0|6|zh6u%^bzL#b8m_m+>oJ&+XC?(r%s-G2<ed+deioks(6KjNs}3_Z?$En}=WWs=hB92h=soJ$xr!=@F(
4W{WKoZVn@V*k@lfX1--WIJ9@s+Y=XIu|z+vXfG0r21Q4h>EL!T1<}T(1i};h+^UFug5SILbm(%-Pd|vlpWtLT`=c`^WQ32LXiMiGfG|eYzAlvs5zD{Zq{5`
np$_f$yc^KBOXZ=)hUJI1w_Yt!4(;M{lGaPxK|0{(YLZUI^Td76Snkcd(tMo+$&@VqDZsS%bgDFiHMF70oD&~*Umycxe|Z9^j0WUutiYkOa;x=yVXPXm9cMK
R?j1{Ck*RH9!F%!SO9G-(r)b}=XQA)^$8(@D@d5;epTNzb-1vwS6~mV@UsgJmKtX)@=egu-_ZwByZFuGLo5e!>5EVfbXZ3snA3w0=&Xc&4^mnLm8q(Ko&q28
oav5kDni(uq;ivdEEQ66-q5f^XRk?$1AZ;B=`z!q#C#B-zQ$U*DJ0T}Eb&&g{Ka^Y9(;&uMAsAkF}UcGn<G0;*XiqW(FE@msMwBs%d$2*XE|ndAW{qdCY9C%
m@uEYDq1o`gjOMT4sfTi&ZF<JH8lJ5QpegN<H3_c8V7^4O#J{UW)Q3n#{>hHZ5VqSl)^vNm*wEpZ6!4ki)^KkqYn+o;}F|bqUU1*oExy#b(Jur5lvPAxUsl_
zOP{G!p`m=x}k9&FZRaBH8RiwCgcT=??{Kt!kQN$A1CC4I@2Y}m7(tC_?tM2ixuFtVoS<Qa2N!FHQ0)>50M+CI3sPTAm_k_m0(DS{W)J;_D4usLwAqaXa%bX
L66e<xqm3=+;0$cAy;E<fd7!~TT(rH5Xj4Sk@6iYWxSsih@1D-CWmWTDLaImM{C$*4%3Ih{JLY@i)xP1{z1<hDmQi5Gy+Yu5WD>fe?DZ)TTe8T%P|~9^HI;P
jw~$a8|`iEAp9ol<YI|~CBJJzYUGsY_)<2o6b~l7%>Dzsk^B4H(#ovi%RB!5?^(n4;nD-M-=5!(Q{lZp6*<|7?h3KwRto$IF|QheGJXCwCNMZi21!t<+Rf){
LkXx|;_2hBMP&(E?7>|5na?_x`^kM|Y?5ui6U)_Ns%4F_7o&bAdhEO8<!OxIAfoK@^X^A8mes?OaAQGcXLZ-CT&i8lzrJgbgz@~b=1zV``syV5`!y%2(<rrM
)E6mQ8HCBgJfj*9c=(;(hf0(z(JCUsWD6bpnq>212*v{a{{^VF@@RGA4X_~c*8Dupva>kz3~mGQhMjoFft#S?&`-)et?9GdM&bOn{rNkO+)v1Kcu`NP=Y!n3
(a0O^H>`-*x%){10J#pR7kNB6LNM~Z_aF(OrKWQ1h3d2**2&|8*oL6Fuwu0P%@rRdx$SA*pKeZsPx-}=FsG&=o#q|WoP&kG;w_On9sQs*qn?G<ZXoh$lyXO<
oeY=ms<6BGiQ@_Fn8Jam@THOnp?!Nk8(A~Z&D0M42k<jSX&DClJ1KVrBa)-GhW~-AbA`ce?#2smY|CL+_3;%1i#7KqRV#MeFF&uBufZ?aRx=?}-H)1}q26ZR
GQgbZp+9(xgT2|D?!5xxW3N2i={@?SWoxpsL`3pj2U8;~;mZo^C<gX~zTjIRof%}oY1r&gchnX0!(~1wI<<ISW7_coqbZCed>CNM1l*2XHO<)qVFJ1KcEK}$
HVFTgZ=&V(b5s?L?rt#&*ze_s3}Uibkzv#5mxBNz|Dn*l!=Q_k+rl|&VlKC{Ui%tQQVOEy)-nl+7w&N$Rvh>AdY!i&8jAd<46zMjCX#)Ltl$6uS$b2bNe5cn
daVmYsfF0w6&MANP}rk(H~m*q%;_x$AIR?(4E)h*w&jnQ8l=Okn5-!w6pDv-7k20vwr$)J77YO~mYth`WKcwii&eW`SbR3;P<i&BP|PL}x$B^u5xMO_OW1Q3
JYx37QaoEk>ge4}+DO}DgEeTvU~DNUEB$1t{5T|q8I?2^H)ynp3%1Qz<6Im8F7fq4IWt8c?fX<lxeK7K*jbSx3znuL1|8FwOIhXg22<vv$Sl8Bl`dbk8Zogo
^{6`nVK7>kAu%-=MEAXAveiF6R0HvU6wbkVGGVKic-T~QtXaWiLT$U>3I>(<P9DrePKTk4fbF|2HB118D5Re$71!jOFWtZ59bPCB+7}Dt%Rw-SRXA9_I~~4k
GA#b=+{9hx^qcmE`gNXym)&qm8578zLo+UeCJpkOLZXQD{1-cGuwblucNVS4TTYrF7eh^Zn=mcj<@p^D{8GKpU6aqVJL?GqN%tKZ9k+yAPRuR|k&MXS*iYlP
#E9sh2@6w&MnXbO=O}XG6t@er>x$3+41T&hSLg{_l~mVqbjp$&Jlq4rjC=!6*|#CcOkfUVlAml2TRCc2Y<K_*$$+B=9o4hbe(iq>FL@f6GtT1>KUfEE;o!bK
+A`)^)@TU4GrW^J83>&R8D0j#vxtU#coGPnX~(aAfYpnF&ANqhYg`jwRA9T|hlbg~r)qotQJksh)OBX%Ufb#-(^376#7cdkmA6^t`p%gp#+?}G!dy5mmgG<3
lR~+!1tAg7CYUCy0I?9W{v%72A|}6!e$m3u%utviYh;hiT^;0m>-VtK2zNCVCZ7o!`$OA}?!C}q2WNDoCyy$>wik=Cb^e(gToq;hAKK{;AJY(W!%X?JeZfiY
eWyaaLsggZQod)+ir@%*(*)y)+eTt^W0GX1ldU|X5&26?#u6RkM3}Z`gjI~oJ+)dmGRIfw{^I+Ln3%FNrjlrjm9h&^?p*Tmz}Z$)l^bAFz11B|fdRdkMu6;s
#Op{a2tx_2^N~xs^Ol7@?1D>Jzk)oyFC9hjL}!Bs1dKugY)iUb{@F8zff-F|sovB(*K!NnlPG3z48H~~vT?C&@!2%LCm^DekHyptUqR?DQ+qC<nN?QHH)CF5
Eep!gWo^F6{WDlG<nnfI4|@4~{Rt^N9ED+^%q=mDZ%~et*)MXjyvO5FH+dsgEn%cn3TuEh9iad+VAHzQcKs50KWm3#rw`g(E%9Kc5qSu&XHsPSux7n>*w1>=
<YBCa;#p7oGS_B1qw_!Vn$o}Y{pdo3y_?-m{yKp=L$A@NWyDcj`=5;vG#**=Y_Y~5w2N%bRpW=S8Ku8VMOnw@7vmrKo>wRModLcrY<oHwyKwofDNh4SSmy*n
F*sbEyt2_OKmoL~JQ_n?K7*GY=q@)|k%|1_%MkAt6Pw;AeVUDZf|fe@Fj-Va&ai));pGG0dV&0^^Y9Tu7I76V_GV?J16fIPm1>HWDKd<u+LtjN()>7|i4($e
$@~4p_t=&HA^CNpF}`{$>@m%~n}DP*vNjzW^|eo?1?jnX*&<~3ahz(wAkQnkGxSK0*rforeZ_Wy#47}M9|~Z|x)~i#7gP7-6PZBx(sDbA_XN@x{FdxpC&mh%
9F#S06r~KxHyQs=bM4(YdC5mz!rd6p>COqQVe1Nj84;AOy|t2U?p(Ogc>gmnraYD0c2Ra)$Nt>{H)tLTakn=7pS_t_Oz%Hb^u!Yzh<jJ^ri~OFGtFtgN%B8Y
;T2eiwu(%F@{NZRiC8G+*G=NvEg=_tXsOj<j)!v>nBh;Q4QGiq-0yX#Gp^_X%*nhTX^ETto%z69T`ySzz`TnK&N~D*iMJmUvG@+IMAy@>#@r0<fA8TaTrl8O
L~>>*9X@$$yZ#KvtOB}IL)4K<HReY*7|Cj`h>`p6V3{QBtH?+s^=}r8OQ`g)3AZwQ9$E9rdaac>afGK#?s4O@<7myH5!EMIHTS*lW5;fYj$waxeQ5$(3VMY4
T^G8u5HAt(@T)5k7y8+a8+0}}dB0QP6=^*HW5~)ii#KfxxE{ZhDS(V&x>Pg{sV(}@yl9Qi<ff9PD3<0I?gl6#F8q1-ILjhA1BUwEE;|~hZX|=%P0NdgFZfD5
BA`m!e%o)@?<0Fg%+CwCl8ZdQr`oTWi^+%49Av{09Eb;<L}04T8`+^5E#6r!$Cydic<+Y>0Af08p*c`r!__t&5?ca9gtsWR%>Nn|6|FrCFP}mE2!<QZL2L2}
KoI58fZO&B?eYO(vDu=(#QSKmapJCb=opncUKNDbeUN2e!^ozP5AMXuRNPR5ud9TH>0yF>nOUXM4AS0SX4TBrYuy7Ms64!E{C9cE`H*A@e#i<g?pCyNf#R;q
PN`$`KDSN{is_VQYWtVU&v&shQLp+~Nf6>R_zwqp3{e`1X_{d^pf_F>kJ88eZWb82|2?>0rC>fU503&_L6((<@D^z#li|d+@0L5!?!6{0P<o_cFR(eR)k*nS
$oJ6mGC~OYZb1Cxcyfxwcv)#Lu~LiIg)Z@GNDq`WOAr&9r1*J4_{<TWWdzK`4apr{q$_unPhGmeb$Pz*bJ8)t1)bTbEwZf@kb1^jZ&!WU*qk5i65@7o*mon|
cy=K6=FtY|5V>4sBRFXHlieWwu}J8f-fsib!fv5cu2wQ=SJ32JNkC#lIcN0v{UCkY=-uk<_5~DHM$o#eC>e@@tCXTlOJW-=faHps6Xwj)MAN~Fz$V$3G!olv
CRunWBwAhS{m~d9#HSWqEtrU@CJ2l{&Zob#F%B_iI;9%0-1?Npss1q~06T|C;u4b1*t+T&qK-~>=VO`;CO-`^y`|=R2{t|er_+$)O9Bp)c69!}O-s-dlkaX{
`yk<{zB6m$U-9%OJy3mH?gpul2p2>vi%e*DtM18@{ob_Aq?Gp649}D8iwBnmvWjAqP5N#x+q0V;U$y9;m~Kr;UD$btwASq>zcldJx$g5+eNW@Yz+aI^M2AE)
Rj<6eiK1S-;aw?cv%ikl`%im@lWLR%#5Lb<;ix?_qw8CJF&`Jh8r$}2eu9uP^pRTy*-RxQWcMk+d^A|+jIa||C@8>fm4J{Ij_-o13xsZ^tx<+t59$fck|XCg
jD#x~7#+Ur<0~M>jqVDP?c-{h*;av4%gcwhkPw_9=FP&qo5x)Fw0Bjpz8h^Wj7q1St0gZt4kSf|wp|j;>~O;Tmb5BH@mPj5m>Wj_GYk*RJ~cXNdEg+@d-I{8
l^am@b7%`s2dyTFK^VfmGWntN^iS6<In78DOg*H5*esaKAUrTvrdwWHnY5gI)4CYmw*V!%&eXt=#l!vNV<Pl$wrK#vSe0OEO{vfs*SiNsuLaH+zT5H_!3Ium
L8Jex^EGqy9Fopa5*%lYKHX|>*LO>3h6;4L<Z!Zk`V=VRSC8ty;ZYy#S;o7G{7{`4=Jj9hE+Va^*6{kwD(kxQ94hN~6j<xn<gaG!6O00g8O&Mrdd6BX^Ik8f
>Nm-b!ohoo68Vq_o7JB?_a2_XOD1xANzb#fT(<a26)~yJyiCd*Vyj2_5fw0cYMRK8UL=O}^izf^nzqql_h3s;Y-*#})%Y?Qv(<(hf!8i4w3h(s1J(ATa!sk{
2D|e)sSzdK?+GtJT8j{N0$7h5Hu#E=36IdF&-KgxdSz-h9}m@uK!pQ?T)C`1qTOF1D*QS+LNif0xDu+O|3t{JXqzaStak!GQK}kaeYWq8YH|fR3-o&LTdIm6
pOYO4ypqX>K#dz$y32@^eBr>cRHF??qJm<1mBl4}JK?LTyv4Gh3{Q3FF-SsTs=V;hVKf5T>SGxYxD?p6d?xbSP)rH27M_jleGBI>nth_B{IUCs48A|54I-!E
NaH~xQ|U<dZz*LSVctINV9075@z%!i&*og%v`w){BcpG{aFL4RjdNdtdHdHN^(MGyxbcxvvyE?fqEqUrS?hji2lCVjM4_1ORr)mMZ6P+EReYiGq_k-AivGr+
k7RFgCGm5|mc~U7Naf3S3H$rjIPwx+f|J(aUZ!{FhvNCXiH?2R>N$kmBQ;mGGO1ZXt1s}1r`m%@Un5v})h8#U8Rrw~A^VWWUB=LPUn@{_ake}ds7M7@BO(jO
>hR+p$1{iL_np;LO~Hu92O6H@gPtw82v=PUn@D$D34Sq}*3O;X6rid|LqnKNhEEiVIWXdjY?(YkX*zXFSa8WU+Gg~8fSc5??U~v0$hl2?A=aWjgu*@;Cj8}1
-HC)<uaJf^B)-)-PEV#$U^X}jGIV#(&9eyUN`MY`B_KZ;OJdw1Q)y~{zq(W76)Q@%_C4G=?geeml!KmCMRn5gut>x;^28*h`&@<mNA){ZdBYV!(Kw*?ZSS;J
zp6bfFBmrtBEslT`3TslAKjqOfDUQI=kUo6;FfMkl_5fA!)4*#l#`cjgUu`Kq^yGK@!?fgx?6omAxZ>ayG3T8a>1osuy)qu$6P(Dp1=A0z#B<FRSO=oKmN2{
s(_$Y?k$gfGH4vV=3y2jM=n0S?jrOy=JyL_0ClSiT4|bca<?nDZ?qSQZ@b_Pzm)yq1%vRlfdFjXMZD!kmcKd?uZAr*9~oEhcYlokrQGV4C=c9BP+#FVvyv_p
Mu4{&xX6(50t+btASU1*ww}Btf>x18<iF9}0T(fCn2-^O$0Tg&N2Hyde5Ouac8D$H)pAe#i!k{02G1Y_OSv2H+hKUDMn?f4YJ_1cW&UQuSpeV-_g4|K0!p<f
s4=uO6p*9RvqXG)PCP0Fku9S9xEH3%&1-R{yKdJBtoeCY2n<p*G>qQVLRb1Btb`rdG9h!Zf?S3;pmVRXgAo2ZS~lt`qFxJlJZ!luQX#<`5@Rk{1xmTmRMsYi
HNwI$PPBQ@We6d>N`m<i>+acGqKr|KZQm#?Pqfw4Ox`R}t)<F-6JXFF!=kC)Bl0#5L^V^GoGMvT_G}k2GrgRB9ZbaU`KTP3%RfF`mWWiaoa5NuJu}007I_Dt
ukFFX_Blpb2JC{6bJg`7s9rg=@#c%bP&K0$^BYbvGdYU_wm;?ZMo%)iYTR6?s_MhTr(YdIMZD$k=U?M4)(fkz07PrUc&P=2bu-4+jEx-^wQvjmv+rSq0fyA-
XBrcAJou8GYh>Z4R8Ddu(*I{PAX;*Ue%?uoVjoC;B<cQ`9JQdw7EIAyjI6YY;BT9`CWr{Zc<n#p2A&~5EIAf+ygHF+XGBDnLlMg`TjK!ly|_5peC%z*<2GkX
Dkm}-Ri7eZGQ>lCqJi$eccQM6wo0e7Zr4mC4bil<P>IP{_vt*#;rtBxc?8jIvsf)C8>0m&B5b+`<)4}OvAx!Op?>1dJObm})Jojm?+5$X-rEtfb|NV*TJIA4
zhzc}^u%oFH2P&4T|WkZLR^Gpp)D^x5Ph2~mqn;-DfcFsYvte6Qfj5*h-Gf^>czIVvNeqX>JY@Hejq|Mk-1{D^Mr1NQ}*X&+wT3NekYIA4Zxrrhv`e2TeD&a
>}BCD4cRG4>-|?Kf$tM=`E?{`ieqIPeOJ8bxHATrF0!Xr66{gJ^Kf(k0698f594xHH|r`2&_gbs!cpN&_T6hn8gJFm3S><$Jdp7~)xRh|zVQNjESJ+zJ3Q}?
z>k;==9#v<UDp+^#3n=V7R=QzvM3Z8X@B{x3_}Tyu?YqYjWkZ|wgM(Nx-{64hEH~+wT9tB4s<F`kehhRhUI*Ie|A9gW8=io2krmovcyl~y5x7os_vkwxuCv_
>Vb;~^~aFLWIoFf#LS{DZBbaDIat?dHpQ>c*J-1sw(s(zXC|3_Te)KAx2C1Gtj%5`r+%1fNQ&uGs*$B?PTzBa@6|prXQ@Br_v`ZU8H8vjQ~{{w>t$5HH^<_D
>Du<|5R}&zj99CZT|nuhE}P~<^$Rh#OjHfUkPtCFM4?+W2wEgeEZfIWkz6*_k(OzF4Hytn1?m)=Son@+CuqJgJuI%9{PP~Ap)2e@$5ORP*c+jBQm0;Dvo%Y5
a=T}*0`;7}8o~LolbjL{t~3iNC0`S<@V5Pnca<Ar+|}o2q>x5#Z1l})YLoP~*24|)0FW~0NU`7KH75R<&B8hi^4A2npk&8=I<XGlm~GSQV(Ng1+aq7C@xBo^
#IeL(3TgrM45cdKwfNoP*$)Jn=;R9Jx4P~}<vqsJI!c*JbfFOQ8Z$iEBLj7>;&j3sf>K@oV0rO)0DV{Jb^Py5Of{`h%AoY708)fxoZn<N7{B)Ouv^wp##Qyj
WlG2JJz8nigGU1f30}Gtubza}la<S@y~C~lgZTS*dL?hV>^whHGph+q-|jz~_@jyfl^Rfh(jsC?Lj(oe&no;nq4JCrkxlutm9M+_R+#qG-}e<;iC>yZ1;6ke
RC^@EzRb+zYdQlyg$JjQd(PUaf1OK%<)v{RZfC6r3g1<O7CQGO6!z|QD5A!A?3~bOW4VqwCg1<oSA#)k$U`ZE;Wwei=lh$Z6ZZ41=Pb)*>A!-1?LAurzv6>^
Ph0Wq12T1oiToh`*G(Y1Cx*-T{pzX6p^wU=ZK_8rg!DCBsG4x<!3I>vSlL_-vAhT|p$=ar4(9U|*+E*<$c<{P7R6*w7s*=_&|SHi`?!xOCkDC4x)EdoAhweB
6kao()ngUjEvLbWDr&Yt932ZzL8kJl#X1f7#+Q6$>;<ik$CLHZpL}|QVm)=$(ZHDTo62CcWA}76UtFvZ{uQ9}6;9`AJWd9c_}ZAfi#ES-UQAX69t+?)Xh^!7
OIaO%8Iz?^w@}cvRAXV+!)^Wz;~{M8CADNGFWHq`d;aa(?76A<4k_sZ$FiGd8Kc16E=&ep)8x}Svw8Sh<yV@tG>ZP~4i}?IF=c_rql#W?%Nv&6*neqgBCuIh
%aAIkCRLr)CkU58c2HA6YczHZF10g$6;<v<t=dMWwO%hXiR$G%#;DK!HI2{9i`!K+yrn~#e3T|8N|MFiRIB-4vM(Yj0)ohz7~@jL8?TZGWSB!2{LV$m*<!RW
Y5Ga)^u3c1&;};-AUyj6d^U88ZMsm9eCwZXW+QDfX5yPt&1x>)Z-Y2KKJo_9B5_9qIOHUf!y31MOgrq3mEYGf38Kl6Zf{xpLGI2>5z2jLT)~GHYuOeX=sW};
4Eq-C_|aM<%yu}G8-1sUuJ_rC3<G?Akc`yKJY=qGPFB#I#9OHo$b#*4KH+dIoY`)=Y$ODo;bY#1-gK)_mZCvlvI24pFP@_lfAxBtY)U0iwy7D*PsS4?b48hJ
kp1;y{2-A|ufXvl*=q!x=#}LtRr|fK29;P_Ou=n7K&UOxD~gO$A<>Y(B0O0F{Q}O}KI{O5;VlC$sM&|vqqL^B9eIAhmS~dG#+GfUg#z%3?F`=#5#G(aI^8iw
z@_k1{_UHyE*0uSQgU<^kJ}@#tpqp(4=zG>LzMWP7}}k&9H_|ss<@mSs&Ty-!9ne$BuodTbs{?GnxJx=-^?_v-Y`?gudg6^+a1Q#YE0nbUSNuT4n2}2F1T=y
jKfWgqnByiy({R!;p<G3x8%1CKbX~CB({4or2OxoT&@b#nAeQ^I}Q@e^D{pg<_C|33oHFE=`SpC8ht`v&4Mmy2ZRfoJ|2z7h3HnwLsNBGjW#>zL8+kexfFb(
;us4>pqzNm$-YHI;lJnKUtGBTIMPqDC`F$FnP*#n4jV<I{v@`c9S|0(?C7K8E1A7LUXUK~OV(u#0b9^PmmH2Zn7~f*FKw<cPeICA{qjE%yG7J#lsA_Kuf4)H
oWO|*FATO*$%<E)#xn&(WGwG_-nux<%F8y5my}I##w`zPdyn!r&hlg+R*k+Y$bt?@uY-8FdbT^<mR}c4ltd@*Q!n+}RvFINVVsEuE<ddsY)^3N+#RV79cAxh
H!4q~I1Q4c#PAzQ&%SR<EPDcqcj=y(20>95ssFD}5>rPD3oPfiCuu}Sz0&O}buI6Ig;paSiUTo@NnO8m)B+;)Y#arW{?W?sHylykLS$U>i#;ZQiWbS7xZ&m&
rci)mKsA1@NzBs}L@xa;*m0m&b#^zp!DV^t0_^)EzKNJiU}YZhJgUwm5h4j7JEEpLD;U4T)oLc_T)|_vAW1_j6QTRa1ErK{S{%-o=dY~wYKs`MShBffJp9E#
3blbL<-9pr@-GzJ6wDoY>n2;-6(TmVd0t^GiAH)B@R|&S#k3#HRR!A*K@S8Lhj9X_S)5%exO6az4BijnQGuVJVU+u!Q1C^wz3Or9S;As5J8YbX@ukp_k>dxA
SGx-ip|$nn%oTy=iU&N=beASl+F>9!H&=ham8iIjiNt=V!%q;}ws3D&uxcO^A)VN|-^h=)5ytZpVdr#Gu8HeVac6cq%sCXsY1!OGt6+8X=pV3mE(W@gyj30t
_1ZUwnkhnc$8Q6N2R_i>#y+1-R#M1vTW>hNbvJ^h?HSO3qzGLQuM>&oT^4L(a%UEU727w0?lTCE`579P67#ff;?JCw)l-%)P;eTqAKH9FLW;VN9Zo=QHvlDu
x(fl-c|x}de_`S=Gy@{*`ZKuvM>&xhTA7FS)bD}fzwJU#_4aJ?DJr-ZCN@m$a@N_eAC_?ueA;;rhI^$<-+|2bm*4c#a!u*tgPs^5a@OZ?A9=bpahGM~2!DyG
b^b1I=-C5ae-m=?+`?yje`;&amf<ga-Qtf@!0P>bI99J^1q0+j2WqN8%~C8t6wJB{GL{YgYka=Nw8t>aJ@P2^Q0@M2;@!6!tgHJIidM$Sno7x$nSa}2`st~A
^C<Pr#bB>Jx>+Ir`M;Wi_hN!MZkOgi7mGP2q>A;#7VD&DL_upvho%3~Tgfb15`_6UJs+R>i(2YigZX^jqdnjT<&xoGobkXe*_LrMigK4lZAHjU*M^IoPA7>t
j^*v!%1RgeW$g2n{&o0|?CMokt%Hagx~iutR4ti9WC3@=tcY%F);*>Y=r`C%?s3IwKqp-}zdciE3{m7;L3_ArG}YhFVn^G_GL|}8!cM<#$_4y;@r5{H4SiJj
@F}CHStYy)MdD}l=V#fTQuvInBgZOlO@{FmE4UJaE+;eZ7Xlgpl6W9%c9hMMHsB04qap-_F#Qpzt~g}%Z4!Ubz2(AKis9)nTMkDcZ*d%6S^<KpScT=|Z`5_B
ypWJ{Jieo))^%G9tAKC**X89tiM|O!w-Wu#A&-Y8^Tp=whQwp#vY^H1l;G)*an~-8Q;jJpD-q0thf=|PlVwo8SjM*;(_`oCHE&yPv8=$9rqQyOl?_k3V%s9x
yY9&3B%dlF+i3KdbWMql><FltJEQ-`n~a<_R&myluff-THlbRg6w$0X3dZf~g$G+zmNK8Gf0sy^Ni~AP@<i5j)!$MQ#(9alOk?slK}C&{`{AQN6FH{Wl)dqV
tB22sqw6ukQ_9o-h%n!y(KYFnbvE-JG*LulT|fLi{XiN#9LyQwW*vJ3y=s<q(Ou$nQK>{)TuKseamL|qPYbyiy^<`ACPT`PBmfhWM5+3-%`){HF&EtZZv4jy
$~9wZuhcO&dO#&h&oWrxt6Me^1DHuO%K0Mg7NP*(_y1Vzd_qNKl})Bo776G|nnhTdJk}Axyk$Ij0-+)}@CpSrse26bNM%5U5SCin{W)2k+0*KysM|+azKrtm
X&R-&a{|VnUfkJoB3VYB5fH)k_O*o#*<4d0he(euMuJ1X+>uJzhDw#&g(o8LK1`4;z)jwFfERoyF?n}V>l^zAk^qZa%N^nEz~cVQ0bXu2KA>L{Cj7(xjC_nK
*c#}2%Pl2RzlSZlv7zp!q_$t+lDj&(aK*}fn2!Rk<hhO%v<qu7=0%9SPS?(^<7f~Q<LFS>Nj+&1ftITNfxJliJTDu0pAh7oxPL4cKbh5>^3(ETg=uK#qV<2;
s*_;sT}5{NH(u2R!kSQD)p_{>syH1YPsgu<DC}_Gtd+IDY$eyJ{OkraO}|Mz=NMCkG<bXUjbg@j_F~tTEUx8a!G_4}_zxvuP@H!ITc;@J{`o#E!Nnc8puc4v
rcK(M)n3mr%Vm*2I@wwLn=*1B#?#M~3hrjsrDjTtkyh{oPatBXGBUuYB7uVsOVGvuaU>>utEm;LaxzbbWYgyfUNK`Xbc!UG^12jK;xKC<;Or(UQlN3RnH%8Z
$We^&t1>%@={`AaZ6$fp^&p86*gs$}E~v&^x`1#umPDrITz6N_6irB5=3>Axm{&ANP8n9RJ{%LhoDq(vuFi0>hPE;unqF?b5D*Txs=O9*=J*}?2VdCj4e|+C
zHq&u?PyOI(<;N((y<DZYFd{p^z(AmsBUOuR^7+;%cy=>Q^txqa(j_PaDPE~S_3^0SPEgNSf+F*zupyAlib^YHfNO3gDEuiaQ#`~vY+G06e?Wg95QX#mYNdI
A|d{BFm9YxxTj&`j6Z5RzXrL4Q~MchU*`Vy>_JN|joG-TODwtbSD3V_zjBk)_kp>1m`4uN>d6;Q_ZxsfaB+t#=DbQ2q9;Z=&`%|dA480?osa##x|R+-LaVk`
Ag_D^1L@>6qCj=JjIT$9r<=MQEumD%O|x_Y_9pSFnEd~Ew>K&f6sOCtrS;L4+J}ve%b2_2!45EXEOx}DrLh41P72O|q88|0pul_qSA>rP=#Ta`ys#d&V|`r1
z<l+Tm(rP^qt!A0`F*6wLYdORmj;uKdEqK8+LdutLa-3=j}sBymj3l+9-T`fTge*~Z;2P;sz3{O<f(2+j>hY^^b@s;+j(-@P<@e_g!sIebwjQLqDx-P2<?n1
N8t?eS44(8G6?|h7o!KUu^G63dK#h6nF}F1u+3_kdb4(-W$Vg2to=#&C!Co~Y-<Kyw?F%h#zeKk+L@CAdn^jEX%t(aH(Hbzg~5DIz<6E4k^1`X$bWv~Ib?#<
V0-#f*4d1#V+Kb@DjmG!rD9EDF_?wk-qz_Yv|*SKfP3jP%>~rbC#KP!F40C%X<!?dk52=QSV4(ZA;2|wEhBflyy-Nuq$j~8Ke7sqeaoX_X#}<PJD@Oz;Pq3q
2db^aI2g+xG)|r4gvO2HYVaN~Sg~d7(LHgTXpZt>r==<BE`4Vi?n?e!Sn2g09zZkCxa<bh+TEnia~{WuyhNR>S@<64w}bK?c5<?B5&5Ap1_ee1G-=>oxR~q`
xu7+-E_Tg?J!W%SMFaEJ6EUqmKQ}LKLMTnPeos_`O|Vj`^-gd%w~6z%NN1ZEm%N%fDYk)0j=ki$>1__QKlc&dq-mX!kJh~7Dy2!4Ls`5f4Dleu+~vGdd8rsV
&b^&N6g&ySFz@+^J3+M3#&RXF;nEcPlpvdwN&mp<sLoA7e&$?6HaEhCxS%yrsV?7)&%Rp-57>B%z>jx=DP;K}g+LJONT5*qN&SCd{tUiV%iT-MZL@xQWO_F=
@g5npDrxmLKRp}ZG0c@r!%uA0<oncnFS<gS>;TDOLVHJ_$7xz1@KR?9QGzvdsk^p&vbnJimghB%hlwDfR!MCsEln}6KP3PzBr)`uRUmwTc&2JC*!;liR>e7n
Gzqu{!f|2?5|jqa;PbVt^m#IKI$JJb1|^*|_!|Bv!M`pLdt?seyY$=XIS(Y=o+^KY(!HP>NNd+;ujAY*VF><6SdL)wyPA;PMQN#AXEU+6ZQu?~k0$(iP_>})
TfX7Cda#oXgd=(>lPUpkZCU-)<kGizeT3Tr2)0%-{n)r20fHOE@r)krTi$VWDkZqMCOVHBYPNKeNtZ$MD~wpRI-lCGu$@{*i-XM4nsDRXYy&=}e*BZ~IHh;4
M3X@#DcZ3gTz!6k6WoVY_y0(rYNt0_?c-md&0=F5$pKlIh<@)txA($8P}BGbr8NE!H^1HuzlinF02|P`q25DaTuS58ZCCCZ_ir&9V4AdA4Rd($OCfHlst)<Y
MVF|s%dd-e;vd>Fq;*WI;Om!fa=VpqH0=^n!_6E1wQrPZ&iOs(0W4?QHP${by_p^Y`-R)~7E03`m_+~S*1>}1K0MrEGX>iP>iVsr)1nznCawdzNVQ6bF#isn
AP*DMcfn#!!B+KgB*<+k{O}4+6|*xzzOt637beu+;3MpYUS2?hWy<!;c8X-<HSKJT()uG8vm!pig}j?LQ02Qc`J`>wLI_fRdm56*6^NIn)g51JuAd<E!M!o;
0_`&JP8y}4pC1HUx~;lUyzB7ddkyA~HL$Nu?IsL}{!6SwCdDtbD~o4HHvW@U{L7&BhqRE(29{X5-K1_qq8<f&A(c5J3Fu^(70;OeaZG0(Zx>1&5tjuhjPFcr
B=*>~XXX3}xQw<;OQ!aIi{TTvCzLpkr~7AJKEHlT4_wUF+t03w*^Qylxt6&$Q!wkP>dc0{-JpH<Udq?{28VY-*4a%{wUug3d~23RzWkA&`;K%9#796NyY=3_
gKPrNJ_S`Mbu#@4#ylc=W^>tw(^5&_8K|K52i<KBe4-y~mmkHmNhc{QWY`9cmh1s&jZQ{DPJx1f>|<H-%Jp4~8z<4lg?K9Gp0zRHONxGr(kCIpi*>&aX`;h&
0`aMcgpqf6-md!@HQ6qlQTTMC{%z2Hx&wpVh$n4@U%sjzlt|XyLKUN#P_`9(%?UMZ1el5p*7HBSf%te>wEsh?1tuP@k`<}Q$?hePHl(?;a+VxGXXBArKnzUK
a<CejsZO`od4!aGiB#w%la=71Fcm4c^nb=E9{X%qirBzFA+oXw!H!=_2di=RiR$htR617uqF!ACLnHvbr+fdm;g?%4QAJ&=cIA<WzV;WN4hGuuL!H|XW-mG2
Bk4ydmH<p=1v@_yYgThxNHtOhvuiQk?b`)1()+=-XQRRttqMtX>-XABG%R`%t|rxg91dygnO3#zzAZuE1OFgi0R+-h^oQNk2?z8OvvtBE>y-=FZ{jnmxYh8C
$jU!-H0H!Fretk2yE9x4JSTO$VdUqtDrFGgfo)pX^%ZDMpf}b&*{YmTI++co`_tC!uw4stP_*Xpp^pc3v{TIhTv0qhFHfy=oJiva%SrrV;Ah18^l=^8(1ne@
sT578+baX>GxMA_rHo}YYWNy{HP=<%EcpSrj)VP*HT&j+0RLj&l`s`0qge>SFvrRxvh)R)kxpESav;gC(&d&JmGyb>S?=L*iT}RPVWP^ffE7<!o+-ty3px&U
hwL?46V4%*fSXfJnKyY43fxK&U67GG&ZXLzjpW=Jd?&bBadq`~b+%>*cY?M(Ytc$*9#>?f9IR$Aj&%}Lku|UqW2JimL|cwF5EF^dG*@~3=6k;$7e(bM?zuNL
$g0ORlHgW*>2E)qe~H+>v3E@IP({1MV_lB0kukg*wGXpl%h<WQdDU=?O8#<bxyL<=QjS~L-l(uI{<<ZE&ZiMA0kYn2Q=JNk7ZwRBdKc(^%8-jC*IE&2n-K0W
L0uQ62oO-Wd&3ZtGPGF@olWVS+jp}dz!++5TBJySJ-xF|j<>~ncq(@)27f~XS_t~MZSLb~H7OtQt1HIlN7U3zmMJI`J<VT*GotzzyFE6{PZ`xu-^wM!VH;2p
<Z<UvSWMd7?jxq@;tlOvk_I#l{h-(bAM%e@YoHFmwiUVsDMQrMqZ8IdZM36Z6h17gdh!_0uOYj3D=E=827{JN4%GPAE$tP#*G?M*Arb0VhthAT^v`6Pth9*H
AD!pe(5Pt*3cjz94*zaX47JmHmJHn8h<Ca5XcCpx#__6O`pOoh13F_`Z*IL$<~6n=n$Ou|^&5b_ij0h|n}`zQ7t|l0Sxl0$*+r??Bw25rzSNPt8Kx};nGwiV
{((X*eQIha7!*}sdC%R7kb7+vLC5@w8BHP!1~+M!Pa~u$V^UFcz|^fU$B7m_U`pmZC18%Tyla9uv<{Cwj}7VRGwQY~W9W043S1qOncb?lD4+iKb6YbRJG_hi
O+Q!tfo6JSB#7r8BR#1b1p~JWxT}m)m!@U1DxpEXL^TA=J)#bl=Ya6W6U5D~K=6QDzZX<s$&ZZm`d>$%fb*%8eZ`&oA3&C6!KATY*-D(!sa<DHAvH?^u2Ab(
w%ewe#m>OeNqto6%KkzJRA?G(vX_~7z*9AZG~>lCF}YMj*ho_E=G5cV`3wC_iP?3_yQrbDs^CjnnTr;3^ppTsriKZiom3#n8U0ayrB7obJhqISiFEk@4Nj^)
0`B8L?g1#Em6O5w`}+Kit`21j?F|Vv{WNBqKQBI9`HyYgRxp*YW@yl)j+IU`JHK^aD%~lW9+4oyuv+IvSx^J!a>|Wd8JMEkDwNQdA@RlN+ecmb;Fny%44aMZ
-Bm$Hd?vcHA;&7-kCN}C1Dy!Rwm!-Ti3<Sf&kFtKQadiPUPJFs`yR`08aoAod&F!3HZs4L+cC2to}A>>nAn-wv_#H4PHJC&zls%DUxpO4%kU%fMp?Tek`%JT
w7G*e^L#^(7MhaszmkQ$M>Yl3wpQ!(53YLMECkSt8tGq$ca3JUlraWpFN{AP(z2sZK~c$o*Gw;9@!F=7)$Ptbbt$W(n!e2rPVB4wSJb>JyHb0uNRlxgWk=8o
ctf(mICR4vRj%b%Z%N<>!HzVTkrUYTzKEVTm9|02;k4MQCx$43L-C;oOjj9e^>MbY1MP+NtNfs7`Q_;)sfF!F!?G#b*IHV?S;w7OIl<#{tcU9>c~GtDS71UP
F7e)nKIE~r!6Hgc707WRc_o37b}TwpAg)^*no4VV*Lm?Zr1Ua1k*4vus=7Lz)WH9ebhxc<K>ep+g4k*90ATpw+oAt*H8c5C#q6HaY;DVs3+emCrK=r7_+qI%
xjY$~$*-EcZs3^<PD|V?qhkZ)fTy_97ONWVY?}X0^^fpOC=SiOl^m>0fvdICee;{_=?=h;pId*!FEdO&c!#sfRS<@{r5g=i{j#=h>SB5C=}em+VZS9#Bn6k#
7~|Ev|I&1Ouz!1W4gS-ABlsv>XTZpRKwN+UwHg?4CyJzIbTZqcY10c^4+;Wjvz|+-C)oTKaOcJ?Mf#}DnaGEz!O9iHl;4oSic83U#guD4ByNt@b-bG$Tn_XR
sI^i@vIaiA868IZHBfy)kZ5$Xz#DbaM5rVJWSiJ>03K|8hP96wQ3x+bJVJY+L6`eUCGrmR_c9DiJD|bc0A|D$$8k&_B2gi5qGJ{(*-u2$HkEi^SevrRDfbd*
5VJRWCz|W=on@EF+j#v|tpa}t67QwNuxKdxGh{kMes8m;y(J^m)sJlfHlc2l6LN4DPW*=^lnUKO4a|NL>H1edNyPaIMwKginU^opm2Fp+xBt5iycH5^Hts!c
)E3A6q5S82LR!6>F?6f_+n-Q(GYA$%^ct_qTyYrKVz_um-sZ|<sMdy^&(PKrsPUdSJ5W&>3tw9#U>`0NO3vjLDi1JLH7ilcgO%yDp~NWMP!R7P`NqY5*D*s(
taGnUXW@_DLt8FhY+5J%!B4zvH)jv`Q2q=i=llha12n^?;<wP@)6|ml{o}CU$2}djlMVE}tQ1#l?|dO#?7DgH``x>}&}d(i6FaOd;aHb<)*{Y(*sE_ou?KN!
_b?}Qa%r%3MCu^NnYh~qDPIq41lIy7#2NH!>GOw?9d{5rbX-g|DMYS5h5ghn?raeaQU%Tatrm>Ri)A4V;pMN*z)`TdG%=$mPMCLWyR&Qah_s8}3511LhD?Jp
>%C}vmqfWQsS|b%6!-M*$Tb3r8<s*UC2*sJjH1d#uyj*?rd}~efgTH6^71B<{2#NO?|M?{FmFdD>OB^RT>`isC^DmRL@j5P5=26}G~NEqy<^FX`^{>_ksMF|
zSp8X-2ePAx;fNE8~Lr3vuVSXHd|@>*c$(vE1cpn{>XBNj)bQT?SL%7-3&)zF2AdM=j!>tggQ^u=uGRo*Xo_0-pguN+E<KLF;t;)6~KNxg<u9#_7&g>VFdSN
Pw0RBmh5Ncn^+wS#^l+A)=bL4FbP>#7bvM&?r+r5vF0b=!p~-x`_TKi7otd}J4DgZ=fIz3a>C{LsxnA)bzm)8Q<6;9gk?STC2mp+U>$%0lws`9y0dM64}Xvy
*WG5VN0|7F%S$_N09KD6q5<e6cfM1+o(E9v=NS#hop2rgsqch0OFZa@XmqQNH7oR%%~K&f=p(vB%X$cHlDCoFvW^*wIB02Q4#pEkuqyJ_(F~uLeNBglnWR@z
MNOO)D6_~nxHsJpD7oEHo{O>$lH64P8XHyZW)r^C^BRZkX0dzXDHbN*9<>jR4W<t(v6)W+imGd>l`Ch@m*tdQoDf#vEp{HQDBn#VEC28RcGMS`uKyOuFv14C
6}&Lw!Yd)u+)a_)a7)}%jH2sxP01P03zd#Hm*@Bz5L~xMcGxu?fO}fQacKC>sK~1&pVKYHStmF`mxU~nc8RJCWBbE06>_8-Q57QW7$9^EUC(6rY~5#9aQS+~
0F-@hu5A%*PxFOU221L=F#SzhhA(`(s7r)_BVTR_A?ltf(5SoxaZs-0PY-KT3pNnL?J0*<p_8$GD2B>vXd5{umXoH%;;-gFrP`HTG3!FDY{s6<YBT7O6>Y-i
DjDkF$)z{_%9tfj0y>i@mKe{d<*nStPrQAwwgq}M*V(umo3H+^Qr2c=*w1J!xCT%5b?gAmNX`ox{H+9mWw*nYAxvk1jKYE(taHc*q+<#ppcKOf+uQ6ju<q<F
tuJ9^W1{s9^OYjya#X8We$V&>0+1)!PBlP$>;mW%jLn>YVg_H_hr{kmaScyLO|YJ@TP9!Fk99pTOfY>08Lwi*nOUVBW(m5YE=m+tiAz&_eRZ~)rvf1ah@L<K
K;s#=VK<$Xx^<Wf`2zXzS%BL$gBUX`nx9FJ<maIa7&m<=-JTD%CWrx<r2Y7nU~)g%k51*K6e;{HWnx7@TY^+Op-!E>PC2`R?}h0EFuRS+;{#Q18E+Et;_rha
h<u&#o9x1+kd!n!1oZt3LQ;k1oloMW3AP_IytbFdHqCL!PN35Aq8g8^5dbtXeU}CBMtf<+28ofE7mq6Br@Y#M;8~C7(?>=<wHi4TMhAWJYBJ#?>er|bKEtEc
&1^h~1aYTndev8gD{2@mMwDzOXA(=aDQ!)!c_#t?Gn;qu8Vwa_-#)1;>XkWu{vh*RgK#N6AKroz`E9W8>b7A3DJX9|ux`P!w00BO?gSf-qv$?iSaH{U8C11l
C?3yIeW{ms#oFL+WV>U&1Nn2%2x=Se^~{k}u3a`H4CS(0s5;P?OW<Q7H0X<*<z?j2Jc|mGZH{3J4q8aJ!)sqxwHZz62{@{qLSlrCr`<94nt0$&a!sfsJG=W5
haz;Nfnttokv-z5(LdAZ6f(MuDQ0ALTH=yiEy^^Khd<5f=fewd%RCIC4lb*vk2v96!U3z@LS%z8k>dJd$pqCfPohc}dJOmi`3{LqtZ!*7Q<=~&kNM*6N0<Jf
lD}qDwXn~Xd*XgGh&PKT##6#qZ3F0dek;KnDS~QAj-jDcnV(;B@G}x92=UT5@+&ZgNNm^#M$k09*_4*%sj!U;zw~X{kVAxtZ1SDPolJ43dE)W&qxL~1+~Qe`
gQ$Di-VNnxfpkLi1~8$G09Qr8BMy{Sp;AncpD+1t-MWfJ+yz`hE$Nnw51VRDxLWU3@N+R^Q=SSm`ejnVvG)HiG}lYb{l)1ja@`mUH7B%@;cBSW;YSi9JUslB
Ju=~($wBr4E=?)BSC3yhdSj=w(kN1gfEnjS#=_0ZJ&hJLp}$$G#S^9}m6xcWe#xwwx=>}Ci|iO;{qSz;g97p!pr3JH4fe7)IN8=jdbBXX(b>adi(mH79=>23
DF)0*U|%v><e)#jO)OJkB}JNqQ<-=aO9~w-DJK8&3hb&N%0V<dUu>VPQAKj<cAHP(5}_K7u1tn;f04vn3Ta!ftDcL8*dG@3Z6Qqf%eol^>BI?k?N-WE-ecv<
nhsfdxf3bsh`yF9XRdD(CE7!#7^oWx{N|V*?x{<yb;9Otj>Ro8Au4wQ75}CXXbFbLns>*r6ZKpR?!RUM1BeBFbX_UtrcmA}cw_5-n+pMuN-LF7No7>doGAO<
<-v8J)kDnJ+1HXpm^)7*w#C07-B?e&lSZYgpneyPan>fiyv(SYC7L8U070UJ9i5o*Y*y4nCRxBoO9bz&17w^wj*LY52F~`^d=@b1Xt18NTp;VQ#|vB#Fr4F~
{`>NY>UTGqN*|6GArGW5`|r*jT7rmVjV=pOR{Z8jEVdCT^4HhhxlR1E20dU+Kf1cL+$ne6K^-PG!#P*+;}poAZVf+V9R5sniubBxvbgPP)7*zfo(Kn}zdLp+
N{81Qi8iogp*=SUe6N(3N)~r3ZG5XJk8^%*9M6d$z}4++0OptjQz%l+;qy-6@u?Eh9%d@$D6>@Fqx8K71<uE8xUnaR@FxBCWXn-Ii9dg2C{^>Z{py2VdC-Oy
6CsOc>DIEw@4YRerAyD1W(F(v(x_Q(UKWNX&c74zCgsQ1gjX?ymzaC_EwB;n3D_^1NadRR@mkYoU}Zvkib<~Zdu(gP3Is<nwEdEXkcBcSmTqrH-Ar<-{?+8;
+P}MK6uyh^HcDgehqvO%?RgfZ=xD*CPrT;2DnA-t)cPNNUl{sTtGmqteFZbJd-d&-l!9frA|T8+i<E2=Z|CF7XF6OQos~<^IqN6V-2`oKItKGwKGpr!;jq_S
W%@2cPl|>i4$JfDUM;kJUIv+oF-WJ++;td<Nc2-3?hnCQ7fc#{cLN_mLkI?o1uXN+v6YbgBg*6iAXhFdw??@<|1<rh3>W&2aX?tqd?2~Ipo!WlT4P;qw=|D%
t&WO%){$iFao$U6_$MBCX+m#oPEro3p4SyoIe65dc1Qym>hWOsr4i#y_K}|+jrDwQkQ1%|moGbC{)isZ=G)xMwN|XB1^Yv)LcZdpc8w$Vq-8X)^Y!t#(!v+6
HCDGbMZU#27r{p_vC?kh$co-E+T}Ue*N4eKx3u3B?;|wbEm6HViTu<~%rL)T!iZDVHre6FnA>Cg;U&%hpxOv>f03dHBJGU(8jV@>@Im2yklouSTEV|BCX2ag
U`cBUW6mwl##(A|8t!;VWbqLsRZbMcMs<Vv>L-~H$uJIOU(a?$zNdYr@$D5(e+W~);&v&3XKUa(6Mqot2@_JYCwB7kx&l+}0FV8W#H}e^nj4Id2DIPuMxRGI
lfu<!NUsoAn1Fp-O;5z~>0ItKCdiTX59iIY6U&v#A`+NBE6F{=6mcm`aTc_ko?$4!5#{hkOXyh~f~N{#EGUr+tY-}>@FJB0okXap<_*SKBIey#k<8ALe;>3j
&vqNwv6(lM_`qHgq-_`>IZF@BM3wWBJv5=fjnfgwKVyT&FyJ7opN&1maFbF5T~Zd2PqIh*&xU_4`hO*|wS9DJVK2ZvD@(iP(LUfx<Cp(8)j`ivtgD#hVSG{l
GCi>R4OVjth0o(i7MHvh6@#v<aO4q}Vhqw((T;klJP$TKNx2_}*&|ozvjc)zvV1_Tdf-7rlyKo?1cw<7jKoVe8XS2lnK^CIv<HSD{lbl6pKAcS%H+<_lNlp~
dXs(7wOSxM<bfBHjoE9oXq$BnLkkU$L^pfackAA4+gTC!>H-lAKE<@`zxSd(-HUpn+ACnK+!CI|L*(|;)!U1#?Os1_{~h}&Yj;Po;?kfyu1M?<H~{mXUY(-o
d&>MeefA*%4YvBi6m7@9iH8*<CZ3nA&!ysu0%4-jjJtjrFCN?M7{Q{<2S!&`G+Eg;pexE_0$${#8Mis{CHM}*Kr|MQuArWLGjQOZ8JokT**nq-ab3yVV4qrm
=}0pgi?vn#8(!*I*Z_lvYan56CUi5P*2h>tT36X2f~i{!V_&rI2G+Efl1EVAB~)3iu~`o+L8)peuwOC-yz}HBpZ~fSk6ycl9Hxw2r^Ukq&G>aAR)Y$`Xj~;E
4L7HDS<4IVg0N)vQd_>Q6{*|L?#`8J>Vwp99n1KXS`OZ=u-DGfC1}wb=ybkx`m!e_cMULYhx}!;t<sq=`Tjcn3bSrDzce!CH=U9fS9lh43eMKq)An{<Ixh4b
+*H=HYj=pL<(mYN>k=$_!hWG>B&KBzBIN}hL?>iX&n#E#{+VhEJQxOs<N&IIKMXm_Cc44c$l&fD;Z6Downco6`^62UaK@SvZIRC3xwf>}@G`XN#FHy3UTME^
w_wD>af~4*REFC&94*072#5g1daQTmx|Op(xT2W{l*+VExoZ7ISY^yZ;OpD44gS)2WPglm`Z2__`omsSB}6i6EmNVwavK6rERe#fb6arT5mkWbuMlnYXX+v8
pPf*bu10f!&eWN)#-7>ti5d9`OEIsc&ZvUY@fer6yW{)X%t`q^UE+kJO$?WU{deLq*qAUbcqhV#giP;V(h}>Ufi9}C(`uUZi%&dB0IiYc>*dHPomAEa=>S(%
6vqpQW+^-u44a3O<e0xhLnsfSFddn9B}(b=F8xN1U~Q$+h?T|w1ch*G`!Q;M+n6T@MS~jk#;dY$>Y08#WW&%Q#wf$lm*UOW=BFJ@L+o$qG|!^H*7a-I0xp>e
gbJ=5QXuKdoaTNduk3HaCdQQ#1{hy>YJAwJ)czt^D_=@1y8HmohNKpF;M)8GgWf2{=ixICb{cg~7DTB2g~u^@J0e$0o~_080L$HN7WmNLT<q&EhpgZ_80W^7
?GkJ1?Y_iPy-&9S4mg3WN{Q;*x!$&m<mmulJy}z>raHP&g>1=A`ZWjsi=4~6{M`}nn3y)~juj29<%&mb*#L6o$78o^XdD&Q5PoA~30N~9l_gCE`@lf<kj8#}
#><&<@84ylIjNF#=zxLA(Hz%C$U-qQg%Sb_Byp2^_1;${YVjlOyL_2%49sZM{5N2pP56?@dr+Jx)rXh8GMm|Wb-KHEjf6Oy&^F`Hf`6|7AI72Qhpy^%ijZLC
^z>*6sIhanY=kkr1n?)S0>qXN03FFfDs&g;-^l4P#0<YeI2d(wD*%vealuB}av+{@kjAcl^v>S3xRc3W)Rzxpmz|nC61FX3rf}}_9|U+;c%fV=rq-)X^y-La
*K}@V|0JM~k89!22mL1mTb$4{lf7p<y?r9~q7v7C)829Ir&*{0BE?7qf>A4RkK1C0>K)VD^S9qho`2r$AMqL}vk<cjpH^~?amVD3&;F4HHw*<t9VGP^>6y9R
mR?Z64yG3jjw)4hzC}Z{EG28-eul*^<(G%L-WxJGp1hy}*#*0T6R+%B+>{)@k?&Z9l#>%`9kH5&ePNXEuPp0&92lKXmUMVjrJqOM$Iarz*9T^KAj&?L;ZA46
`G`^?oD0O<liYPCj@|R{214C7%0c@-JGdCVu^WvkyGt8&+3Ksrg?Ub>@{c>892T0ttEvl*vp$3ly0fJ(6ctHr@4yu0p>u;Uw`_V&-Tn;VN`kpO6fm5vEl^Fe
EzuKu$WQld#%DxH;yF4;!f4wXZFlqf=N-D<Py$h}8!-qd1$aiC4K>ZF!VF+Ie+AUey$wW+q)q=5rhKYanezKZ`2+I3|4euO!tQw}yDDEq&L(KHVWv%N<hCR^
?^+jjODmG)^D7`_7otqnh>j~HQZClgd--2mV!jgC;y<%{yYk~E?TL7pe6;QbmJ$9|zs4ni^xTXg2Dw)$ywJ)gDvQqQ24N*>Ys)b!GkI@tx<H<es)Ckd*y54%
4ot4(8J}$d6#(7wkrA@^d9o6`Y8@1F#K7QaFg*4k1VZ1Em1i&UZi}rV=-8btH=l8Co{SIc;?vsAUrBHPg(_^$1<f(=hep?H2Z&}xF6fg^s@}o$zJ~%H>fBlV
h2WbJN{rKmAt)er4Qk9Wvh&uDLHSYI2LrCFsuehYX;w~Hy19d$B3$(<y}=-X7!WNEu(r?8P2cC`T_In_CHn>vkG)&@@gbU=3Vw!%&qLV<SD&l3DMUIfT$XQB
-l_xRug|C0&2yzcuJ2DUoW{V?<BR5WI1lSk+lV{&u)r~(40jeaNZT~ZPI>B+-=r_^31j%F;P&%4`nFcwZ2@Q9k@#r({b@rk6*%i8C%&sUT>+bwrN9xg)y6QD
mv)M9jQ%{E;(|XIz$_~S+0cE@cw@mFloRg?{SNP-)$wsOuUdr&LW~%>jHrz{A@-69SLEdniJ<qBNwJlk#vJbbwPZHc>N^wk=tDMp7uy(?5ZfdUaA<(Lp=SPW
uV1u(At^ea)|t&DjCdEkX4e8dSZr-Z9K({_gC2+E>S=C%TAJCpWw#pzvU;za2OGE$!z5p_F)YtS<cDEVl=};!xZsAn;pkz~oYuAv6~U@|qME5$##EgBT{k?q
Yk@6puywl30#mD-I=r&p$L|=hMN+EYafnOp&uI&7%U1KVeT<gLZILBnm1m82RonY<n5h@Pr&b4J)~H7hfOo8jctvTR22qAr)_K#2?FkqgcBL_9db+tlL0m5c
G9I2XaHjv4G19v>h)U+W#>*}J@`e(Xrk8sv4J=P8tT~78V6fo5TPdy!Y>19NIa5z|EASPB1-DfC0=&e{59?+fDtf4&?W_sL@R=B;4FW4=a8paBM}&3p3K!vz
`913PEM_o~=Xc8r=61Yj?Th?!UiS~Sgge-$jVR*2NU`WSRKA8<j3>U+#>Uto%|6k2Z$Vta1|*qda(vi8gm2e$D#C$eB6XeW*5TBK-GjY)w|X*)Vpt&k7aK~)
44cNuRaem}>KulEQERUj_In-+DOpKEQ7uo#HES}c!(fTZPIAur+P#j6*0?lqwb3Y2P!g4-Xf7+)jocZKb+~af8OV0B)7@sJ5oaYkDbmhdAzK0CWgg%>uS(6}
yIHFi{prKb6W2EkBnH`BD#LKyZ*tT<&8n%lb_r0#0cD@cq$^^_SU-I_(Ufw>yX=dN!I?sH!QEzFX8l5YWR{GxofhpXDoVEXfFsy6IqW8v%2tDc7^?EC<EGi7
cgC^={XokZeKG7YZlJvS39($I29H_OKehv3D2@}y(?wf=Y|QHu@_J=QMz*vOINFFqrG0g7<ab^Qq@==n6E7G}clKS_^WSU#GuLMjAtBad0Mm`c_xqCIwr5G*
N0Zvy-P3eoi#uo;nWEcdntXvU6NjH;!o9t)u9kDA7c^(Y4O1DOVF0$7q&IDtG|3(tj}Ty!qFc}hE{Xq}NwvNo+cBWER3)~F`3RX}8Wj!32k-oFC`>DbyBI^5
zsSU!w5Dacl-X(2oruE<#=K4Pgyr4~^+{%u4Xf~49}1>=))w*QslK?L-kI{nzVZLOf8ECogfJIpChr)qbI?p(D-@`M81Dh3!*90n($&S?Hb2B9nxd&#ddd#4
FIY=euF|())+e*|gSFI)-%^0pLD}&zpPcR6N~T&ZjpA&diogBfk<iz3*Bqn6zpk|&>^QEh6RcHiT8IXD%ZIb`p$&-6!*x?Ac*;$vf5JN50<w3j%LEuwc-g`G
08Or8(i}{%>KQ(;L8D()FqQ~)Ge+W1k<g5vf*?oVNtq7EFT8yZL`TM^M?8ry1uymE?6S=pe-@-WQrw84;o@li@q{A;8<_v;(^V~YF5H}ULH}3*%WFrS>;YN_
fI*~?bC;}7kg+_VY1e2U-l{FZ(gJy>P<9}Px)=}SLLX9DAG^0WRGTdl*BvB6@2Mm=!9bTN3(Lf`^uwKZ!ewy38p&y$66VRYINvaNk=u^yp(4Yz@c+`^mSHr+
26qDFi(HY+IT~3D#0Y_c*mccS3h$0&1hJ*-`RcuZ$+xl68@4w*Qtk|VlfDC*d;aOWsHD*=Euo%)6+TU>Wx1oazbYlYoiT4{C4Z`jPK0VXGjphBC-vdEZ#8|m
S{zi138fVlW~-StKhTDg5?i*@SE87y!fA-#etBWbNc9%3BuP=s_mBoFpttj{^`BBjUJv?jc0IE=bAA}xsgrs8<_6T5-|`1Qq>7O<n(s54lUKNts%e|rXaB6@
B`O(;i#^yau2xtl%b%==i0)Fq<er0BmAUhpy(d<SrSX<Y>f}?wyqi6=r=Ih7p@tk#tV(@Vaqll1u%ClxK5IDkxUKr)L1Lp1*!KiP>zY9(n056qiATc^g=2Cb
ArbtB+lV&|=$sMnTB+q*Cw+FuNb1wr{@8)Ijsuk<DPv3NbN2L&q0;2k&_O+Q$?$l)T4>@mwzZgK^w3JFSTzmaY=T>Aa_qa<r}43u9jJ18^YB<E9kLFxCtE^R
BrlFHMpX!IZeNjM5&LOM)`I5k5VH{~eX0-QN;n}bRoSFLMT!b~H-<|d;`X;=Cwb}_(=)qYH|Z#{mCiX}&>~nh=*tl`tY6tZ?Xrw|{g!)}Jkj%~b9GXpiFJ${
4~3wAYKmp?Pv8@}ZrZ)ZJTVHCe=;wVFe<i}uO`c<qTMxicu6@J!{tx)TcB%opc1dzcA6wT$0c8%F<tsS_?o_sOvipn)n2XmB)L=A5s~6vfT;~05X)eLsfwV3
;ePH(N9Mggn9{D<EG&>RFQ@<`ogcf+UX|N5N4bglLwZLu;OsHGf)ytKxTC<i_|xvkM*PgHtl(Xe5J}V!GT&{$&@l3xcT>vu{(uRE;obW24YuPK%y(t6${YHC
`gt-b(GlkXm6baB2TcjGr{d)u-EMA*V@;lq43)xSx=-oTEz@MC|0$-W(y~lFO&!bqT4Ok6ECjegv0R<rgQ%Q#u35y#J(m}u3;?ko65J8HlBBE;)W*cgU@@l^
_WMAx&9fQ7s#z?+BsNo8F^IL(mtxE@E^CXL2*xuo7qM91($=@MV9@}_TL~x-tPA37Q{qHxM#*IQMufSBVFZ4gVnYC?*JcbVyUOe;2Ll0wq;VVCVC<qBjBI=Y
zA~|_uK%Mo!`;_KiHYm`9Cs9e*EZH{J$in!c#(3~M<O0({EEZ|ipk_%QZe&*gj3AW|9hVdZaFH$0*8{Zfz_5f+QhRVt-cD>p{t~QbPG?ni{XU$lY#_04w7=%
QfMqatq>P5>;Em_ae_kDxcC1)R9qrHQ4`3ygm9|{;yei-XhaQOG+Z_agy&s2S=P#s#|2s%V!GT@Phxp#x@jFpFJ2&o;rK3}P<I8h)2Grz7a*qw9=$_-91r|@
<_H)5eZJ2xyB8T1W6hoAd&ELyr@kR$)o#n%^`Ujy!p<>68hgx*rUyscM*YH@qsnoS*aJl#_7rFBmNN8y%mpm@)fiyJ>u>B&uQ{n8Tbt+g6MXgQ8$gKa&_x_M
6X>?!24-PxR7NjMBD0U7$D#2}>Glqf*!#ypXScBJd6737`64da%_?7{A?UcrwGalF_D9vt2H>`RdZIv5!Af^qTD@D%{K&G$pf0h<qh$M!cLI>nw;XW{TPxox
mg=a=q>hf%G!Q$neoti_1PSk&{p?%0$zfFC$L$@r2Qcg}TWcNE5Qe*e*}L3`bWB7FX*$U2oS#J}SK6r=c)DYs7ub@CYFD}tF8PsRzGIvc9y8P)Jt@zKe+{H`
gj;!EdC*WHNrUk@dfknq6+OHyiG=cfji&yshA~+eSr9yc{{g%^;wNn48=ste%@7?`INNV*%w|kb8uPWY(j*~ugMp=0(tGNX8=!Mep2EBxAe8@+WnGksvyi=J
V6JX0;+-%tnC3l#w<c=dSo%y4G?-zY^eU9}SdwcmIMySi&yC+Z=NzEr*^Sz>I4GCfLj}(6kc_(p{#p<CCD1-E#lVby^@rAp?@@0N&_Q)y(^mQw3k>*Al{5b^
i|&}#nw9nZFEmJ}`oyPM=OB0}Z7uMm*L3VST9fTCrQ<fY{`D-bhkqrwDA#el6S>JBx<4PCY&U3PA^F|1fM3;Rj+v)w756Uv4k9Wk?O#OT6m5f8N1`)Y>sO<N
LZZmanHu+|;pcElwn*JE0e?CO4vGIjvV<5nX;ye^&D0P_FFJKPt~73(TVI6UvIeJfbTDyyOGXA~@%yZ%e#nHiIwS@0SJf%k4g>})W}D5Ed_@xjtLgzo<3|s=
FrK?tTf>0yJ8z0HwWnd)-p>{T2_i-w%G_ckJ6SpIJTzByQhxwA=Bwj+jHS7=t*WtoaUxBZLg-tY`U*6AL8^Rg7Y`@6ti=TTbbmrEKrhcTx8-1_(}}IdKa18!
QYT3g?+?<hjQtp8T8TV^!sT`c;+Z6QTQE&;G|$E78J`_5FN=<$*xNCa5dSWt=Szm#PXSM!X>^<)Knp1lgvj&_Xfm!Z2_;IAU9*0jqJ)qu6X(acvhBtm-Fvmw
Ti0aA$S310I~Y=VY1V*SVx~~6Xu{Z5RC?Tlu5&_j22%BeAI6tqL`e-@@F^FTlM^nHKC65zA->%vRIRg!$Jm$<CCrz072WgTyj1z`#NTYE^RS0u5W4NWL?$jy
DT(SrqSMU}98;~GFqDO8_^N53mDz%7KCe+-oH@2}VYQAbB-QcXfr0!7t|)CwW!}s(>7Z5O@Y7og9ezogkhww!{6(HkVTa14*qj5Tgn>f6VgUhHe^?5nCP9J&
hiCqy4z}#^1?Wu3m5~f1ur&t&{@O(>oA%aKzqoOJEq=RG(UTNU0Mj*kMd7%WBJZH<Zcgj!82-oK45b?u(K%dNZWhc&6D<Z|orKbrZ~N^9PX&ae{1G(~^CYw?
E!<$1JZ7sH8;NAE2uF5Crul2oqV!Cgk)qa@Ee?5q%{{>03Pc%{(;U}i1~;;iu7;addpeJA!G{@e1ioSLIAX20v7%tVq!F*(;2|dTjC*3c{O>k){>i)Vu8Y^8
ZP0mkIg6e?ZGm~0mF-czM7iDEFJf)30@9ByF%2^D9>-og()d_$Rx4dAX;9q?h%e>RlwHFe9~UIL&fnjfZnKrPzeh)02pxJey1gLGJcz%9ipXFMep)ExFl_Gt
_CfbrqS|5CyU0nT*m$AbigPFZEFW(6e(aZ`zRW|0xX5U+o}Oz`V^FzBwwyOA(<pvz&9Z59MzLvF-u<kiGx!8NUj*uK!2Ei?%2vxhigVf7TP^sGF|o3Q^kL_@
e-D^4LyIZ8g?wHUf@XOdcMhvNqCm+@=M^oZ_IDK%yYUA-2aG$fdStFK87~f~tBkHtu<p)gDG*!ALjF+wEP{Y<59K2+`@Bm#1r*@vp~k??Z}FU@5X<}udMH;e
BECVE0fhG;WEB)e!2fVGQ#_0!oNTANEd%10%9M0}l@oD3kegt;bEBbHHETN914dd{ebCyWOYMCZHcbAK^D@lx1mcovicVW-<`d{~{Vhzex)S|7UL1#xAo79J
Y0!t}rP1gHC{@X{(hqaHs$r+}NGm2r^0Mxc^GcPH&ZFzINTjyzZ3GX{u3~)lmg}S0K(N_`ZVD?RXG5ym;8i7wWiCmnf?4Q%EMYd**$kj5c3cd`$>J09HvP+l
<Bsi?KMB)h(wOYtT0zg#RVgx{WdU6yFW2y9Bwu11_L<b@61EhLK|-FI1IFQ<rVB0^tz{}?B@dN*T4TIF+y4+w^6(M2t<Pjr=RMBZ=ka<?Tm~;7snSm!z=pm+
0f|uDD+&$W9ho~Vb2xv6O-QDUA_E5T(9C0};ml29Gfz$Gj%*{WC;yOqP8PFvhf4O=4H0DPp1RKAy4`}-`VI}usrEvc-OqSAK$5I-GQXHw;&uZR&Jr$^seW2R
7w>~iA>2vrU_<QOp{wKh7R@MwxDZtc3EehDGnH{53c>yX^I{dpx6+0MeQpE{EkNDW+{vlN-rbJ2*odVJfrG*{%>1z|1h&Fa?%6xuPg$fvPpC?<FN-ND>6md6
84V{Of^rEbO}~u)BygQd?k{>)pWWkrBG#GJixNs4qbDIFb#|?5{x2pu&dq2giFAXGBu-_w$6gz|gn!Y3J42R~gu&pZ>(R>k=Hl%Rdw>dQ$<$eNYQ5XG=`{Rz
G7v(^%8H7CXa4O@?Cw|IOF}V@)U6SPO`;pKZ4XVl4tGs>JsiXqV72oYeyHhz9KM;ncaZ_p<|??AMxUgm&uj_Hw%eR*{lNBuTMjd67svm2(mT2mQt!j2>@<yv
H+td2Pj2aLwKnZ3!d*RDw5jIg!9>vkt~6$(u(EhCdhrJ!8C=qj%OFt;{O3M;>W~F3P==8wOe)cy6t$kJqAiKqn=%Wx?~|~2xfo{Z`Lwny8|Ya;sGysjg-Y-l
a<}-ny~Q~8%-ac819`FvGe${2c@hdTL>UeZ_|A4cv6s}e|3^5no1JWF5+OdjBCN>XQQHoU=&~}o#*bJ9l~X<;7U~NvWfP)Px4hj7;O`Qa-YW6z{a1ClW%z~U
j9q$QQ$>|HcxoJqBw{y;zYNNYuZCoV=X}HdlWW@qDUXD|FeK=1Mm&NRoNQa5r<{nr#(Gm`l<Bh*zXrVpq)KZu3ba^}Q7&!oSM;0~vc<CaBA@#uh|L?z1Ba1;
19RC~4c4YZE7sZPpG+<HA;F<gxblORT&1<zDosHpS5yEG955ZB4osN73=Ic5nn95_#9KrkUfpa)FbH+fH%fLhIvUlDc>nhmSo72J1x;`^Vf-=t`$On$K?)Yh
V_)M%jg$fIY5K!VFJ1*oZQq*?+n;rg=LTnZB}NCMH=Q-(u64%VI2cQQf_}mFIv1znULCTQ-{EBuXilUFJ-`Eacc3t@xlT^s(o>P+_gWtUha1RysyiL?h?xK!
iGS8nFQ6FgUc4~h6Pd25CsC|J<oSt#BKR-eorY)UDmXxxz5WZ|n|fC;vN>$xNskU?`VnyyWD;{4P{sIB=L+!9H%Cr_>3r_1h~4C7E|z|)=yP!yY&@|{s<v-*
=$ag2SY&+3>~1c~-`sc&Tt4m(<yPqGSEI^L1SfOrNPr3yb{i|xiW-}04{K?8h6BX32E9G(BHa)|ntJoC8hl9r@ddP}brhlj-%rOLn>zj?hDr+6skf`X_Gjhk
itQ3$E1z1ZKlSVEtxR5E2}P>`K`-RZM+}S}H4$b#xRz|!JhHHd&Xu$kV9f1h)o=A4qJatYnn80)NiZ`K8Bq+Y5gyg|rpuOT&lsR2*nL~yUxx#z@DjEs<qjr@
O{D!+_c>As2TEx}VKRQkDJbT?TExD_57{fGK~b(|m9qJuFn@fS^gE6DhPLo6D9yUfizYAfB=y5739%2)vyZ2>EHtPgvM6spR8;BVnefL#zpRI{5!RTHo<?Al
)F<v{<d|EeA2#|PXvfpr;}#r4ATzEpKa<`ph)o!*-S$TX5t{e?L>XxVsdLIlNT<X!O{$LyZj_AuJ6ds68U00&lNcLNKeMXKmM~{zr}R3=(qeQJ>(gM40raXE
@^7I7rYnL5`b|gk#OE9opTUl{UmH#A(gfFMLzOkeIBq(tqq_NUyf)ff9|h02WeYIsF(#=5OSM<E&PGc<yv{fANI{KVAw#xgf%b{Fh4!|oGN91HYPHvmAy=bz
#Rge*y+ge1uy1|}rn$>iRapkyQz`NTrY{E4g=Odm4gfAq#4~cIq?a#IDN;}jBji(}EnkBbVE*$JXQjAaX$Vs{X0jTXri4(cVe@5O(#oTAfbJCf>i67fHLh-k
L#Fl<o(YW}@xwsE8Pf-!@A<`T-r+v`y&_FC((*T{Rq#}KAniz(m)K@CY}|r^JZ(bpqVmdNT75<u6W{6;_9P>PFp&Nmu<p)9LFD0JAhd2?<-y^K4@>5|ts)v-
=pI%?&up{^@1mw5&jimo<dWFU`Lv{E8+_V;;)I1Q4#UEk7Lk`qtkt0pREd&5_NRRydC4GzW-#*#{S$6X#KX2@H};eQ3+DNEbGB4Yorkvupm$7dD6x!T$wTAN
A1d3=ysplOg45T_e;eb{<<StT-G=65L9{BCv*kx%(Sk18jbiMM?NWiLa7waubFu$gXfVKu%MCjd96iu{-MkNRzK%HJ8mu&tsRC&TfDpfQuN-54gq5AT@kMhc
%Y~3|-&AvEd28rY9Pr)|#4>-a`#qMiPqff@SMbX5wkBh-Q$~I_HS5~PGYMR{qAMSdL*y??fudmF3UM~d{f;bH(@(L4E{&DW1wF&})9Za6g}v(nFVv#kz$l37
n;0HGkCBgF;E<BO26B@7)kUC6cbF={LFXZ?F;7s8L7Xaph%`Q>)8H&yA{4jj=;q&kk5r_G?vg?<ti^7JDgkwfgWdT`p-3kM?02?K%jV};B+~DprL^&kIzVGY
c(@#LdxBHQvR``YP+V-w4jn8L@IVNX$GX`3PomzrO1c%;)X9VlngC=cvZx+0T!8oLIksH>*HYzccWkoE)_^j!JudbZC;wOC_RvY+C%iOPT87xD4wGPORJP!5
Weoe&VaU#c#bfa0su(JTg7*t_ehX|c*CV?V&C%5zm@)(-Xes`@)}iU*?Lzu#@itiF7P>);+{0W{S;rTGDdkzFgL?2`z8^e(yB)6!xL+(SvL9cwbWJhdl}^9_
2=3f5&YbfptcE4GShWXjtklAZtNtkn5Ksj<Tt+f&t!x>Bu~7gB@4Z-eopRzW{|kxMQYhh1vJ_99Q&+Q2^2<VGJz;ub^qXq5QVt*22WDYCI59iOC)-rHV}q>(
Fu=sCh77(jqr)k8FbAvh1-ouj^%=bCZ3MZn#0D8TiRpQ1KWR(klGVZQn9O+2zZ1G1Q1Ud`&cbN6CdT&=KT+D&t_~wQE@$Q5n{~(aN<!_$zL5%8=FlGbE-!55
t_1^S6dTZcohsLob)2#~5h;KiTJ(-_(6&7lT@0n#iW5&`#|d~ARg#gi3e4-C2Tk!>NmkJ_mOTW+AQaI?2J?BY*SjJW$P|!dw<wyfa92m^U-}jy7P?dF&=Y@b
(U~A`ro!zC*D$)$GT0*=lEjsB=_ta$8X_4DAhrYfHWBG^>z@{UNE~b81pDBt(J3y!!QEEn=-T1IRi>GImuGLyry&Pe_!~q9q4LBN9Hd_L85iL(k7j7^lW|D5
K%K`ni@w{Q2L6)}bKm%<bo)iv!MA4`Q(=V{(6~2yR#9~4(^!)*btxno{f@Cc+^Z?ZCKr@)DsAkBKl&0JR37ln#gFnM!Av(8QW`_tGClgZztVgx6FA;>@915w
`5P!dU7NL&Az)vQCn~K|Os&pc0p$Z|n2%w?q#>3kLUT(hlVAT@djLWZwE-ldi7&v%<q%f*#<gSGa}4EU$(YkX=VLth(v;N3(xfg#8|GH^SgU^b3e`ztYw?@`
hH{7JlQ>dd3F_<X6Vo=%P4JW*%zyig&cXrE^#q|WQ=eZFIefaBd)8DHal+`pDCUF@uTUoZGEdr@!uVGuxqje9E&r|_%6nV*2I?Dc8+Nh(NbY67re`lvcb$P`
t5{>djawVM_Ef88GX%Q=nq$c_0RYB`_WfISDa;!G&hzR>Uv6qz7!A4stKh#CexISdZS1f|j>;+Fdn@zhsS6?>;7e{gS1zLzLebQD4a|)EWL@UX{?Y+h?|&X>
J47#l(>S8ykhPKnL0WT~*4--uKhJ8-7S{P?(U|eb;Id}k$#^^+4dMFm&Ctf|aftvwmX6Bc2~8=jkdP`l9u5?+X5>iZvxhBtGhE=e|5R6U5{Cgz--}duKfZtm
QX`japBsJnOS;gRw7b4BYeK(4De0WMNn~v85?rKX1jBDFoZgenig?$$6^zFITH>&Q6aE{2-J=YyEihd#5Y3rw_rzIC6`#S+L5SG;vk`84K#V#?N42_=#C`@x
$NW3sEG>`;ZsG;8maE1hmSGLPpf!p(lejK`*+60pwaU-sf^3T8%~uWnK<-*EWkPfONmG%4*d@);eWLa99JN8jJN7im6PFu#9$&knI{%xMARmUKkmGwxoTT$s
s1BkbMYsHO_fv&>nqNsT;#ysYWRE1v;>CiTfBL#a`As`DIO9Ij@07*|Ay>8nV=2ToO&>o43U9`^jEaq3QrVKh*9(RyASy_ng9ycoG!5?27SHaBh@c?r<3?<(
jUG-(ij#Z5!3Kr_7AIa7a;I3{C1L6f2OB#7u1bN+M9XpBFaX`r03cQ4bz>l1{ahF+WdU57Gga^jivEGSVFM+)dE}Cv)x5u;*KhV{FY^G1N__u|X$=;t8(FJe
;zOtEKon~C9m5qJz6W$bfs)>R;iPq}@UWEcxH+ynH!I+pNEd}ht`RRD^FUttCYq4{^oC3Lc#C1qK11>gHbnhoWxirdaZ$*oKM6?mdgxZZ;+AxN##_?YDYc8S
c$;xuAbsuzIRNuYbK4kcQ(3z$e(mgMk1%CKHkL;LU+Bxzx1Yt^Z5RQEu>EL^y_?CJ+4U=lVEhwu?&BR{CqL-<@pwq$<N1VClrNUzJt#~4X4>~?3Ia<o(Urn<
S+RA$^28B2pjVK>gDeT^%xHd<2Y-UKj1<wm9^qbgNy0eNedbRjd(PA@tqi7Gdgznj6N5+0hov|+_72P6b`gnufNW1JP*;ACn%BMRuh3t*#bnsTtCL|AAS+;b
F{gK#z$(>ak&c%zTIU~r-*DBNSw)&gYwu&zntU%(ufT2^S-oljQkx>`N-(D3?sY|3D1$aJK!di-K6a|&a1pBfY=(zteMbNGF$c)W;x-}rEs-RFen^JtMeet4
lcojOrYTOhA;(9ng1=?pM)CHaepkx_lf86|!x859JprBhbyHPX=ylBf)5^+Q)jo9b<cCQ3Qa(kT;X(garXE_tzi`>caY<7HqXW2v&L|A3LAm9uN%S%gQ#jK@
viqvPSDuXhXXmLP2_jE1-5SmjXfl&sgXDIYNZ=w1(?l_HO=L)1AgVkF9uY4`z*R`_7_zXY;b4+pFEVP+5uNsO%1A$f;ZgGl8M?^;s8>@LPlauHCB;Y|40sPU
I?Z&vxNU7(>|MJwf1V+L`blL-(81wudW6)Mz_m_Bj3>&R<fe!d(bdTQRT5(~0ZXgzM>371rto!leKhwQ8^zX7_&j}LVh=Xd-wEg?LBy4)!A}tYE8>*}5q<MR
71OFC_mA)(B+G_=vlc{@d|&mN<<hL7Uy>%@;k(bwG>K~mv;d6R?-#^#ttiM&>qfa(UY8lB^>0SO0s-a@`a{MN7`Afo`jCbLUzEgrm0lJ)SP>_J(pAHvP5*&o
O)Qq>y}tW&=WPY7ef|1B8rKlzRn}&Df!05JoVkY4{NaQD=dCif`h%Jbsn0d<og8>%s;#b|^&yb*7jRp*5mZ095Un!P@On+ZK<TdtG1m49wFvMiHGXC+250s8
{%mJG8_F~T=U*0fsxmpw-32Q_q~?69tMTOqm*^5<yrF3AX{>{21v(>~g01)%%WJOwnZ~BeNg{%(?{BkN{DGs04&Nz+d$7<|d5CQN)L1Qm7_E$QEk3Ezvzw$W
P(;`s6lLs|mVRhV{RG1U;+O7CF6tPv-*r#|U!$OGOsxv{-A576{U`FfB-K<p+6z?Y#s+Q;j1_z<s~VbTz=VG>ak*o_xz{_5yqB1k4%i(gb}f7%L=%L!Z3Ksk
+GksI%*t`#;v^vP)W7R3G<s**7s$fSyn1oJPa1=&UZ7nsk*X(Q`lf(i*m1fCZPD=Y&8lK#*6dxP^oTFT?$<3{c}vJ2L+)m#9WwLGpBVng2VYhCB%#Y;nS>9t
QtS3EGNEgQE$X+32G8oTAHzBgc$0sDtY}bzOsw*2N@vp^5u+pse;Iz?qv{^LX?P?bJ7`+d!7(+KYaH7KePVux*-17Hn-qtoCQjWTTEmXhNkA0F=nI`_z~s=9
zN>b`D^giD-f?@`QbRXAOeK1a>I;y=K;t4JIel-xG6Nw0M1foe!~Wo`pATUcvDWvQj+kM{qh-f8BXYWM{u*@o<R6H<7nRwNO+xBduT>r+)-F^GB;}y_0CqfR
3XLea_EKEht7p0n_YDL19x^XG+pk{M*-imxeMB#?<)9b9=GNZ`@A~vW0LLrua~rlkbJ%wCWcG>*r}pqk5e}sQP<9Bn3EGA#jx}gtIYJUV<oF(ITk$x05j#@^
dida$gX$99wXUe|!%(M62dOJN^Ghq}s%1y1DD}_V3u-;I+)Y+9a;EgF;%b^iHF<N+$F~SK)qE-B&AwXjk`xeksHsrVYASMg6#;qLjN96FyMq!#t^9qa=aCkv
(S}aF7o_qCyZ9fE8yi`VQm>;PP~87PrflkCHIfvl^Y8VWTiT?*YWcrv$-jVOkZEQ`b4=DaDhoh?&ye;iNys?8L{G`Bz&&w7YQJHewGOtE%aVtgrAKdhA^LOC
1H}=RpPg~@FXT_v8|F;}X<^=rdYOBU&<)>c>o06O03BhWl)<~*Lcz``9IzPYt=bzhNquAYqv$c0@YI<kTMdnT0R|~h+Yu=JKhd~5b&vl@YY?fE&AyVeI^xZR
q>U*ezS+uleNeg219F=HfZS_%0$)CdAHOOL5$UuaN9y;=G8XdN&@0iAjDTvo>g-JR(0H~4o*psoalAGOR?Mmai5{gpC)4K6)|dqLf-RDK-?Au5D&5#lkoiLy
d-Ckq3B&~OfBG*p_G2WhLjob;Z4v+4`DBLhV{q)?N3SLCTchzXT~ew>=NozvsHo>D9(w+KfjHKN@RqWA7Wp+zG7M;r90qx_i_W^NH9fVY;@str0<bxPDmg%}
@``*wj#?2!C*iQEJil9E?1eU|Ha(G9faLtmTqbc!n$&X}O;XzcJ?ZTEKGo!jS^_-aOXkY3()hV@c$c+apW|@u@F86T5vj>OtAGDZohzcuDKFy0BYaIPPX%KP
2X^-{5p6S~^KwU!)R(c~!e*)xT=UQgPQb-YzDkWPiYK<&UByV3xJ{jkCB&x@`SKJ1oyU1!h$Y!>VEMyKJ5ttnV%1FWJ>4Ii2n;uME=Tw^Wbxx8sD^ECZJYmX
QX4#cP651BeWJJe+PB1b;vpf&HgUW|J4pGh{soV_tE<>EdxN8yV;7DBROVVbe7cB@KbXxj4J7s{M+`H8KfY>zYYi|`1QJ-LVdSnJ3s*J3KTmQUN9~w_8~Irx
^_Xqk)OJH;H%sIe%Ns;$>8QNTa?X71ef~osV^~FSUG=e<7;b!w4Gs%JMAdkZl}iQQ5J2AY%Ud+oje$Dj&>!~(H@A?MDoWFYgK4g|!}=00ji6~c#@@B;gQGYf
cz#S!r87g#U;yJO^=qMP`lR8$(+|Ykr_ggC)0xP|K4d;cl5FtG$wANIThg17-Dc_NyN*)#9pJDL6v%!e-L8`gU123ZP2Rz{XG$5J%Q7sBJBj5_Hhh?On7Nd)
+3h5)Lhl&-D``mDdrG0{H$XGooNn7$;f#6!)4e^Ja9zT-;IkW2SY}-M#Xf|GlE?#z=r;NK)UR_j<5~IDtB?ayJ$@tNea)s&u=@zxLi4||<0>C6_D#rib+C0=
DEfJcsF=BZHOe$nXBjW?F-<N*9$5qxpNn~pcyvxDwDs|(4Uf%(8J6%-)3gCy890f+YT#=nmyUfdV;v*8Ss-8bGpl;PWlV|pC1gYrpWXoNm#rrYqW*)}@mv{e
2ByA~RH8+7J9v!L#*l<J0E4fJS=afj#%^*ZJv2$DpSU@4dTxMjqY_N58rx)j9p6e)gJDbD8=;^fz^lA<mk!5wGnX=_W^?Uu5lzubCYaZ}F6|nkMPFMv&ut=N
B1gfEK=lSuejkVB45Dx-NaQZ)#5U<suprQE;+jGSO<c*C#Oh$mw;0xrX~PU4@phfLfMAvL+mK1ceZ>vGVSp0q!(f*Ev}GqxD<HcX%7ZCCVBkevp*G`jbL8rM
{B*fEy~(>1^Q4zP?$OANF6yPCTZcDhz+4_NyTGI{61-QrKnlqRrSB#Cotv+V4yI#XU95bA#!WSyK8Q{sQUyWmyhwh>%<<hAB_F@##I&?IeIA1ror!5L*r+wu
;#$i(ArvK>)r!YAfU-)jWgK$X9elY|Y!+QHZ5V~U+dxsjT}O#2{|;7HwqLJ0wO{2V42AuOrGH{9`|zWdS5t3r24ZaRLi$@uPe3<k@l4I}i<S$se8zw26RB$U
XamAH?E4Fq-%eH>2}eoc0=b!ZsPVhQ(_IVOM-}-%p#&pwY20n8H$j68MuY4(gPx+8ZdmNP6e~Gw4L-4}qgOC>yQqM(pR-uYu*vk>KOt6I76L<lhnWvxwsJ!x
%~~a0-h>3e26nZ_!7P%%iO{vlTF{BdRb$f^!E&;`<J5Xt89c8Psgg_7yLj`y;}j<%3HHKg6#bS0xCJb}V<$ObBrbg!E|rMS1d?Rc!^y!Wkrzb!Ol2x<doHe&
{#B-Gdo-|B(CkLcka^X0xQu0DniBHHp2)rF%-2f}J&~LGgq#CESP(IqT(K}jUOzFzV3&EWhXMw-PCh1;BMtx7OS`743cuO%gqsY<ay=4FN`x-SHUUOkPj`R=
)#w$Q?BgvLNHX-IU=G|K7u;FZ+lQZyW!0W^bimoPbq{nJJl{4<xX@P;xOTjJ4TnQw9aM#!`@x0Vy`y|EzS3r;yo5i1CmGTZCRKbtC74cSif-yxYFsWs79w47
XNl6g`Z&an5%}O~LdJBn=n{Aps0EvnNW&*iYdk87{i4#N&VpSjvYUJK4S%c_PCq}cFaF00;!!gmLGjOEM&w*yg$bmn0m!aJ_7lz@8jxD!s01_hvFys@riokB
+2I*7|KQ7sX2I_DHaO<CZ6XCV_!R@T`n*Nbw@3PG?EG_y5ZA5~MX#f)K9mv)c%9#_8v}j$_I?9j^ept|=s`cTU<8fJ3gx%K&9wN^!v$;|);H1l?olVoC@7n&
7@495>0B?mekDR0jw_jS&!-e*{W*2BjKgA9JDqu*BT(Ah#SHYlYBx7@h{EX=-2RP-*5;NLzBL`vd=R)ErhjFPe4`s%K7KlexTS}-%Q}K#{`d<WQYo7NQf(;x
ZAT>}F_;u{)WDj<M0!~UTfeDYpcl2BXkEZ=^vp+e1vJvLRZX;7<v>6Xd=3^5*kffenuv4Y@0Lts3R7`35~1=1$uRWFMB=%?w6{yV`?XC9!^9$mVm4IyYxNvJ
%AHQ*`j>~M(o3cB$lg$#@6!;s>KjWrz3#n5iYuTgP>u4gP6$~4?ZanYYgS1O&Mwn2>+5eaHH-Pc$INZ(oe6Ma#}#43Um*Cs>Ag6PqH_3fj~1vkD!>dWx9xlr
ig1ssTz%Y*Hp5^cNZY~*2EXS7h|T}@HwrObEtnG^q?zkoC(suzOb&|8!h{i;__rmOABfgE+LhD*@Mkm}ekr?i@-oFKjXw8SXvZF=hv}Nn93p<!_Rz3XT!J@B
u)%2q$y??!W|M51P;3}hc5R!~Oz0oi)${f5t=Gx-x;M8fhGl)<QVTm|1k;hkJ)c5lDo7l=R}5Hkv{$4lf(4Lt%t6L`MYsK%ZlyOBt-fdP$o~<3<ANF$cE0^h
;iQVRLg>d3fg9Q8($i+#$HR$Kx;np%$2!fgBP|%=0)ZmNcWz*GrjJv3S!wjX%An1tKYU6`23|{HmEDUE5(!g$4+Wltxuf5$hpe`yN98Q0J#c=9`*n)`lQ{I~
zS!SS=!5v@`RS2S`a^H!WmJQ!(^Pj^D(ZvsedxywR-^XTUx_m})95$MPUq+eIDaGn)h=!u(d{zS0=XuXMsRJ^BdnH69Y$`T!3OjN9(7UN1tXMsW@2?GwpLX`
PlM*P#J)LZVZh=T0Z!fZX${o)d~YR~TzZ&0pYVGjdIG%u*^X7GbIW3IvvY}IkMs$H_8+hj77f?ODg<OEikMm>H)^b49lH4-cp34|V|;;I+ZHlLVMUA`I0(PS
7Fk1Je!|BU39Sj16;GoI-q+Z*abJCSaEz;PmB^UTTuGQDD>~i$iy2w5nkepzoz#bC_>#H@Sz3`gC&lhCXg$31P#0)Y>+uT7vEe?mK9uyJM6XE{rKNJrj*H2N
aU&4^$OVW_z0m6Ty&^TSR^N?J3@!|A`h-FXR?<`&(+wBMroXtx3s(*Z0kvIwyBgsaDER*IQdGPXMAP+Z@XgEF(1kz%1ZsJtxp{3+P8?z5g@8rx_aib^V^z)&
A!IyK2dBh84JgHXQ}Gv}rzkpN%{<n&ukVUQ{O<x?w{w({&F6UDd`uph0OAu772Kp~+~JrHwaWe#q45|0h1GovrAh+<{3K8)WhDyD`~+LLfiNJ}(6I2n%YPrS
KHS!|Da{enSi*6UHjRC^=o1Xeuvwh2(Y3zvA<^$+TA7>J2+)C_1LiGl(Jg!Z=S3KuhXqK5KE5_BN9D-DXWul>(YTV$Vg@o^4aNUm9vBV@f!sjIxN4wdL9a_|
I85*N)I{dRcl{X&d4+?px2O+PS}5z2-ABOZ=S(Bz*DUAf7&Ro>Ire+NRs08T#^Xez*p=FYPmA)TaQ=!nrJc2Vk_@~-+QgN`kqtsui>1t+Vp~!i)?qQtaH%X2
F$C+d>W^E@p}y{VQG$FNeiA&@aX18l2=rqC6pHtgmk^m1G{$l-osXD-+wL{pOuj(*t0Fcbx;ddE4b8fU9I(R6EWO~H084O0CO|)jxuzK}{2P!2SbQI!zrEN+
dL4~a$F#(gLuVtA<&YQTWO=oUV_fh4Jk-k@LSqbnhOFHzQvv!E!Iy}vUy}z5^_5`1PWqw-hazL70*dFd8*!d2&cdv25*{0~?jwj6_DJ7ecTNKq@|9o`-E{r6
AQ%>Cf6)>abeuSA^4Hj`>Q3cphc+|^lZuMz@%p@bFl5i|v%AjOZ4*U&jQ0J$1zP-qaHxj=9BQyX2sL|ct0XAHGcD@Y*pw6agAL9x@@uq<3slalZSxATmY93@
#agrQT(4mN+=8Zb0?8=4?K%qN{%<U4he4rtBP<tH$E~VL%UQO}7%jZhlV@8BtRw=UC97u=Xx<qa5IMtL@b6o;+zS9Rzbg}bd0meyGZHQf1Ga|OW{&AI-r$BL
myZ_iT$%9^porZ=p`4z8tsAl-ZqlYljNjZYnsH&-rF=Z~o9Po)w>RKotlFuaBNU<LTJUhjY?{|UlCK2&JCN)dBjP8{y+;$ka`v39;t_(s|0ie@c&U`0UBoo_
2255VnU-Vqf&apk4f%H;*}^z#&A9QkOp}bLJ!&F}$9IJ`B`N}cz{3$zoXh|?-~9oux8AibWHw3Zrn%T$cL0-ilB}5oT^K+t;$bERKyj<?LPfyO1dn2<Bz-ub
7lqg|x;uNko7j3lt|%%!i%#1q<zZgzHM4#Ale)AAEL(%xr|fI3hW+Xruu#|9VQN%}$?CevSXBqzDff|?s*9^Lzso#f@tdiGS*RMv*fY?i2&kp&)&XF{kHA{S
?cV|&&v@RO@@wfO&3o~^Xu4S<K_rY4mT+w<@S~UJJ%^TdQkbGQ>8^D1%x#4L`_4}9=>|w_+J#5PtX^Hsm2wb0leOwtR`M2<hN`sg&pGpB2AWZZ>zNIsV&a&|
8lbWz^U0NXZMJc!gqjZZEBs(TACn}BrpfW>BqK1>i?~2XhJrLV!2r^&J0!qg0yM_dKcE^-G|vVY#1`^o)H20}{V-+_mY8Z?ZyIxTWU&o7po#@()F(9Am@36l
Fnxt3t%S{2v`9)mP-sO#X~huAE3F$fiKR6!sfGzAuu(BkfPQsAIm6Yw9$OVYsZ~=K#^lq0B@wLTZgalTMTe4EZ^fayF*^J?P1zINTj9|mIbz0)@`+_+ONo^9
6Prt!**7|;wpNJ$p{=|Z^?w*Ka{-W_H@s_Ix;5ywVN!Zju5w3<l?uJIm(%!OZ&fMN?%#=vTJw@uD*M)rqncP@eM64`>8*r)7q#(a$SqN#>0ASwZwl4p0k9h4
=Wu~0S6DplrsL6qD&Y$}{ywNN<3+_squEh94<D6@vm`Oy)w-jk9gVMPVakTYIliFfW<d*a&1SwNjf`d^5N%BUWDMHoaDR!RLWDj6WTNHPuA^^PC)bX2(JY)h
o$uS-*>AzSRi}r&O3G4VFid>jLCXb&2nQIskHe!-4ck-lQ?B4Xuyzr036eARUeOC&<8wzYPVq?_V<}2=bgv)cYDZ30O@=HNqYA{1yLzIYC!j%RW^zyNfm-6R
M+5$MqnVkFtgsCXA}eSlI<Sf{@~$^t`5Cdd3${BLD8sKYmP!}?H&hPVC9<7L?s%<SF%z>7%7m7X*#rwCp6m#_)4`~3CrM5CW954?*iGPOq@&T5qPOy>{Ut$%
z`cZ^@QU9OaTTv`(6)bo9uLLWy0g?vnMPJ##VtS6+zymq8ud~u0#{;w?hsu#yj0MA)FY!UeF7l^R^F<rSeky>vGSremz1M|v|uUNiaNHpTmhbev3CL^K-M9-
{7J5Y6jwIcuu5l&$$zP23=UPtwmpx%&iocw<T?!fJ~>vPKsR?L&sC`?g#qPu5^GO*j&LC>gZbKu>^@@-h7Eecj6bK>ldEcG>B^v^v&B})LuXk!+IA~?)OP_&
*w}eIQvqUQDzF=DK#9r6>;W+q`Sg1U#7u&7vrF*<yc1JPC^g1`AY{!uw+nG=qvY^y=XEMRA95gn5YGFz+896m@RTi)d(l|SwmGNwb10_7ntcl)uC7S95Q5c(
nb0js#%;Qc_5FCwE&>ZGq8?OuLh9AS*JY84{^tcvyo}Rz36gyPiM8@t=yu1=FSoP61YCt9VMbpKk`IEou$;FFpXOr|gTInBU=Dy}DU^Qiwg>6Sd0{>!qP6R+
xFtg|Gi$5uDI;tYdTLU;7gN}A2IC)_{7_epP1Z|p1r0P@5Z@^#7v21k&C$a=p74QW<b;`FoUMxAVTSpMEe3A}4(}=<kAITUO^;`Na>C^Z^+Tp{9C=)~$p3t%
L~>IQf-Zy)C)|6WB?prPcUmFVOn|eLp7mpq7+0Ub*m7PE+P9ndNS>kvp=qF`!LRH`;C1vPV3g7WqaMFNzHtlTLM#bsfoN+5w^r1TrhbEPaD!D8jYlivE3Tx`
je)Bhm8wP3Bu@JO{?qtkXJH_p$DG21W(rXpQrambJM@eRmJM~>OKx(++S=MV)&Lu0V(pL(gBzqpOO>q{oAuWKg#-E)I6Ddyim-M<o9wGz2XJ%R)U($o+FV}+
qr`&|&uXjGh``C+cikefxerOkl#v+OQyXu#d!EP&f8L9C!Ncb!=vcfPx{sD2612f(3+`$07zqR}re<>2o~WBE^2W;<9C?sS9@{KSDMW|h`6L=y214&m6SP+2
)?%1Pe~!q9NHyT%?O`UY_USUu$)7y2!-N7t3!pydo_4lO+{aO7&*|+OcE|sC7dB;!NBS{J^K)%b`>Nm{gQHmBYR35nY+={3srF+9)Xb-ISMT~b!-IXpG7%`D
ZEh8@ZuPH2(&)BsFcR&ROXP2PF{3@ew4Sf#(0G)V?7xQccMR>C7vXPAS6b}1Lqi)r^k!8OF&x*KVoW0MqA!6|!q4s{e}mkgczL6m6j0l~o0>NJKQ0X)oC%*)
KVCS|l6OZ5En>}Z-bRUN@V9i!kwD~mE=Sl2c=dhhLoGe~?j(5xA~3(B*mp=sQe8_u%_5*#ktwzQb;tlk@}eJT<F!Q+G9}?A?6JvzXw2I55~}g{{BSs4=DTfd
22@;~h+N>Bp>x+PJYy`>{03VZC&=+&ZdG;7i+^>2wkTC2T3l`i(_{nC0<c}I>oj1ElN=H>he0Mq9uKDGK06wiz(zndTm|GqpTQ@WjM0%Mec4PkxAFA$UtOXb
-T)A1YzqkSNv|834pfj06~NVDyE+c5VuECrc-?(>@Y$fj6r~%t!rbx8)wE8Tmv_O@oZiSyo-DuR>YmDN%i8C8e0j@8UE6^v>_bmXP;8&H3$#66-z)Ao&AK^D
|4EaWnf#}tN+p7jp2rJ+!RXEczBm_sMI*C9*tSME(nqMZIPTW5yY`}@GcqtSNFW%kx>Y@Ejk9C^JbQ16PrM0+ABkrcr=)-&@yhiqP<H-AJJ5ZJ=(R_M4bmiw
2atYsRup9agwxMm3z~7leP&;JbT$uu?*G6}tzW=ri6Z#0rINiK5ZAk3pfY4RK-v3!I;NZnC+TEuH^<G~2%bn7{+A6`tJvRJRAZM=jxDD(G%ni0)0S_W&#fku
Ie<pMH{X7lF+FnlMnv58dV9Xs{e6BgzWZFs-m>!T%@u=RcRVQ6ttw>``AAnl;tYP2TyO$T2PHz}JhWQm_Mw<{JtP0)n;>8Kec4%8J#)xVrxi8_LQ!PvKa1V*
GDmoZm$FJC1GqIvc$+z@w{e;=kmw+$AwJ$IS^YB$;O9B|J3@xY36iXyxo|8Tppp$1Rq;f4$Cz_wttDYc{ZMi=6A@9`^o^reb~B_O5e=jpN~t|sAe2>m<hi<E
tt$!AsD^uw3?jep4(kl9zvZ=sNtqp(Cn0+2%ft<_?1DYBhgKn)NE02Wus&tCbC+d0-So;mOVI4MyV(zuDTX#(dFwqKp2BQ397biRM!l`%8}7z`CU!VCrn~A$
);2ch_wi*;KLDuip#-VsgyX@tu4<SvUJ3c7W^Xhxu6#Fp_}SQK411Q<H`403MJxjwD-s^ThuUld=nuW1b&8aRtAO$rS1nnFzfkGifE{5#sDKx6%Sf}-T?6la
Xt5rG%6=hOhQ2)Uzmh+8_?RgX%3%~!82OBye8Tua^!UQ%Q7Xhxxt0dZ!Ux3#l3*l%OyM{4pdBVrs!%Klp0uufSMlF^9A7a+f4Smjtm9%sizP!@8cYQVf{OTC
LX`2eT@y8=t9ee~v5$dF<fw>*$WTP8N5Z}u*}z+(j8;CV*<!rYyR(UvS~*1za_|2RZ>Y<VTA)ZkbS&^b`g-L)WW$^XL^sjOfU*2Qz@O2w?tVE1P)M2Gv>9L2
YJb}i?(RPc$Ae6KW^HUicne-`05p=o{$Bwyo2c3%a69y875#V>4FPy}b-T638X5E&V$l4cl{p5;NrVZPx_No6&id8JZ_DRmpemDB7i~OGQs4U2OR!i%vnx|)
=+W*<u!Wi5PY*wznZIC~OEttqfNLmobr!`4gc{exM0k#c=&EX;nA-Zlb-UBA2AF+n%PE)OvkGsR2jggc%`6s3!2{=0?S}?p-I*wdr|hiq+slY2Os=30b0r1I
_YUak6nu@B#@WUgw$b(wyLPbfxH5GD>BVyB(iS!VAbwq&BKNj&s_3dD5xU%ixwEu|5vD;{YGfmfC=s>8`4YSIg<^`S5w~D7u}CZ6Hd3J}(Bz1(ScJ05JQDR6
PZEaR+*5i~G{U?n{u|EkEb_S-K`?<CHzaT`3!ujj_ga=SgW8V}j~fVm%Ah>AKE0$hdc+At3ylOw2GXDwp+;D)*WM2E3ip+^OvPoiDeKO(3Q?5tQq}b9UAs@F
yrKn-2oTRlmn(o8<<o|HTET1G0Sdpjxg_4`F_dxsk{W`=#@u%-->A_>b4=!IV&96SzYUBE%X;cf%o`f)k{>|L?+HPV>NF>KS5s*K`i&-!z(1bvNO#VmQd}qr
2D6vn6+73RQqGPEMEDygv2;-8-a|uAzU3xM$Hz+O<8^$Y5r%6f-Pyc&3G>4Jjq^ZShQ$v_4{?Ajhtx5qhGquNqJXtt!vTQ-f3@cMp$KzJjw({Q(!0ban{I}c
247{)A*AiqsR5zGsY4*6E8AF5`IJtFb92CIebJmdst?T+XUe7wsJv>dr+X!nSAINOwN#KLXFnEFi{NYB5rwh>NOmtQ(@Ck6v7fV7OUXaa>M?<XSwIl!_B8Z>
RJT!g8~eJ1di`1RT*tL1VQ1}^SV@hK>4fP&z=}LG?9n)8RVzeei+hQPDXUGfU+Vc!FE6<z8w?gjhS{GIyCARVidV^)g2Jv(PuD=kVaTAFY9EM&e<GkJde0c{
lE}H7uG{s$CrGo@blPz7H-ki+`7yda`}{!2jHob#C@rWLv?lYETsyCcpVc!nVR+$xxYNq&Mw`@d*T%8Lp#5MUb&w_)^(d?~JOXZYjWZpk---7}E6LTzX&~5y
lwA+#r688gCDb2x9w#W7ri*a*o@ahB3HG`QUjH(>Zy+=%oSK)l9E|X<pUPF%M}|{Jc~_t3*n<U_VejLybB?&Ie~?p+*Tl0QV8#%!(dYE`Wo?mU<am3OKnD(r
TNa7?1S7!h)z>BVYE$0DS{FL+nbene5#i4?tWDoLyZv%seIEG}BA&)PuF3{uEww~|u7Vh8$yU550i^rSV0QemW`N)UA!fR=TWbb;JG8N<y@2w(oR&sCs89k4
>RfflbnZLoR$>;kG4kD<ztA?gP)aCIHUZ`de;nw<)id!3^=cdjtWpET3BQ%%x{3mHOkzC5QsV`oj#5LipgW<X45)L1toUd=6@QbVQ&8`w<Bd2~|A{AO7I-)x
Len0nb0ZRQS<raJ`o_#Af$bSW2NrNX!e{W*=o)8w;W_G`9(9Ae!j=4;m(>)({`IX48JRU9MpVURS`PZKaygjNSHnD>*T!}1kix!wODt0g5x2;3Rp>cn50nAR
Era)4{5N>8Bk0~8Pl~2#SX(gE&}&yeY)n$t-_x=@vMOmIAVB&O@)8$#0&yWB3Mw4Tn{xEyALuAF?|LYvvo;5sfHZI>GiUNFYxjY_$*Qe3**{eo?gIyfTO~$(
L=c{h9lxB27vWMM-J#Gw0|x?AmjyltL`N5H#b4ns%~MvFXw1-f<>;eg@ZtVv!cF?)q+;TXbC^XbyVlz}0PBO1Q*~DtBOz>`Yegcb+>B)=5}hh<nF`^sF*e$i
8SKfiU~FL!5;?ux0;r8)sz|3HKet!%{D_In);TTfR|cIx^^RWm*MtMJTGCH#D6EQ)89wJA3rf@<<Z)h53dJ=}$#G}!6{Jy&v#R1>@pdvwlF6Y4$hC2In7q(X
jOAgK2nq9zXR8L<c6?XuvWYQ?-agO??$fNHJWCC+mPFRV34*{sFF$gB@}bU{{@PUojD;rP$Ua6AxnaL|=x{ZpXvykNHdZLW){W$!T3FS`AT47DIl-MW`b<$F
MVh8c*BoqHSEnsC7Y~UiVVk<)9_p5C1!0F<N?(n+wN9nSoV6Wy>J&k=oGiyo_Nrc&lvsNN>bLf@$Kz>;gZO+#f?-7dKfJD9keFlVWB`w20FFr(m7L62J1OXg
bzh6Y9rto3cxP@vm36yeb=U`67J^UC$9%Gj=lz*DDk?p1&D^ybvkUuLG2f-A7tNz=(`Hu<sRPV?q-m)?3Q5pIYYbi43N{bgrTbu4xR(Q2kPE<K0qA4<F6$QQ
9UebyjKpj>>4GGvg8`}0X-2la6_Z4Tw~Q1h`4({&+5G?YQZ}9!3gcu~mA*IIPJ^Rbmwo5;QYE}jR}&1vb!5P!K1t%|iK!w)YPJPr<1bx#ks|vqf(V3rkvpgo
!NFf~`Q^-O3l`>R_G_t7cvd1t<Xxg^iutv3p+Zo1vRhbtZ8cP=bFeD*f=u`s&En5|Ih&v0nCu}C@~!30yDar$L`LF+2=b}7pC^bwx38k9pT_YxRJXVY%Kl6m
_B-Ba@DcE8hi!6ADHZ!GSJpjOvCkdYuR58%zNa>`ssqUsI*KSDszV9VZDE4Y#>lUWdfnt=zu4XP=+P@ekKDDgjG=w->T0cP4<fT&qMK(8+yA|q7G=~9h@l3G
T^Ax0>h6&3<ETdKs-dgaL2FJ35!+2=;HA?q(|9oA-vpW9jR%~&rHA}DxK;3v+C06V8T`QUX)uJHpE6JIjA)|n<|Q9BD&r|QiTtEhkDKw|;@py-&rq>r%jVf-
KFSdTE=Ag;%Pm*(%4?N!LiSHe3~WivZId|sLZka&xMJGbL@Zw$(1_3Vt|JbY1rCDY$mG4m^lx-&$qz4ytP4Fzw=W7*x;JqCNruyU^2QCsgMqrx7|6z+I^%Rn
d2Z2@NWYg<Pc!Ubwnd;Lo~9O$VSxz*)?JBuz)~e;G7BC<7tx)1tz5Rnab`|l=HEvstt;=1u8e~34ZXC;^7i%25i5~KZA}cxP7CmD{zSW6QIDu^>AF;J*+%rV
94|1SOPelRN~Gg-9!NzH+wtY$!V;G-CNjwGf51*0AkFgOqm(ZPC@^MN<9%70^^lI3v>1eXQVp{16-m5sCw2zO3Ge6YIub)HuYTZi=L4w)tTa9GP%J%TF?7nf
9VJz%4tq!ciu4E@g)D|eYhUgA7!4kcOn%krmmEEdekOMLgQGDOHX<Q5DXtRthK-jBp%s!P3uc|5>Pj-RIklb<V@p`nXYo#)JDJ)^t8bW^4LfIL=JsRbVGRng
br}xnlnnH9_J7#{p$%*7)H12WNAze!64Uq|DmYc&t}=m9i{r$f(7l4=j*Y~G`0f-YCp&4BnrAhKX4oKqgd&5_u`X_!mh%yNSgFOX;M2GGH*?Vw$C1B}mc>la
BSP2^^R@bLKgiQ1*7EyvZzhG`&`-4zvA+h-rR3HIcFe15_0_(AbzC<1B;;HAdQQ@@eE>-vJ2!2T#0V>f<z~eFh~vdDMJ=`6N|$d$cETToGv2XiBJ_8X+<%hO
!o##7t{cSJZdE<6fpi0X+DM&h5DUbJ23{nMCO#3kAhZNRcZ~!}D$jr`-tlvf?AfBr5enZjD7@k2Sm<8<Y8qlvm&UmdYk>VZ`8(_2if+@l#SSD=(>-St^30lH
wUzpQ-W5ios(_D{i>DX<GY*tWh3*lHZQa{2z~cbIpU5-D=I|~53WNrQDkR3pF|*EE1n`=5pa=5&J2}2cX!#aoNKA3zODrj>W@S`-L%`4c{3gmVZA$kmN790+
>H$Bs|LJTxwY$M8_M#zEa1M9)V_#vAF@Ed-2XISFOpN1axo%YX5iiXzecm-`#QTYu-&0sNvpr<XAwjY+krq-$Z+eU4t4sNxY_9e@jKXi}+?v#FXTpWb0{C|D
LiH(KqM_0J>uxt;U#b3R=t@BVtLfow!U_9QG20c(DC|c33!g#6#$RN~&Qiou<g!_k=jb{Vd(Kjfl{wZN4G*9O2Z`%cSx>!eqA8qv3qOZ+D}rydhlgb;4vvY;
J#ILHQ?t-jwb$AZo%H9`+Y9OYNXc@$Jh8{!Q~&y?U{DY*>9}SWV$jKY5o4Fczg<?C);9hmfHBxZBD>*ERa6eL5pX)Cd`uuK?wQR65bH{7J|Cs2V~zI`a(w2I
L3}l1#iCO%VSj_i1x69lpo?)_t&cG{bMRLDA<1z9%Tj}bzXJwURduJx?ArXa6dvMX7BJ!T)@28`N5Y~JiU0vy{0^IHs4WNUdabtCWJ^RTBwbK2%WwOGt&H2-
^oNyLO%9v#sK(uv=N*|U37%NW2v_ubim>fL^|x2ta;TdUyKp0;AXuCQFmic?%!!eH600gok*55!KsmOJVs2UYt)uG$_ulC2SZx_C*^(F@;iDDED20q^Whn~P
HPb)}4iH6r6nJC*f(HtPI$!;ST!%bLBKqCqw{lB}bE#f0aOe;WSv6uc3dIW{zhj6E>qCMa4rC9wD-aOjJ(&EbK8g<TRC3+Tf%UfS?$|>V*)Ilk{q)8!*6>){
%Luj$ONq;6w&pilYz9Fu9Q`OqRG&w~yInKSc_7k+zaNLWQ*}-UgV7yyHh;k@zEZ{G){p=Xyf4(3^5ZuhXKpTjAM9CuFsI<Im`=k<vp65%<|P?KFx;!<=d3fW
PV>{;&OBe|<6-#%CVun#XLl|~N4KlZmmIpjlfGKntzM{4Z$`i2pjW*|E>Oyvgad@8+;TNnKhB$*PwrGN=hy6yBJxQJu}Lp_z-hCj(aaVj!OTQ^Ci;wxZ1y+q
FizmW^PLJf`FM!jVgnz{$PrtJtt-*BDupL42zk}MWNhIE*(nJKzc@jgHX+gbTms>3q$kC;-Q5Gux8cB-?rK@Vg%;J&k!BhGdhaM+YRYv<2N0$2c<51GoSpVe
i|w3JazcrdIc>OrMX1J9iAo7;&wjC$zvI;#yJ`dE=&9{<eYD<rcv51jN$GTXbKG7uP~;mp)k~}x(m*~kA9L3T8d|3o9=)7wrQ8?QUMNCp^dkSo2&5tBAB#u+
c7c~gjUR}ai?ON2s&K<4cS|X5g6MD7EfGgrWmTm*wmjN&sSF=<!u2I4DXtr_fSv51m;9+R9Hc96GjKY!yU03mkmVx4#;t`Ws7$yT()<vloguolQg2Z75}ixT
e?;wv!YCFV4l&RG&11kk>ZxbJ#U$SAjc_>klfEH|;U_EOx1?$1oz!6L51@LL+B7!^ZbR8F)#lXekOob<4<F}vtZ!D?-))h~L>}^imwGaI?~h*&+@W8ujPD9%
Mi(DtU@c)nqLl#{;*;U|Jw4CgVWxXz<4xzdLtuQ@sf|-6?L_CpoPGKE5LA%SVKdRm6Jc>ooY3F+Uc%irX1MOhBH4N>ie~1JYDFl!9cvTF$_D|iR}}0J`!U%u
?{Uel&VNh^f?3usSx?lK4?nua?1a|2KC!FQl{uvx_llP`l<YR;6_70?8^zJ+izOsc^x}*NgbH0|W!fLDAix@=mHZjNEHuJsB>Zx2o$lb&U*1B2dp23ikpkpO
`|G*LB0DhKw7NNDEV6wV@3)ZvZPRC$Vq66hymuMP%(+}@WuiZw0iwXpmlBOl>UKI(I=~SUM72`8)=%(^Z}q5qdEaX8A5`@VP-!J5Z3}nt?noD)H_y)76tx$;
08Zg^!mf7(2Inruk-&ksSJON~Gp9V%G2CCH*v?f`mV*{ZM1$vb_f2flHu7w21DY6{bJOO95D>E(c6w$5<C&|+3-g_92D;DQSUd!kqeuJK;#pU$gvaAE+Wo2@
Z1?ByUFy+{J_}+hAX*MnKfqOsRc5rV_`+HliIP0PdLuyVq$f>s&3Q-uN}J3hbuE;JragpK{4MoyaR9)`JN^h@N9v{{-|eU#v#BL;(lhOn^$|)TTfcgQ8gw`T
wYbt>!4ZP|;^&4{Kx4d2%{>A_5HP?M(nkO-{jrmy%9O8{t9?5FM;UQUjfw4g&Z|d=&miAAT?8xukmBSmVt47;=cURJ`OwRWfO43$9G;mD3TALLCYpx^r~qB4
ETKf*rUasWAA2H!%hnv3^(<nMnWBAa0VpEj4l4UGSVwbvD#@$p6Z4j_p>81zTfN%#H%C|2^6d5+cAyr0@4Kw&j~5n#2{y_oM$v_-A}im&!u@#_IQWmRNAD{%
uUxgZNo(Gm1-smQUMDsWa>UA$%iL0uJ!&b_wC@*mE0J&;^B{_!!&a~U^+D*!3P!OF+pIjWWWQ)6n^Twzf5&bLMVGbJ=D}LhtR<9WMVVR5d;b_@xodI;Vi5js
ux>du{b^f}T})oP&6W<%I_RdgVR%lwMd(B_wuDD}T*pT80?}aV+)jVX0hVt81NUC&XDJ|)D0sF+!4ZjSJ$6FRfni$Ti=uvd_mssWN7G?j6810VRsW=&pasf)
Ja&JI8dAEbl$>AZfihlaawm0|TQy20T+%Noylq_Ty}DsfIn=Sx$vYCIS<t$&yoDRd`v-+A;c^#zE1HFc51b>|i5M4~R3ez%PDaY|h6F&o%%UunaFUE6xX19#
th=-^s^C3lvIJJWX#(QXQ4D*&k_njJ%f_=?B|dQ`ZSspJy7b`{)a|Mdmsf6?m02<^wH;qSI%5QRjVw$>5lxD5*XMtko~6t7kWE&;1MUErVvtD*<9BKUhC7vB
hlRyh{L<{5#ylcBpC6%$W;qsSKTME0XQL1Y-`CL=cAC>MdXj89w{}9ecFItO1YM4q34Q(Rf?4X6u-lVL&A8Ar3G-={cS7aehxpjf97KwwL>$I`{xXp1u-5+M
%@WyI7*%$p9O)G0^tH<}TX+U>;(&(>p55Dp^yGP`)m~;nNs950;TnecsJ{P*rN$R+8UX}&G@^ZjGm$+hurE07b-h1W0fcd&j+HKZyc3Q&6p}aZU6$3_puY*|
f+Rnbiqhf~02jCNQYhwu?YT)~LrDlvTwi&XZJ~7QImeBCCBrWULEI1Q!VoCJc`Hxx_G-r%qd!CQ#4oA}XdzQ`*3AtSr0}+8Y=)t0=wwxR_`8O+Bs22Jp&HZE
iLoRHnP{ek#SFX2+3J`2z^C1}YsAA&WwgE1F4dDz0dY;<z<lEHms0Dl)MG0khzwDaqA3jy%LUrOl&lTreZ{bdBVzXg9?X^r0OgT?FMxm20WjWJAKYlqbvf;i
ZYUxCZesfgr$@6?`?F<V8?XfLkG%KBI<?`Bb#4Ic{rO+*hg*=g{f>4kohl=tQ$}?27T^zSJ!Lz6y(HxP$IMhH(f7(eil8fsnCF1(d=jOWCpjZf&!|@k57IF`
v<~h5`xbs%4TU0XwT8>2P&95$pJ0>-GwmQO&gkmaUo<A>V(*i9m6X~TTRI)~FMzT^ZWF0gJ4BAbcS(agy^@Nr79V_}{+r-JU1af;<Pu#s>w0<-(f68HDeq|b
4)g+(_hQ$?ZP}cCm~H@-`)OX$Ym7u&nN`0GB4a`&Bvit$4}M#*0Gt)Ubv%UlFGAy&xkX^I!?%8Fm`_N;q`|wf2TCp}Z0<cjOv0*Dk4WQ9)ntRDz$K&az&dqX
n&j}S&jb{U^TjLI3U<MhM`CZCM4yt+9fP7AYp74;Qa&@8+}2SU#QKa5#4tqZzT@j0f6V~5>$)VMN30~gja;u>jq@@?t6X012E#j;xrtyaMv-yKO=O!tl6ECN
9f^Wd+ykLM4%UC(D47?u3!(MI5_0hYZ7R0#>=`1wu`x(!g+NdKVi$wtNz+7%YKDE$m?e{LY&jZ2J0z(?0K6-%7iU5rU+^rY=;i*0*1+8m;iFk+_Ti!vn}75@
vxVY7!gW8_#THjekQ{dh6zWBsCqne_-MjSwDRL@mOVTlPx|0TSdrPfa5=z=8zwBe{tz@r8dfhiLYOwjW;>io;ry8yxuV@u?M)3U-!BVp5vwP@WPrSK|-(-xw
HvXU#WUCAgWYYhL`+bZo2R`K;nMv^S2-KEUops5f77jkTe5gRUixX!^=_*!^UpU=3<EZx_j2cM341}-_h%`Q@8E(Qu?d1`o*#PdW%|Guzc@gI1#(z78C?+}0
s&p*Na*xW^-GUlF2ic`^EdKC85!zf%pGxjZ<0?0s>nS7&1GlL5C+@hbA0P&oUr`PeokwDM9k1jR>K;L9z*PY7Du2>Y!Sdf(2%;5~ec>c0F9|QZ5s`JNEyGfo
(gp!F3|_P&F52Kt9j>J5B!OYbsgX=x?txpIs`x|h2XH2fyUnI~5|Lg$H^E7lUw>^HZ{PXWg<0;W!=n3DBl!r9_*05ev}?Y}j9vgfq8*VVg@E|!88TIThb={D
ciV%lZ+gg(tPuGY&n~;3$TqD_Kx3K~c~zHrm|fdVqlraEXIt3}KScA05OQN9M%h+*AL1xHJ$(a}IX*J@NKCr&U?MSZ#klTF1QNcxb!4VaRn(q7usM~XrMz`6
yIB+yszdY2Vf}&3z}F(%mb<a7gKE~VSFL)#Jzv`@zabzk2JRSFJx{kxOx=q9dD1!6n{3e*b#lHnRmt$VYH&T|^f1v7>v~GQ9iA|Ep{RW*$;HJTXBK<0Zk5C|
w^uYwnvr90XY)^2HY;FzdQ1++dE5Ru{CXHUhc1_Ygud_XvHf+QHhES}88Zuv(qDMx?6HjaXGwN12!beC*Dvkl9Z0DH%0_m8dSNb)|F46puNL|IMcqT$p?p79
zNr`Oc=47w<m*C&^TBTy{z{6?^3$4~_HDh2?BIgHz<SQ#I*W#|IgOkgU&wQeS+D(gOdR%l7rF%d;R66`;ITA*i|z+IwxWt*9fr^tV$<59EAqjRO0BCX>o(v=
KBD(b3q%3vtOVcV<wl3P-*H+FDd_{SeInCe=Mg_H`<0P8=vOO!MX|sQbow^u3+#e|)lXY=!}pVgE%nW-wY4i9q>+Onlg4#;WHKrM29Cx-n9$~wu^`?2J#uhi
QAISRR)8eL>T4C1Pf`)QQkBrCo9Z>8J^~j<R!r9E7+yFM5=5>EgF;i+iSVtV=Qy1<JR#SZ<lGNN2OLz9Sz!VHr)2fd)8gjPt9eT?ceqPR0sU~Li`H%VKJMM!
%hgr4UvSbxxG^YLYvIUlaAmr@Ef7Hn?-cv9)dkp35^dbH^V`>iOA0ARk3-L%dSS?8nb|Sk6m<WEHz#0}#Uk+#vXs2UKyyQ%K7}RHHS)lO(sbLn%!~9H%gaiP
Cu)Vk+@80bu>PR^QEW~9->&N#41p;r0~nFYz9U#?ZsaVjayPM(EGa8dgRqu0qG%Ro$`QB96QoGI58mE|uP(m}nj`n1nT)lar87H-0`*L8!4WH_T|3~Kthbwo
$D#5TcD$=r7n8Jaz8E0JM-EL1{D9T6U8ygqx<}W}zM<Sa&)Ba_*}~rf`Ot(3Hli1~W72QUVTWrLJgDRrwFeM%2Iq@>oJ)s-il>|ed50fL2GpeBKgAiZx(jb5
9x1ie$c)K(h^6M*;_R!jmhgAhAgtBJtG*(!!r&E|ZLgGlsIqd+ie`r%Y97x%WC9c8Gu!0`X3<~sfA({N#OtU<Zx)av9Fjb^+EoGRZ(T4xrK^A0E!iVF^QJn}
Uzs3Zr{DGb7p1f|D^|lJVH@?hDbn@$k=Vs|H7kcVGgm;PgOph@O8qB$msdJ3Tsv%F2$=NUCc4<>cI=QxGSJFV{zX3{jGo==4Pwx-4G*sHaX($#Oax^5q@;T?
r5dJ}f+Wb(5CuqlZk~mJrfCvM=qGls3qW@9Jp8|5_z`OTyc`k#N_r!4?YPuGnj}o`z@4L|RoiEVHp*Pjc<BF@j<dbz=vlaNC%Lc3XG9CY8*%@xHbTsy?Y4^Y
!yc(8mlK2nf1NtLsP_u;1lypa(&DK)X(yX@R^(W_jD;(6AJ?Ks*P#<d3ltNb7%B4il92+hH4pSmL<iaR;{q)kV7so-Dr&#Hohi4calDb;T!KsCm}$yAbfUtW
;Hbi28LZVyRaZESh(sRB&vq_qTB1(5snVLv44(5(9e|8!(fKaee{v%<e;84prHi$xacAtP49Etd=J!yJ237h=zm~(IwZIJ36n26MopoTHvg1GQ)y;s~1ZRsP
nMV{5@Yjs7{SEM_i98_HJ{6I1537qVbN=m~h1<~g5)hp*R4YmDy4Ybe_DbOMCu==+hXF|YCK(K=%H?-?#205F-yqElHX}Ylr6cz^+qHv^4D92nT|%CDWx9mI
7DLJ$X_OMgbdJQqX6D{M<#ZC8uIj8&+Zom04K{?5(F{12EF9)9;cqw_oq}`N$lftMXN`jtGqSqtP0xxEUfk2_3@mtW#CLUrIxvTB5^cj$(-!8TP&UsyUG}^>
YWK7=XGIE}s_H8`a7tk}#~@J+UE8P`R^nX5G}v&<So!4;pj5G8d`_!BpFiW#L$8J?m))fsO?94yPDb=>wP(9m=AA&f-QEQ4+H@)t%O_9O{`NC%*t<Q;ICaF;
rP>93sE`e3M1@G?EI}orVn^%w%QT7#=R>!sUab?P>XRTQ9}~G;W~|r8mq3{y_kYIfIL1Y!v2^alDmS^)nJfN5NQ`MS4<#OnOv_Vms8D_9!%F@8Vi#+g@RQi7
ZX@M7b=Y@DQqy+#x!l)IA#VnLi=7!hk7OFf4Qo3@wOX(%O@$xxbgkX$F3o9L_rOEqpn^Tp>DfY*@aI^{V@L3|CN_@JngqKdX%P!B`M(wBv*1{6VQ2tqu#;>|
J+yJ=Pa^4l)arVc2L__nQt0>&os%J2K3W`?N>PP2lU!QqQ}E7wlY>YO9<*-_mb!}C+#e(Mx^r`7yZAPfKN4t?n!5J;>B~RKCx~$X6Ozd?thfLAoL!mpdh9^U
1&z&q>lcpp?b6Ou89vG`2nMsI`}FyAO$TEl@>(H#_Ualq|NaWu_LPEf{qJ%%3ll%+(SBqkb6<F+rZk5NQ2c`jJpF~m9XG{d3}=LQe7iMH<GZOl<m8=uJktMc
jtcurZ~=SSawR@}@EM^{KtS;0`N0)xlg~g9!(u2$yTHyHVC~?il_)PI)uAfqMCc)BEy=XO?hl2@)?DYpQpc#VuKf|T#5Gy@8G!gBlzx}V7%uygLcDJ%{~ZXu
Clzlmm%&Muykj9Y9e8u}B}Q_&k4`AR4@lQjRtAS%_-<qFv|739(f2~`#F+$~OiVeu)~IbFVYD3?oBaJ3#%J34fHLuBFZ$W#&*E1VDq$0w9`qNUEx@EKa2V92
gme1Jn_e-EJy_?KfKW@O49zypk0dS|xD{um<Z6W<h?TdFHAa0F0PY3gh#g0Rbj{&Hb}i_XFx={{^2ug+z=CtuKL_J4uI^$Ai&z=Q=P{1=CugiZ59w^(paK3N
5WY-n#2NZG*f!Xs!>m$VUJpc$-)A-5=i3@A7^HA9F5$3|^u<Yts^sZqn@zutsKpV%VA#6vt%W9GBf#=6u7{I`Xi=b42$#tkg7sCU#J;gW`DYfo3Q0bFLb_cw
TK2>70ASAz%X~l?2)qA~*-mL2F%WAfnjrE7s7tobSQVJJbJ4c}AJ1ue3~P1nRg)O|?Eos!_{$7XK#>hCrHGW3hBJSPO)u>Di;2pgf!3+6sC~{dyK%a}A@qf-
P$>{t?Hm(xVHZSwHwJ$CrvC?QcqS<8@YvH{Py}15hd3HoXw;W#z7(5-NuxpgDKY4cD5?I8Zm-y*HCrwh(OeIcn+K&1?wP=uC5!)GmA#S&!Yq%1S1RmBL}#AD
`~ELF3^F}#x(ge+Ug)@_einaqyDVYFE&ogF3|2X~H4edN6?3)3^c+qTy{C+UjE3QsacYXV=u>iV?-fUC&RU^?X>K@$#Ct5l_R<IIn6=eX%dXWv9bWUr!L2?m
t;ARAv9X0e8FRAF$iW+548}E%?tFlTqY?ojx~VoYqyoXrOv|wGHug3nmgJN8GX{(!3YEMC-GjzK4H7zc_aGFBoS&lUXO5Ap$h>esmpqokJ(H9&8yLQ*jeA10
E~QBJ)dwPWY38p{zzGF}dTOe=H&o~{+#?gd2lTClfo&O*0?x|vp`I80abx9PBr$pG%|x*<G;$?J`nKO)H=>kVnb(>^rmxTpP-G@qM(%$)Uf5X*F9Xb+5vCU-
PgyUH74-rvD$1VCaRkK>4I2M-z&-Q>5*0*IqcU0zO4}v9uD+e-ae8TXf@5eHO2n@jUMb6xzvgWazHmf-F?#DYfJMneO(N$ijl42i<)9Q!)0>S;C07OV5Icvb
f%nD}Qq!D)D9?)a_Unq`69l{oXI!avA_#~MnBqnY=ji%`37&Nj`$HX1E84VQ-Y2)Y9llNH|Mk*00gqw7!iB!$^iEZJ+CSY%Fa!H<uaIvYCR|uciJLG`t*bhJ
$q^rgS^`S=WFV-sty5)@0Q?>&wsI%~HvG7wKTFDm_QybfQtulG^P>R?J(VswnPgLL*mw*)9~*~cm5-v*CLK~4f8L#Via~~+bwa2SKcjv|rf2n40!YdbXq>%S
URrOj<9?N73m^@?sR%y>XZCW;J3Y~<Vb(mPTy|odq1&n|XmYNpEr%Ez$n%191lptU1rQNW>6oq`gygsROukW-4u>hlCU~QPhZEKyCWw;92swYgV4kKnS$VnU
pEVsdtK79CnGU=jvbCHE4G%pF9t6(g_V~hJtbuc@Y;pjQa8Qyj%zh_>sW_5*o-ZC1x143W<xNuCO&doiu^V?R(K<u*Hoo-9NLI|Ww&#}H>0WuX9su4TP@pv4
d~R#TI**-1#g3*3p;oTTk38-rf|e73sC!m7vrKqMmpaH?bNs#1YgwPcnpz?m@en2`6@-RbsUwALiMVa*CA=5J*$VE}ol(hWQ<d~c&s{!g3^T0BT8R;E%XB|{
0vSpy_lizKCiDUK;uGr)jL9DLsfSy$&MgAhSM3z&)mXBfr+jXb0DpD8o`WOCI3?Kmi=j}zEuPr^F`#yv05I|wxH6k+e4ufxn=Ezs&zKsAd7V-AlDR%k0LJWD
+V<5OB5)TV7p*T=C*HTf=L#!**GlT>;N1}hrN;t8ke+<;h;Hjw?rQe!0GG<9+_-+kD_fGu!M@Fi`e>)?8AMYkY0^)v8(5eoR56q2To*|bW#g^CB$}IL{qkuY
*h`3rWvv+q!K8o&75eb+dhiGXwy}!?k|3C>?`&ozpD82UX6uiC=f%vKg^Dqfk3si5e0Z@6$2pvI$f9NqI*DW!mDkSrJSi94H2WxOFPuZF`5dLj_-!Iw+Hnyp
%=pYcBv-1}WAS@#BMnpd@A;8&e}W4WQ?lHpr@=cAx6xo&xeiNimk1qu@&Yl{%!3{w*9#Qnn={b=Wt@MuxQ_r;!LO1qD37_7%8V#up@`w|p$#p`j-=Tmq_#pR
X{aB>(qi%%`U)uq(Hm@^F|xwq89ng*hUB4AKLWi%SfZo0nW@)Gt?8o4_BBJtzM5Aq<b>o8nG)PR3SScS4{9q&kpBzIp+kJLF{MyU2aTJHU5U!0o>Cn0U&iqa
fphk8Kgf*#aQiJa*gOoDG8GF^tgc|~Ym-fxPR%ByL>5UT)<yBu*<pxLbC_B*3DlYy>`2{Xuda7aeT4Oog%Z=aq^xY)&Wv7j5ag=ur#IKQpoJWVLs5sa3VlW*
?le&^CI9_TMG>Xf)PUt8^}D1+n-pw;4y4)xJ+C^4(90IVL5lj%I|p}p9gs^beUE&#M*TRqL(b%<rOCH!12UF*(I#>1mRM{}^R70ybiryfAxYU_3+sCM@@^V*
mCA0DdsYxS5>gNEJoP>O8QtyF1bLvZ^xJ6Lzt=cN)hI=DnaopiHx8H^w`*IzRN^qW_H<~84xT(ioE-|m)@FUS;rDu!L-;#P=r-DfdF0CgLib29Sv9ZL`}H@Z
lm6{ZthxK)gF4toKx+GK@(>{VLvaP)tsQJ3$lFIL8RUYNvSfwiPjHfWY(|a!Xc)>!P?&lB2MrEu>R-k|idpr{F^o+Y6<z+}F<+;PijT<SQ$SBOITp-_U}2na
5J|kf#a>r%cl}K?QT>UfpQ``b7MX8(UtK$^qy9H;)Ip3_(o`X-Z=GJfT4pV`el-Tl;6ueT&^vM`f!9ci2ZBU5jIk@z>8N4iUi@G9P-*+g{X*(_HQ|t#N+0`a
F9CmM1XsMW^`=DZ9Eol;oAG(*hm>R=i1(UXF7yJg+_0mZ{&1nP$c2p(o^MDu*XZ|ReLuPR?GKu$%3;=F8mP@CV<Gt%rNZ2iq9%q#5!BZmEi^F3M+D3R=oL@Y
_&lt(xCM(e=2v9XGD<19?ZV3qy3Kh4>sntq#Cy4M@Vihqjfir##j1tj0CEa6N+fAzz*22YW+mt6UoWoRZl|~&qdrwGrKm%^pH2hy$=2<#jb|)JIQEur$GH3!
$}8u7u!GIUa8Q%waG|Z1_|UYxvC{G;H8k`wn^H1Q^jshdfWn!px3B&6F`D*!k(qhjoTK}h?rep;lVS2<G%xR&1*CRgai>3p<vP7Z<MYEB_+oCHP#thA%LO&R
bge5ov-f;%>5)2zak!1?DzbV|F9AvH$uqUu5IJ~(wc=|@^U55BdfVOfl5;W#b2YAE<kXM+O)K5j{4x26GPK8AR|gRy=O?gxy(bD3x&vw_Op)?jeOrkg3Yn(-
b8((*$bRo#gb<a9b1V0?ilY9L6UPYxQc<aM<)<{Xzh&p?jp!L-7gaH9^&T$Q{lS8dcQG{JT&z=IHW_rY?gYyX)nbUu2)geBX-OLk1ld5V(rSLK8GD;O{IClZ
vCR$|yF*`-H)>Y@nqR;-Dt@;nLPUV%h=;n7CxnE+J4p?A9*O&v5C_kDDHGL{D?$#G_CAGj26QK|8Yc=nkf<iS+il87v~sEtJRtG!^m_aM6*z@tAZBHaXWD8u
LPxN9btREWL%Ng8Elu0KaDO){X_AvUdH-`93T?IvHQ>P->WB7U*ay9S2Ux_VS_Zv&P4xL}OX(V?gwW&F8Ubp9v8LmZR_;Z`7J64CHb<x4_zK34Gnrwerw;(K
7-6vS8CGNepEZ&0z&aDFcG-t+*SR$_xj@Pu@qHKBE&mtF7yksMsQBy2aMsM{WTRXEyJGSaqRRx<_0?5`kMJevQ>2a2m9OpaTwJhKgwip7#o!`YDa~z=e3r#7
l?iyf>)sX$&VR~|=UaeLr!4Z7z$5?Uv<pxLj8GFfjdhRQV|~^$tHpEZ908AZXhv+6(mW?%=Xh|d_KyKoCP7AxXIu(VU<f#PSnnQwV>+>(6L{y^?WfE$Y#OwE
lUOM)-j)R`S|MyQA17PxSu0^_!L~2_d=Kahh4C7F>l<TrUk3Rkh@d*Vr~R94NWavEN{)cd0*IZj#^IAPm8dZ*$@B(w#b}+-);*-NW#^rQWPw)+5elnEaGF{k
nzZowJ7X8G4wAh0ceI}R%7L~Je^-db;n9CWF5YS48Ra52IDp;hs9es^SgnGRKC!%9K1N^u$0=CFFD4MqdN#O8z@8nC;I%-3#&j56=8yx)Up>4~Zh(NlMoy+?
g60aQ?E%?FO64c;@Y>`HhQ;5QTe%KI*|ZjH!AVHqy7Z9)lZ$R3$YvGLv6X$d9K0DW4}@e_W;dIyDpeg?WB@{*<U7_c9MHz<WBVtE+0?E7u{-+cP1I6W)k<qM
$aQ{N?}67_!+4<Fpqfsj$U#lF|A0~W&NMs4ts#O)eG4SdFl*oEav<{UzQ$>aYuq7Sx3d+HtxePovSTn*m38?oE?Ta{6en!>VjC{)9||#du7@Llt83as`=~+~
RBisWMsLSZ5L+hD(4d)qPS_^0Ab>=A?)?Oj3)Bt~3*9<;aAzzkRUfDPw`gWw1ww_zMomG?rf6T4%>(`D4WHfHt+FMRgT{jIg(YSrhZ{N-OXi?By*};ZxQ&JJ
9KAI5AbFZP!c5*zCmwRP@kobq?DIG59rJVNWbwy28KUGE(VXERFu=y$hjMw`-3ooXVli&`+iU+mUO?jvXi6Cr^w{4Nc!J0LT9w8K&23P*JIZ^&5*NeuW21A%
IcqXUZH$Zo^tSj)SbG{<(syNd3Kfj0dg-(w6s%9gx6cPt{gVS4Icz;$q~DMZ7Sw>q8M3cUK<hn6e=_M&5}R%lymSUX;(~pR;GWFcUDGZ7mHQai?;OkObA6#%
jwmdl#E`c)Vl7R;^O-NW{o!&}r5KT0d==iIV4MJL`M4jP{SaGcVpaN`hK?Bwc?vHx{Ea1TuBm(%V>E_Z>m7wDr#>0p*6I2f@B|w01^~QOf1*0^7xe+Y#l~;E
sE!PDm^GFAZ+$AV%@vAGJv<_|Ptry!!IPsDA>i7s9i`YuF>EUP=yj8R?Ji@>X#Boh{a*G*pGx?o#N0O9e5&0$jLg{~PD~ZXsiVc(WD-<cMRa-j3GB@pMO4OV
ltFH&CKcLi+|wMpZz0|r{D(dJKyadwN#v(|?j0m$==hPJR{|E>OmZ~(F(Z&YHv5zC*s^fMlmP-9m;Vw)c<P_T%9Y?-lGWJuH5>w%nq*D8v8}49J^n^t(&CqD
8Hx=mNq~7$V;tkUUx0!J6fR`gY%5b76dTqX9G1e+_7#U6SKKKGh2~tpQ5is~R+O=lSM*M?^81$gyz&7E&4bZ}yu9zMJ+12$TphbcMeO6MxG?0u6B1X-WH?6p
uQp@T$oyTNu~9vR|7uq`WxsWBETq338}eI&*l<B3uJ+lkCof0F?%D5fDc!vTEmx7tL`8UfPc!}3i?F@%G}&w{$ratIU11Gc_gE=RbjVS%FIVxj>k*An1q&bR
YwSth1Ll*4>~ry9joVC93-){iKT|i!v|&8hf2)FgzxAj)nryDcVUQOq;Zw4?vhW!(ky$uxkvGANWgWK#XE#~1LRA2e(p+)3{imlq9*rS45Uz)CxJxn%Yr2ek
)Uxg@=Z6B>VwV-FUwV-$8y)&ltM_qh7;qK*9He~VJ}0G$txj{c)m}GA)-68itBX1k)MH%WY4_op{}_`Rt==XPKz0;-0vv@-I}9lwWX1ay2!We^_)JYHgq6eE
C9x2Ej{mFEH>V#uzVzi}=@UXcG-rEJSm&eWj|Gs>)7^&^d1As!O2@%EkI<w9<P_p;YPo$mxk$IC7{sFGwNL*p<jh}u^ff(N4Lhay|7j>8R_;r^$x^S%;CeqY
5M(FULIlZvG%anG*GK&yoh?XMruq(}ri&QF&JVwM{2(X0S+PJWsjzF{C`LG>VP>)taoHY)aRW8S`gCKRZ(DrdhIs-wD4Kg*06IM)ej@g2m<5%xfI?<~mGkXF
{99@V8=&ilIlj{9X8xCZ{0uKGitV6gKOq&N#B-_FN0?1TGqZ}}GLgg+42Kk27%X<JG?U1~)^i9;FV!n0rrRA1kW3I}VAs=PqV9%A&{@E(d9W~1whXj2jJ+wP
PE@kz_pIOXIBvQZN&(egF3^TpdSt4%1^IRdB`@=BxCM-88mGA5xZsGwd7_p!id1HO_O1l=V7Y&;&lNTSBEFdc7gnYa`H=u#=ULjAJ9YVXirR?}+7!L#&bpx~
7^S%F<^%YTw0#F`f_M-u>n>lvwr{p2DE$8K2@(cs{q;sj)#CQ7O;-=KR*YI>ZUP0rJc{O2fW|+LpSItDzJ_r{Q0cRbB}!Nx%se;|vs;Jr2Uw}`khF|z-L#XV
3h5X4V(FG#b-t<BiN2kt3dp)*FDgH^jJ)e{vYfwm6L#&1wy7zl&V3WgMiE>Z^U=dBej@Vi?C+`FS6<1)>nCzmb7dxgCoCKLl+}0;uILv7W!2+#B5UNt#*K14
^iFIMS`;mmsoW$8&6Ti*kOS@xy@S6<c+C!ZlSIRXKM|BPj8Kfxd^1wagO^$2aTRln67H0!JF&r-EFQ@#c=e$`SXn#|;u>Db(=3{cs1p8v-wt4Zb4n%d=nYcq
;kCd0zv}aFzahB3K!jdxb#5K^VjK#9#sS8I*Xe`umW+q;*B~<*O}9#)y@CK};%Dcj5F};n{h9Q7*1t#r2s~XXs#<yWY*Rkv7=^x1`IZVxT3pF<<QP9UhFwkQ
?}|Gs-Cx+@DX#vg@*k?o2uu}jkxg}}Q3Lldx<KAd@OiRSaaR=%X~v)kkf9E0ojU|=?4|85YRh}lMCfR1!=>9s>uWmL?B2S({C8Wc&8HXGFYe7njJ|k@TQd1P
I8X}qBsqqrfL3UI-6#`25lXCOCPykW70sX~zzWhN&c+7^xq&vTdXYs(*QD;nHyMUW8qF^0p^lnkGWDD6*i&ZK33wgIFb~?wAXng<O389sO%L4_wgQdQ9OtYl
WS?s`fF40A9)rpEzi3L(!0a=Ih}*mJ$Sn&Xx{pA4C;9XRrJ7}o-L4uNv2B|^(Ehw(!>mKfP=wuG8pwLCzt;4(f6?2b7SO`*LkjUfk6sfMB1i{7;p3VkbJAPD
25o@1+}?O?oA?Ro)5MPxb-u(diknPIL{n#RiOtk(OHT2v4Fm|fN59qv{d%&dWZh7Fs^UM6GC<9$*sXQtE|8|{g;w%BR5HRyS|1*EHDeY?0zhue{;~4w_&tW%
Er1lcGXyd#ei%KiRCGFi2gNRUbtI=nvjp-@*70WdRQO8KqYL~YnGR^lS#dC=+3t5u1jWv0nA=7(g`?v4GZ#oO#U-gLjCb?9nxH#T9$}zXQM4(^DH`hYuJpUb
jJ(`7KR;Fu;XuR}1?29`%>_Btdo<03RvHN%2$ni;a!M0TCkKURa6xW{#yf6=Ykri?xE%ib&6|%}co#TOKGBD>yzMslC7ZZ<>|-6ztF{5a`A@K!{%sAqyEuSP
f?*K#g@Bj|(w{o?XyA^N%F6A(jcvwZ75%lJPd#luJNr#86jlDv=9=*T8eyeHQPi*tqx@=$5^G3}+qvKVq@4-l0<0Y*W&E+Cf?5gDpr^+30>-S$`eFZ9Vm>>k
uHfX&a<chnF);3VTxZi8<h~_2b%`Qxx<)=Y4Zi+i5o$OT`IrV%V%d1Ey<tKdkC6oxoe$g?xcbxJHTPRf`=MLxk%K{>4FMZQq%`JlXB`5R;LwD+4CxZu10$|R
24-_LRG^Vhh#6>=%u&*8k{wj$<Jfi@qnxUux7c@%R%O5xQRruRAB5n3jK*(I*)4ga7p#WT?8U#>3{Rz^2r6g5+`C0oz)|IzQXZS7?gl2C)lzj+M)zZIX*b6i
N=rg?Q7|S((@-2x<gf%N>=0FaX6FO!I!K7Ejj&}pU&aIMXyZfy0R;Q2XR$^S$-{2CQ{@F&w8d$zYrNaj5y0~JV*OQ2qt2nN-5cDaK5=7RHogG658<k^{1|H?
f&COXW%-=QJb;wz-XG4wt|xUxE`|PBmkE=N*IjdYr=@C7k<Q&?&)$SWT82In)YAZFls-WZe^`lSBgAD<ptco6Tq^g-G-Qf2_A>jY7f5F>mO+mU8+kxF@I^{{
;~)3kZhq{G9~(E!|C;RHdYp~cdg1c@{dGol{Fjluy%~)1SoFaEJ3`@Kgj>E4GzP(o9EaKu=YDx&5F=#V$-qw)CmDh^bQiNOrn`U?;TqwePz9|sFL{>qjF~x8
^>8}!9wL&~W9E`>;q@O0UL4%3)6|+BU4B5Yt5oHZYm3YqGM$WQc5{9hp)wXGW>q}D_$`%0sT6~>#Y;i&60UVIY=*%n8pnf0{hCV$d}G|!Xj$d1Un0evZvvx@
y?3B_=3WS}VNC28ckf3q*#CnukvJnN)9rHX!$OB~^X0E8vo(X#u>CT<nq-QoX|2L*`JpsW^UX6gIZKy$oqd!U&mL)XgxWswHuWWiPC>ANr}jzEbXWpq2!cu&
zCg0Ryl5-GiBKj+s%F^kf9m@ggndG_$uuIi;782%N@IW<HV2@2c;)FKT{xQy7g{06UyCpo4K#DgAvwK-Qe(fro%Y}JBF=)jD*Sii99hmn@}a~&^h8TMk1FhF
Si|FtvFNfhToNozt0CN|x+rMuG<JX3NKOA9<Sw(+4c_Whu2kwGi2x|%WrW8}Yh4MC<%(d|rJ7<yffq-PXaJOHeHnECrXV-h!k<yMTZhSR49z1F2Fq4wDZdz;
|5r?YxZhGO0pmuPdQ80w9?k+tFCEfncT6of;WC_oC)eEgG`I%%DA42!36?Jt#{;W+UT9TYBf0k0iC8BSQ9BPe=doncz4QtPGN#ypFxaF;;Ev&_llH_-(5DK>
xs3{YXq)6iayk-|=Qh1D-K5jBiu2?9K-5uOYZ=#d7oYF;zQ%k9`p)popiT<sG9Ty4ScK?g&-|lMfJ9t}gzCHibi2H0GSUb>a$2K&BX-|>xKE@Ih*g2_K%#z|
olodI?`){wHyxy)TV9KN-S6|#Bsp<{{;Nl>T(gy}pL>-!)}N0)at`RK5MutoZ{064nyTC<N3wzIJYa8!h!aV37dqD)X^^+%3Y73|{@nP+o{#Gm%M9i-Oq)+^
>0QCBB3!6e(;>CNO0D%f)Qd%ffKQED-m<;DDrV*d;j1S;fbNJU00*EW6|LFJk5xIi_XHw+`g)Pp7wHyq6pr(yG@;|nf@K&lghundCGu2<f-~8Jp<FY=V&^X?
O6gL`1dofyc6q9@0i*~|Y+0KnA_b$Pc#39f6|;DFkaY_|;D9W)8Nd4H(dDGd7m^qWEnNXI(s(vORSE6Ix`~K?@=$~SpCzgcnB$b9Pi}Vm=lMQyNSWJvEgaN}
QOCZC5_0y|MDFSDVC^kA$TcLPa+|FuRE0}=q^0=cuXZy4ay=8K{;N^;tT-DppFdWQ>-3A_Z*VJv4yP;-!31$8ov(WWyTxHA_Bh0Sj2aJJJdck11SzDc3Bo@D
lE3iA@Tca&!tk+zmjMnLK(RZX5~!{f%Hle>|A@UW;_@aYc@xdho3nwuHqv?o;uS>#)-2oVPx9P~y6QO`T@X}3LL~X-uB?&vtUN&P9|TG(%O_~y!;Pm~{iSl%
Mg8p#2jmlW9|d<>yBzu$Yw*;@*;|G~M6C5T5-^KwuhQ{7rbE%ZR4A9WruGD_P&Pmv>^KZz-+G4Lt?K>85tYub-b=r54rGvo(<_bAtxNVx7|rT;gVX4!heJn(
YNPDl0>v$A2@)g#LP#>y`<rFY3_^TFDdq2M-&9_6hLTDIW03EL4(GZ9e!;+jFr?1D1BwQ=VG7e%(6l{^h={Cu4Ypkaar-}R#@vrsY{v_@l=p!(z(xAYVH6-S
uSbE3BRUeN3zOuGX4nM1P7G@9i*lVuc?O*lWL2DMB+p43gbm=3zYaBG;_d@}&c@qNuT@mA&TS$-UFTF2a~cbo7gkUliC~31X1OmPWD!9{MmW_~$UJsDtw94A
*`*};hABLeY<7xrRmI)eP33&cbgb*`kQ!%QHqpNtUy!U`G?kF<jsbrQJ0;qmRwhSaDJ?*g?>o6fU?TLR9Q3=T`LDa~)g55Kv*b^h+a_+*Q>cPQW3m(2GyT@5
w;g5#Q%aqaW#yV74g#}aT|^PGtApH^SFYEgP~c?{3Q&6oUV-HfY!I}T2ts9M*q}It+8@CT2DxgJyuOLtLp*9T>!c<$TsW`@GVE!~9OK#}gAY`0SZQ}_GDbm4
Eexxv^s4Kp!D#*Y7QIZE4%T|FDz<kC8okk(QYoAZ+C|@~d$1+>sZw1O)~9;?8GLzRr0&?_Y1b=cok9ELLD25H|7-T#dhSHhT6#*XDmi^p#DtAtJuiggRVr40
7FiyBx%dh^abX#sTYT7uH*hb_aetcO7qydcLfY3Hf@n#%&G$XxKqVOra<Xm%J|ppVd$acX-K;^Lo`yhI-Q`7+22l?Ipvg(6Q9<z-!tEO=a&Rh<MSwCO`PI!v
RRg2HGI|l|T=gj*&<}PSPM)cfD3a_UuLAQ`PEX%(8z&c@qdkToHkg+m%fpUiw#_jKFOx|uM=~w3q=WMe1)TEtr$kSgWOI<)^T9ao(G<iz>1qu20=0pos@b@}
kqB(oGwtQKVKj#sT#J<^dt4mfM^A9Oe=0PsW@57n@5c^FP!a>;BUwM7)y8Wbuc^{q5-Ti-hNIp2BBeo~k)Y1#PA&r|U-#EPrK_(U?yLhjvd8LO!S)Usx81Ct
P&2<omJ;`cf^AZJ=;{S624~9#h2p6LmwYWYhi`-)44{O@3=${iCsd`>w;s#2r}W13Wouu)>f|e`8h=Bf@d;&1b|=CahO*>G&WPXa-dpgW0C?u~Z4cV_6go=a
g+NyP>T5Y#=x&N`9zyPDpZgL}n?RPHH*FmRKI3(0;O6%-DH0hN;J)VP={^(VrpqElrk){$vwRo#syWwUOYXclD=i<9`e-7BKS~VhsK>1o{B()HGd)|dcKfHp
$AJz?MR7UVY7*K}JJ0Z26>MLLgh2XqzDVfxwZR+pmdswr(4els_4V4yi}^G(%nhhJ=pnEwVC0GTx68>uR}83sI3Kbii=DDECLqHgo}6u`G$)(I3WizyLm3)w
HcZEIMy;kbm}Y<S&<YZVZ;8wQ#$F+6G!~|axYW;G<Jh?Z!v!Kau{VAQqTh>h#~vL^eK${{IRg%SIB=^`Vb@pOv1(2*h$Vfygf$V{eaw}luoH=O9^u6UD2%~&
R>PkpQe?r7QRMn|s)wCclTY>1Q|8{3x6(piQ1yz?QA&>cdPBEU(n~inXRF_LUFq^3v}>*QCkZ)XjzO1U^wFw(B-;RP+9j`2C|5JvfK?{UQOCK(6o!@;)|7Q?
NPN@%g*L{`0l#DK)`*AE*y*Yv!cp`VO^oHcE}8h7u2Ix~6Iqt`WeDw<fTZj8aOg7@IIt<Xh?FB>oqI4|S^kg31WDT*6X$~(&`oQ#RJz08Gd<G@(7be>$hE3Q
f26b#fn2qdw}JxLWQM^pJW*x@bX69Z+RyBBq>dwc`G7ZqX^I&9D3Aa&SToM)P8420q{?r`8c6H7$fjA?Pf3IoHbp=>ctL^1w}XlkF;ehwtaNV9r5l~TiO@bA
37zXefk!kF1NR&L|E|T%Hs~AcpN&|8*GhwPoTw#H$@~a1)p3u@>rpk#NnpBohXC~-rDEar9Pb}kssg;=_7>2(wG6*?DE3ags?fg;Lg#<=>ou@uoli1*3tX(^
{s0>Dn1rR97`0m1{crvZQSyb@K**=EqTwu2xnsE&QlfFevLs2dbuY!YE7rBsf*eG59ps<{SeU4w8uIg>W~`p@L#<cvC~jDq>g`%>KYFQ0IHbWuBrCRdK#zM9
qDh(I@%gnMapSx~qpl^>6;E>St<Id2O-`D2MA#OX@hcctX5s5Mor^ws5Cg0|q8M~Zw}mqAvI2*ro6sHf0=H1T0bLiW4=94oKO%9gWO!jO^FS-G6xCLUdderR
CIRa~D(2~Rue7S;je(oOpx}U?1y>jUgx*Y;DO&vv;d(;1Rrzo*R5qz3&m)Jb0V(36B;(IA?gEiaVO`?V*xz=~A3UzKl4s~bH+2sK#bw7!g}LU;L`{W-q|*tb
+o)?I)aCI*<HF^x3-)N!SzlyB8Q*X@g<!eet8B;Si56(8k)ssd+`+%k^+0<>{fN>R>g>XcUrnp)TXG=o*_?b|S8@ef!!_wU1<=QF0u*2P22~8Ko3D-q{L!+0
j2jZ6T!nMeaF?-1iA;7^^9nZC>^U(*ZE81pQph@QHJ7--XNo1q54@Tv*Ll?Z3x_tJgaYx*i;nzAr5q+*o%xgaAW2_4KM)4!^;C<|-seJ{3rCP=)}QM?wvx_B
Krtb>XNaK1NMO`Kqt~og`}hF^gz@t!1LpBAio}zyVcV%w+BCHVtX8#`*U){W{cANKqlt`2nIy(279XS#a#8dVgMAM5y#d^&P@SiY>Qefq-x8!K>lS8@!hA_7
so<e!WnDEX_a{d!l0Y9DXDzM-dEa&I?7$ajW$KPfnuqdRNE<+9Q8&L{8e>s%ZEzz{?*YH#U)e<R@)+N|ZNY%2{^dtv#A(*v{7Vi}vju9(|ELU7@)YP3V)ASi
KrcHPmENURVy%I#8V!fs<+@r{y+w}UYA1p3Z>;#aM35{iKRcdNW(_Bm=0RXS(?ruJp@2j%VRB&LH?AQRjnSb$-%pA0#M=yT@iPg32Lg*ll7O&81kvL#l_zuN
91rDpzR<tp?kOFM!&A`1X4XW+6FjxFo6sHfHyJWYN1{&Bfd50p;0MHDI~KsSZr5ODo|YGDSagH@zoO4i5OJwT;2s#N<=V0xSJ{H=U2yK>y0)y!s?W(*jn*v@
P~qeVUEJSM<TepI#72E=JX&fQ=g<9tH43qytQhYR#n8m>T|+-9OP8Oepg^d{ek`yg!OrzTzbsdlwm+Yrk?i^6%OOe5Vl8HazWAT6=Jx%F54^m`(v-urzn2wr
BK+A?PDQZ-bF5JQxX=c0;f%uyuJ1UBrOX(${vu_8%Hs@uXI6O9zyt?{2mr}*aJ34SF6GGfIRgi(&3O1QN$eDld}Yu3lieVa$`>u7aEp#2!~wrzQM5SXc)18C
)tB-dkzKZ~cJ$%~MQu7*mVZoW-ooh4doQx5jfUjIbTFe!>j-u^=^pnZQ1{HCO8$xmYoRs^#y6Cy62VVeXZ1F7F8P&D+-@cb$mLFa%e)`fN;`dUVoIgPQe7I4
+QJ&F2?)k@$d8q|o(l>_kl6^G%#>#3mXA%-qCY!0E(+vNSusO|^5>_%nsYH;9pbRhBG=x3(51~?ry^_Ad!OTuL#~S5(w}2^cBP7!LAN5hFPu#pfspIb4v;Ra
jncCJxbBq9Tul>+HQAp!liPe3HjdM^Hy~mH7ev^Xo?5Q^@QI)>T3l*D`P-Q1wd;xDV=)Z{WUXl}s&{K0z&gsVn2;?panu2o8yN{%_gv2*{7T1Zyk+&NjjSSG
&QtuJnkeE?BabBD?i)JpPi!<WI}eHDh~)udx{aADg;)kD<Can`t<o&U{@a)^?CCIwv?M|Ut;Y5c;ZF!}JUUH^%&y{Z4HL3bz~oYRS9BrQRmq_Bz^T|ym>EDA
sVSyPr`)QBy~NK@ou+lnDW>{nwJi58%wSRI`#pxR*D#72#g;-a7FarYYN~6tBBF;}huDVi-6jyZ7U72qVe^7Y6~aLv9R4BIU-rB!mpcuDCb%sG*5;>Rl1z>m
qINX$;y7jok|q1Ok>PG?3tc@d;{L>o>+EI?lcrgj<v9yAvf3Y^8qZ8$Sqp(NcRq+J-&#W`tX=R8?7=Q4?skPWIhqxGkIvfoH|egJw{=lqyNP&B)5-Q4A|w<w
-+P;vs*sGvZm#i1%#IX`<72ysqW~+Zh`++W(b2&8Gg;r;FOhrnE;Tx)g6~8zx%BB|i4Ox{IPWu-E;{t11x{I6Y2#JnQEf>%ME*;g7V^mU))erfpAr_~jlQTs
O9gReLpAs0;__JdKW9$=9DO^D-f6}AGyUZE1Iks|)=ILNDl6%zex~e1U;8k-AAvCF!sFcSEH(5syY%+Y&;!V?XML5wz^7r@q{Im%v-H3EiHZJN>I(1NVWSRt
_X>8;ld)SsNH)(}MY2xsJ(dIV#S3AOD&g~F&gknQ)eZV|0l=n~vW%Gfj}^nRojOW7|Fltg!wTEGx_NWa8+Zy~8g0NXqg*bECq1(|ITa5-f8ACJk=4DYiicQ`
Ke*F5_aG_<UL!zWb>sFRQrVHJm-*b3#g}OkafMw!l5YUC$Z2b@DW>v$M-{n#VI~~I!JqoqJ?0&v<V{U}H01C?t(l!&-m=U&@b&yWOtP9kxB#{03;h3?ST_?W
mO)XbO_XJS?xMB*70mVyjxNWom_&1lAw;b5-xTmjR4_f&2=RM>!{-OOj%OdLB4*hPN)njBpYJS;>0Kq8929B+)1>iZpy|*SfXnu#z}SW}a*1Ksm44$y(R#Ce
J?j>**s%mqF(ZUN*_srdQ^|)bfHT3?5>1Q00cbg3LGr}CiHCMi+4MQYRt%P)g}WkTRW{O4NksoPSr<m?Pi%RBEawlt;C3!5V%a$dG8pr1y5xOXgF58V>tuZ%
h3=b*0k;pZcul5XkA%}K8aHqm;E<C`3JQY;DkVbt>W~&K|M@Fuir;W;X&{jV<LPfC+;HxGha+zrMlZcV)3e{hox}reif~{(8Tzyx)ST3A+Cq!SW!#T(z91&B
lN<4vH^!DVN8eqWYW1}5Rtyu`jXy2%@DnmAs3%b5tUv8bZhdWyof~Z0<Sju|ca6ObE$X>BV<oNohYEP{TT#fJ?J$(D)azV7-jp#*I+y;qf;KpL&ZB#68`0>~
J?o3YYUAUMsi-4@3$TvhkG}$itdEwR;zE?`plV{PRTtts?UDp8#i@eZXQ5g$AYbe_;~-V_xnQs4I8&mRX$-A#dcWykDW+<9bGU!E8PM`XJeOulhab(9kNC6l
0g=@s42BT~?2b|vA;OX{FdVa!LOR-B#fqT@t=AgAQBe$hvXpsv6CFKI4Rz&FX-&FCP_Kz@bxApe*hlPKZ=)rU3=gUQE#*QwhwUINi5@6^|A(Sf4e?0#x%O*)
j^3hrTX8KqkSom`@Y|0Jlq}JpfkR5|bn-o_ED;~Hj(`O+QemY&5{C2y<Qb$Wj%CUj)<YGpK8@z5t!L4?nWRIskSLcm&thHTGx_gob1uKS#FC`2F4X`44ys7K
%_!oy)jBE`IAALgvJa#$fn=-JNle@^0^r@lsY!J~!C+qJqk_EL-o0h>HQ!ATUL)36V2vz(dooc{<v!FT{*UOp-k1D`gVP8&`z`)-^p0~ZmHaRyn|SGf?E7Oi
XQ?*GEWbS`&a*=<-Ph0o%X<&kupWyL?AMbQNaHj0+#JLOGLjNMe(w(PkT_E+HKKW{x-9@fLR(xw9?Y)_eMV7(0Vr@5Y}aPZ^LR%T)QnEMWynkmbiVs@A?d71
-4Em0lLD01*J*3qamw__8?}Q+&?S9wr>^qa5@J|!-8|s{3dSrDC4gOZt(AIy5C9<E3kOFk-<+5jabB_*kSU})IX8mYbo6*D&4l8jmuGB>4LsAOxS0b)zB!0J
Q!2}`i%?)&`)a%v7XaVdrA6^J?i7oc3(!}^hyu~gTj>D7;FIH8Ce;-6#V3wD)v;Pwpog0A%Qh>H%ZBD@C5IP-?G-Jt!c0eymGP8q=f0WUmA4;dU;c_BbUdK)
C~~)r75f2$H1wwKYhH$h{YdkhagU-dBl*8-T0d?@6xxI=I$4nwSiIkAbW0l~eyx?S@LFY?wd}(ptoUe<1Qran(xgmsntLp@(8ij-D6W6`IBrW3mfnbPIefe?
!yyr6r_1oH?+H9lHX8A4V%kfzl4UF3+ti`m8)h)tiqA^@`(qj%n*=r|1p!OSzh~9Dr(JaZtPC@cF*62)#8c&t&A-25eZ^C@=shS`5gKA4e0extp5Ns$4QW+h
aM#n0VhJ=C!cxLhKzL6jd1jtyZESD7D%h<lJDSvR+V1HI=*%GT&i`H5RWeV%@**ni(6F`oN*!oCMxTh_Zab$XLuLrX-i|mG*fg(B{?i(#r6m}ZT#@rkb1<Zf
U~W)wgd}~DLt~>zEHMWYxym%c*NNBA`+v|RsS_y5&PHr-+Ucfk(g=`pNwRaPRM&v*J=4<)z$s?xaa*Ig*`*}nX2-;JfQ)n8Z-RVcU#A<jb_;Q9LX7}tiSKoX
3V=+v{SKkhtTLp-jqwL%4Iem_a`V!U^d8NYfXK2k3=5J5@tju{hEILvG3`klhzz(-cHZD)Ue{GHwIg!7*kp8&>I8FBEi>lV3d=c&`Rkf`^9@4MxfHg7NN{HV
Q@C6^4WtCV8xj9C+nf(R8gLx`H%gxWG_>fl+}~Z0BRYeZ1*5Ra5+OhZ*g3xr{uXooUb`Eh@T){Fldlt_aj_^^MmA)7Fm%72IM(bi7hsPE4ykz;oD@mFiI#Iw
)$$FdRIeP;H=ra=Mn;!QGI|`i<e`0fKnWt1P+OPsxa*1ul%L9niazbDgpm4Jq*MU+T@%}9o~>O<N{yaExbC(LhCQ!%<Srll8`azHRu88(Z@eVtLj_fR_rbGs
HMC;VCuy;W$L&vzJKY&$8YhEiJFe5?ks6Ysc{F1^5dGuq$W{~wqTzDL`a?-&Xkq@kstf$C{73@o(?SYw(o3s3FSeF3)Q(!`)QRC&QWIiT07sgEjT1;0_;?;u
G$G@LER8Wg=pB$S)#5?}Z&dV>RVZ-Bl{UzIbK`j?o44v#S<P53P1BaZC*9bjT&Su56!@JgL&OZ-5AK<6;wvBqC&V^ZA+Ss?-2T3>dt)29D)A?9fTR`ZHTZ?<
VF5EpBy;i)s6k_&D@IXgP`Hsp3o&C$mgex@xc3CPCNV^o4yZECANKd??)a^e+$KUmiIiw>jL?Bnwe99YG9=6XYqb!4t$c+{-6(wK&!RUTh;#*_{e;y(th|j+
PL54GssM}wBe<k=SqwLIg@@b7igOMU9IsOh1oFdT4Tb5pj!Q75o~EPMTMdhX&%WIB=84f=80u><gbS2V8v&YPuq{S79RPz*FgFdQ{^4}NL2<XE(?(-nQYhV~
e3W&F_KL8hqX_nsL}|frgZ0JJAyJr#S`hppAMbjgshIlTL|&4aNvJHXfUNk(z4&!H%mx~pt!ui5Naks08=9gitg=a3<|^G(;ts$CtK2_=nVAmnpZWk5<z?Er
Ig$@GdV(M)>T#keKDdvxaXAz0_i2c<erAMN17{q5SevroXbDU__-y6oqj>#*Z?u2u-*0+6@3RF`{(xeH>o-YjXDp0sBEbH^yaH8`Ll`Q0v+z0%f>wbTR)21G
^TCF4#FQRi{G5RcV>@-L`YlU4)4>mG@jZI#Hg?<K=*y!#xid?MAu8oSb*CKJ^Vw=DQt!u;KNiP)gP8>c))n^u-(79_ZPtW-vMBRZBV(2`?|j9ZI?s3inX6UO
_#QAv3N}!cfwzi7i^%Xce4K$iQ%#*W?4)TuGX0ltI0Z)L*K)Fty465;t1r07tQkVxoQ@Mgd8k4KN`m5RKLnP4>$@4X%><T{QvA;D?8a~xCw1{?R*6V5KZTF(
yV2xM`UWrDmz6n;kweH&0?E8apNBzWG1E2!mEkB!V@q!fki)VsWVu3Vf6gRlht&9W`4h_6;uwVzpYf>TTJ((gbo@>sD0pK2u&H|xyQV&jvem~Ic)uI`ey^tK
2`^gdw)9MVfm}fUI6^I}P{{@H(Q<fPJ6O{gjJcFzDitF(?$V3wDGogW(ruY1yckEYr7a^aMY@1ou1^(ZJFAEZUAf-FN2TW}c8?NCiT2BU@b;iwD=DusuP3j?
YHKG~gPcU)wBoH1nJ3Xl%Qo*X$l^Hh1=9Bx<ngfmIJ*^-HF6i_Yq)MRb;9z~)Gh$WiX+Ty{HO8b7E%s8x%wuD5e8djyU(_d<g(mCM;DG`Ul->MOPx-Iu~th7
b6l?VHfPG+Z#-+wT@IK>HLYyaRQLx9hPBg#?!`vSI-x2A^+6X)u@M)6%W8pO*@XJd-A*<WHDcwFi!Zl7J0j{Dt3D1O+X;q+h|i5hh(OgYJ!9RsZnLM1%DBaC
?=jTa5h?iW(=#tP;`iKv9`-2$-#WLdvgL!{)#U$j_Mk}mDBBQ~vFM|9dE2^wuoKBG{KzUzMbpJE6??r`|HlFJldjplh}mU~cBxM)oeBjb4a%$cOC?#-97UPW
$y<*x{<wVAcx%S5pneqkYvd*{HCEN=B$*|$7}!Qe-w!Acu24r|pVa5)9>BmZU^RL-&^}vevm?eXu(^#BFF5^MptINLlAyDk5t`_`>((2Dp}RG1|G!!vv6OMU
^c+rg)9xvk_Ky{*29&m*M#AE~Xtw0R9!qmc`eCXmRm0x>8TzJVKMpv6#DgI3Y3emBswKdGJy=9`qZUVw@2PSJ_ye#^7)=IZgUk+TcYNVLddY?W$W8fV`vKoP
fh|24d{ovF7KaO&U+(M=!qMbVChkxi&I2-ji^;HNjB_Ar4=KJNDBt%hAroj_{yQ%I09f$4f71MaY3QbdGnnY_^G9cJ0U4)21|^)~5_`H(H6GtVj~s;CUchA`
J52adCyy#R5Lu{}TLi}1Vx`zdDKk-hThZR1oyhC~JxsVEGC$@856Wd)8~0Y2p}_n(bVzju^7Lbd|DK4hWMZj7Q(M!btsVGYtyVGy#%{PgQnm=PY~q_AUo~X}
Boi5`3K@GQQ2qUF2ol|=X8V;h<(1P;EzZ_;&W~?JtKs^bUQFlVk~7Jt3?}?Ili!Awg-Hp5DfwfM0f<{*gKbC>Rlb^iifkin8}ot~cL-c)C29MuzH>pOD~A!T
;oR%)u}!j#z8a$%UNB>XzZq>?RWbqt9@ic|8R+32osh3uH*G$xH#Vlcw1W4SeYtf(#WWP)ND$~YN*@$+45Rz3elLI0nxmg)T1cXYDSF#|sa{;HZ<QZc%$@KK
j)M<NZ{fGX0+++TUbXZO`le*VXCVp^qXt0#9Vd#n_oxyC_C7zUpv+ra)bH_sRgBicHdu_9cJe9(IRX`-eNN?elS&BxEsUx5M_4Ggp~X=H&j4VT_4{8<I_EX)
2mH{gVY6(R{Qm?k#?rXDB?=vylM`r5^ISlLXiWjpfQkAw-7{$_(QMq$wsg?SV?>8F8x_0)WPoXhlDM;)!2y>||Iahr%LF-zVOlwgAK*Q7dYL^XHpFinarb=G
r2v_o;P62ysowgc!@_PhWcZIJ7Y_1TLo=HV0o_pR`g2)<SSWU_P#!rmfzEX%H`dLd1nmgik`~Rj^mL>H-C3yXP{k0qWT-9wq_YyI32Asal#tbg1N*7oiVKsy
-;V^=It(c6KXuyTvS0tDQ}#ve6T69<YGxIHBC+{-vI{^4{G=|TvL;^SQOfp*10KpppybD`v`lLNXzSwwRKSw=Dn${wmf3@v_Yw*Ax*kDRGgQV`ctOEG^WWE?
-Q08+UVkU96sL1ADsvC4JJ|QQAE11&A1O=E#BcT74<4Tdb83^Lv!7Fz)VlRI&Ilf#W>42xB@}Fg*C|Pn*K%d(*qn*ef%UpGe`N!;@<3u}6Xl@W=4mO~5j=3`
uIW_H0%2xl>kU2;@BQH150Qe<(l5cYFdWOFsR&~1*NE)p*09PA?_;Y2_uI>vK<2e^)@dq`lobWJk|pDvb<^TwrClwK`N(wX4V6hVWI@)j#e#FQSXgs;^9BYF
qjEf6h+>1WYykbCg9>W@Ysh6~y%%V1;9^Y6UEE$&&<_3H=&zi<Z`l%s)2NIb>H;T1*7o=n1o=^s1L3}S);Vw3&`qkeA6mfc`^u_P2MDptC+y<G4Vs^uXKH@K
BU3aejbI0sAu*cf>`Lcc=|!a2=zJRGn16x1c+`8X!9R+#Oh7%|Cu#J1cd-9whwJDzc$x_j>#pSpG(Z((6)A8naWxHBas^>F3{O<;$z}m57&2?IshP2jvDhC+
X2t{2?^j?hbtF>j^$J5XyQq*)(0-1+J>Bwx)-*Rwy?Ba=B1%DYE%l-I<Fqp^+sSRL4wk>Y@Yt%!;>#SuQELDq!q}1W_H|s5ah938j@VrIxcQ|;ecEd)Oa>c(
B;2`Be347$5Oa>%#&z~EBroqiE_f*er7bUD$W!RMa)PJ`7K)3j_3QaR0=Jq{vw}xWG>02P%x^}NX-^l+-5r1HAsF1ObV{wlm40nB&@?>cGG#a#SvkrG9j)`N
W+7Jl0&afqVGKD)<Fgb@{Tf4+FM>vn{6TU<q~3Sll?ECxOQQDOZ*P{3uPk|Q;d!F$<eCYE1kfeHaIVA>)_mu^IqMm8BTgZ4aX5=hy&MQNz<HBDh>^N9rBH4^
+UAeR##DmTUH6uYf}ZZ{6}XP4#f!qLVUMl+tFs4fBcm!Yor#oe2~#w$4qD1{q$1wMHDQB&m2V0_K(scY^kcbM4Z&Z?)CGNWhsTr;N<hti*H)VJH`F~MNg7+7
@BwQ*HI&~edt&-~gZ<F<UMp90g3N)VY|{C8^X-5N3jEiWD}>O}A;hA%F#L@2dAc&0XUNy2JtPHy1$kV1_NnEk{bkBmODew3yRU)@p9hP}E+=}%><?l}R5w)5
N`av~K2WhTS|AlIQ=M+KRNGNhcE2**xvPihsu%<P1)Ey4Y}!%g!AG-g4o<}Ke81XJL8aFQLvOMl<|Gh?RAqC%uKYA-926RA$1P|B%YNEgHwWW%N)0#lUQgHV
n5nRh)#tZjZuhnr(r!oL=uF+|74HM1?8(bJ7VFhaOqaY?#mYF+l~5uIsdFz8no`+H@i(k)RxcBinRLtiee4g|R+;`-H{%O&u4sArEXh5)FKT9C$KaqCyeO$v
B`ZFoN9?T{N#15)<_}&}C?5R$3M9Uk_LyhHrG?M<1g(Ier=>pDK-(jW6k!EVY=(gVTAfU&4_wPhao*wosOth-+=$}9av;d_gp7IT0*TK$Ews~4ItLO$z0^xw
@-m@vCq}w`q^lx5QOo8Z6U1Svva8*r?JBO^XGRP_h_TpeV&+3^@$wF*0<HP{kCKJ@aT@aoheENG+)Vl)>SjjDJeOSuiSOlVz-JbLgc>=FibP=X0QVXrX3_C%
UZ3();5uW<2nOQYT9&98Vf>5X61SB^<FQFcP!weiU-LZJr-G)2rKOB`x#Qr@ZDdC7?AUZX(W1p_q`5_`9N~!k6o`AXxp<?n;sC%Oh^ImASta&u<d0iACZ{{+
^V#INSEC)RI(0@U!Spiqumoe|?+{0Zm81YLd|sFPblMh8K3rFl6ImIw1Ke(4g`y^Wo)nQjW!(qeHJvdJ^7$FhLKx*|)NiiC;uxG>r}WS{BFF?OtbKH?21oAG
xUQQ!ctri|qfNu~c!GJde5(vmATP}&s_0ouCh99bLtX~$J7<iqjK3OuhY7fm@h)8lZ59)E$fvxR7@DTzq)Q5?nBaOZz)l6fL>zt?=p1qRj?%{K_^xvI>@iZ{
YbQ|p#S@6xY>R()6jA29?%$|5ml|M5EdrMbBqZ1c5lI`;yr>>zPz1IIv%}_72c=|7Gd^$DRLLIK`R5Z3;v4Rh7)hn%U(ZxC&}j(ts|uwY@m*DPoNYea&j&c)
1aqDDQAxZiM;>3IAV1h_0$5!F8pa%ldfAcPoEF|k^)x_zC8?g90%?}e3*Qr;kiS83X)(yjV{q{c!yT=Zlj?y^f5>3fh$y0S*z_83as%$UeKAt8rLu}!d7m~}
O1w)yStVjO*Xo8F6VreU0lWAqGeQUhI`T?r8=~J5c7xKhXLRF{#Ls>^*yw`<MeQ{HKV}?mwKo)iQmOqrH^XUWo7L~q7Dqi;<ux2*4^TiWQqgya+O?gZ8>IYD
KI>%?O(E0QeQwqM%<GntNCr0U*5Snf>9?|T6}NJ96K0uMT)1#4IQv;x&-?U*X|Zs9SyWFaacmRP%f1|l4VLvUD4e3qZZ7{6N$V&TL?m)jo(#-JqhMYMZx_uS
5ntm#=V*D>NvpN_|GLI!U*G#U>zpVyg;!Nhv7eu#@u$aP#_=_Eq!(>{$(}LocdxU#Oo5WC!*tZJoiP^H9nIB!TE8lnfFA)0$)BfPmnainm`a?sJvk8PW#zA+
KXJ3UF9&1WCT<Y1L{tNnYj-x3<Qh_IKr0OP7cYiFVmgr#@2Qx^^I!ZZ|KRvs;Va%DK{}S!Ssm8LJ<6i5yfbbGFr-^$WFzypy515=mzyFNgkwr`XrcN#;1Pa4
>)mgPvKxKyLxQj&kIP1rUX8_q!y{6Vl~&2|&57Mmn@{>yHVH+u=|Gj2_bH!rP$tniGGSK7&a!+Mu)@(3<!Cq#>exeEejGer>{WyF5G&ak60aFMOk9a@l~IId
88lG-N4NTG5D!jk)nJc=gcZ6N&sJa889|zO6Sm6Bn&Noa=7hdEQZZcr#riYV+hqMrICPTpEX^-0PH1^Ue!w$y@asMc{s?YJ)5=E`<^J7_p$48W>^#LB%;Xeb
qcs!Rfvk|%`*PKYwe~k*(^~{amqxWT-o>OPpXy|=U_atXr9-((cK8W&dcVQ9kT-#~OV#;#yQa7EzN2D3QHLv!&r2IckLaGn)wzB?iBtS&CWGXbL1Pg^xlP*J
tHv3bS1P$UojqOOLo9az&hlHaV98XJ$N7vPnI{tKkS;+@u4HslGs0iKcoY^Fj0YX9AfZ&LZ*<doNwmiXR<#KxBzY&)-Lx{#);N6w6qdk*V(z-}_TEC`K{3@+
EFo7kR|z1)$mI8lA~DZDdEkZZyUkivP&)u(X&EBA>QjYoCD{N|fS#&-rPqm{Kl18BfT3Xr+guY7;q(YOmO?G3@mrt!Jvi2w<bgQ;ipkA*<hT12R^|n;5R(ri
-_<>u5GVQ&%!zqbbKy&B;~f-7JiG;tYzHdw)DHRcUsB6N39-j`m~S=y5E(SI)PsTJLJ|R1G)2j!-1OdA;CkbB)F{R^S!Q}~W~((U_-sl~KyEoh2r6Eqh6*y~
G^*C;yuJ2qo)3QHODuU()|xKKPm2nmuFnrglkV=gP$%b_%vtmGg7Mr6`t6;{`zGld?`}x(TT78c2#2DSxmm76es($cUpKV_&h(m3p2SmGRLaPu_(2YcBq1*@
iYpopRKB|+1$Yz@3W@FsqC68m6m8O`?H?bvXQAbPOj5!hUSn5n&#~bgF*LSjO4@|r1>&5f*o2rFr<3Cw=McmH$ulMXFgoa=Pc6(0(2$lVfz18k*+Hl1`drbu
3M%mu6wwiIKUl6O@&J6esD!<=G|uY@)@OR+O8&WOY}cv_sC!bxBF$dCt?Z|8SsY*kk{v;`m7S+}FN&ZYD%MVd?PRQTbedwI@Nf{T0`MtpXR&G*R1Rx?pVC9(
zQFYim!y<?F&C7PY*F<b>3m->K^|XX8WyU-$i_5PWGC3R*o*01?iH1YVc;Ka1xf#Wx=|udDEE-F^goY@-AN4Di7z~hP>$uqj<fO$b=($=j@`G=tA}AnKZI8>
gq`GM-p~mr!<hqho>jY`3?vn4@U6T`j^CYZv7^F24(`=?3GR6H|3LA=ChvJITMBvpDwQbi6;?`Nb90O?IiBu_$OWwDfR-dT$w%Q&s2rV&8a~FiU&lZQ*qQH5
f7((2CPf*UjH3N7`~<0>R6zpopY;P;aYhim=oK)wzX{D9Kr}S52(@2R&#30I*9{iuD;INA-Ef76b4MKvDm~A~jsKSsq)_m9QQ_aeKQ(@!({KKI$jLv3aAh$g
ZH~24yy6%igBniF^7S9_GyoTC{Qsd@LkW;jEG<hZ%#wE$v6f;<f*7J^)EKS5q~66l6jg!iLdF-_p)tmwK=!Jw+sCS*M8iF3(P9dGyuMFG&`OBs2*_GOa%Z18
0&(yh_A#P)1jeMy;#GN$UohD|H+e>tQj1WA@)RGWm9unjEvzmlkrdK!u+?QsjA<uNR{Gd&KXS^A@rmvr2Q+l=RZ49!qeg<i{@;2=$4hJxE!(G16sFv1D5Vd%
i&))X8BON05lQOAeF*eGdrVpg!jR4HbLlIqNP`sPk`vDc2nhvOAa|67Bj(&<DJml*0l}c0%^E2^yW`A)fD9_fj248AUTm`zkec(s8HnPaI2>n6ReK=O^&u5U
ynTYi1Q57aF`BD%^VXz1<|P!|f<nOy<(FulUStQXEWGDl%iy+0+xbtCH1JrCD{*fJmN!~$39_J|^zmOhfg)Sl65ZJW2~>Xhkt3cb=P|6j7WA#G^_q6$a6+XF
^If<~0?m9FO*BNcfp@c3+s?4w0ZfL>!zjhQnLz>QGW0@g++DljCtExV{I&k;84V8~S&lZ2>;_a>^Cs3|H`PvsTg(viRg!z30%=aQ`CBhkwgjX%<R~~AGs+iC
JIShwahq6IKmG8}Po9S{DQIEXc6q&9Bj8g!5oB+?QfJ&FO1+o4Dej+sw^6>?yCrUUn5ivI{72d)*19J@(xZz{(9MaD+7yBR?_8WE8~^S$WLV-p(tNz7_U}z}
C8ScuvxghhjJ)nU=}Ku>1&Twa=@>TO<d7d}KqHgF#hmUTV#r}{R@BjX#NC#oufF50MoNuEg3=?!#uaJTN(v7~pXM>Bo#0!A^=T16?1uE;-;gBb>1}?OWDj50
j|)yy>z82E*(l_$t{WI<^ger$h8YN*#yDyXTh54rUIsS)@BkK;rj%#}9pJ@H&QSa=mpU$!>yCWaI-!9~ne=S<CiOUsoD|@)ryCuahH!M#YpkDecuLF+4wj$8
+|!v7XBY#sgN1i7i?&B;DCN@K`5CCBz%a%7BO0HN)EmUbzZhI%fbq>b6DM<S!e#%t^Fv7A+1Wt>e-4A+lgw0>hVY9aJ?0XM@r4q-cC2LpywnaL1bR}MeXU?C
QhYY})#vARYAa%Lf%qe#o9G^x2t6~ahd{<Ve|SBK<>qOYo@xOzb)J<`ocYJ4Xc}t!*9ihPYIo6Xq{8Qqpd7c?3Y^IG;<AQY+EyrH?yJnbwTj@qRNM9S7Kt6)
o>BWMJ;+Y#LN?Etlo6Cgbi<VPa6t=!a>ti!wYZJKgvwp73DM#q#avvXL}8FSD{EK|WDmem+;r8B_GGeB5T^(&8pq`aSZL*AScX9_SLM2lv=l~pWs<n7zikTS
k?ZWKbf<JMsbd3|8dcMqUc4nM(ZpEzf8{2DzSAm!_<|;CUk}621vtpY%flPDi}6$(7HZpP`n#kFYZOJ%0Tj3AfP*Yy;y!Txl(Zx%WJlzV+f>TJq^gaxp@!|(
oTtBqYlv_f2{ORB0HNYwz@>X8xX7_MWo<VYlyrLP<w3dx0LUh<#PpO9R+OAS%2k4UI`mOF&=0&vaPeLqs&7-PWiWTYN4SW-HXqPw2JCVzzFr+jy$n#ii}ix9
hiw>44bfJT-Z#IpL2qaM8e2zS?eZDzxj%2u8ui*tD+7oQEoyhUHPUM$Y4#j$@4|cmD-X9lLT<i~Xz%4r{XW#=0dH$w1#RziJWPpXGW_QMdycQ$Ju!k3Zrc0$
G-Yh9v}>?j`Im)C!EppYk7H&%kwxO1(6C5=(=4e^MaIWr@{FG&8qD+GFcHJ?5QuMRn?u@fmbhhg7fb+vnheLJoxLc7fMGviRgYQbX41bEn*J%<fn!z3&bWa&
tN-Z<N4xtc5Kd|in@#0{7_w=3CkAAWJ|SZ!D70x<5kU(+QDCbDU}#Pk3?R}0p#ZO23S4}?!J7;Kj3CDwaygJiCUy<rhoP6e5(JGfe|8T=4hIQfl6#=gMlkT$
ZzGrGhl0&5Y)X^#>=sSoHr(mBk1_VH6F>zz*1owOC^R6e)~LmzId%EzOXPxSQ2w6OOU+>o#&(lP_KOA~@2@Od4a~7C#<zU_gtukGE~w8D=refVz<HVFopQW6
^%whmM@Ox(vCeEkz7yzppX3zBpcLbO*m>y1V`i*S8RRO7<Np+WOvHoR_%`p~lLEQ~rdtz7>{PgOSLVn<RY&SE{CGr`(2(UdJt;Q+;OCAW4bs;Hf=-LV30=Uo
)FLh1lV8Q6+0N)skDo>ixgd&nR~K`j0<vhDYo#e<cO;DaCGm!lr5fJZ<qjxr6z-`ItfSaSDSW~Mq16~poS%i1+TJc`%{U&rmk0#8p5Z=#D#;@vRR}nBUP<MN
!3pZRl|x}uM-9in<*E)s;b_)E?XscT+TcGXtp28t1aM%oId=uB3e6%>kSNFYozHLw>(x4Pu6f#~f49LL{j~WB$KKTs+k5v#HF+<=8+RK~dvKf3*t4|gItnfs
Qu3Du>|2P*FE81JAQl8Ge2>U;w0xE@`H=@KAryFk!1}W1RnwQ}`+b@(bmv0cg(CP*DC$kmc<lBzvajj%*7L`Ly;OxIO`!b0GFG#j^;Dlmi2=A)CNOBkEwYKt
nt*B-lW3#cniHercXo|d^t*CD7+suL$jH>$TCUSD0?eO#rsxfe2=Uf0!e3<!M9r!Ab%QuO6Rn}%TF<Bk6AJRR^<zgHPs2xgdm0F*M>F8=2m(1zbz;)u9KSjM
f;?+ZwVN}h&l1ria=_Z2y5f})X1NW8g!Ga-^8vss3ptGhX+XG8p*L+0{~1yhA{zyb=spn2MaXS^DVg+l<->Gz2~Zc@%1OFm^y+W(!gPrI6;M*BKvbx!^K3Qg
n+Tz3=6UNOD}}VIkUMcgt1$k^qp5|O8yRaGMmdG<473@}o)}2uupsSV;W3Vl{>}$MMD!oZR5<+=QM~X;r~u0Ht__JRUB!N#G0n740wi30Wf^N{LWF1chOz3+
k=P#sV<)C&o-9}ss1z<EueCCL6o?l5bSX|1MK#g~d7xt7y}az^>5&nmIGTS^De@5NjZp`Tk?BZJj(v~rm~&IvfEEM@T8*SqL>F=!jX2N~U=c^rI$Bk?^UQ?W
N|6_I-@5Ctx?Q)?pf$fOd9$kD3Tu;Q*d-pNiDqFxrIg}9hjgv^qQb?!)^57k3(9dTqZMC0X`0V;;&lg}6XwD3Da*LZGazu~=2ba|LFs%EJm6G0Q@4^YYd(XX
iP(A`>X_^t>m&>WYPcWL`6H^TtQD=23dBN&Vs}(eF$Am+=f+DB%L16s6-1e-NC*|)!R1{8<Ep4Z;c3||eaPUN&ao*{g|y93Q*a9+H)^Mm2thqWjK(Qs9>`T<
U0^pFf!ag{bC1?VEf_Q_C8(A_zl3t3pxIZ9Dqu)7dk16&E;(w;tUdS$I<7%Jz5}O!d4MFGDJrjAP8n_eX{aFAG)EAxfkj?p79KfnhZEDiQ%sX!69j@h%#yxx
Fg~H0kZj%kV0#agY8kwJDwJqRScZF{30O}kk337iE`sOMl&C;7thA_PsoKI(JG2d{w<BqxedNG(Cuvq?eae#6@))*0bmmKKWCc=j0d78r7D$c#<4~<I&Ef}y
rSHkT^i9VF>hSl8^6naz%NtJZyd5>39J~RQ!|UbNf%b|CVMvCB4?+%D;9@svA1&8i{nuPGUa7aXe;;`2gpqXb4C??`5q3GS=i11~PY*&}?*<0Rhy9&)VVK>7
eX{5yCwwl)kt)q4V~RY*a-l;l2eJ)<z5R^M<~r%WTnntr>mooeKmGGf82K=~v-fZeGmZl?YK&eXZiU*|rBUbRc~9rSCfR{UMR|geq(kC(zv26}9pC8l96?R%
*YED_rG`1xnqQkQHic!kvp$%R3o2uKJ_n-OKg@vgDVcR{m>9Nz^eC%l3I$nrX}anjHqD@dgiHPaWFHCRJ@rD8J{`RExEclH2fg4)f_LPCX-0V($!INh;2K#y
E)?qm;(kBt#FA17MVpqpS-fDiFI1p1lcUtdW>kw}CoX7Uup`!dvgcvW_Fe3N1>Z1n7T}wmOTnk!=@nHPZPZZ!X=YLQ0kj<Nk?jgKgRD%FIl-*UiKxz_Rf&t!
ns2^mgYWAzw+-DR1;;Ym6!(A6n;NHqVSy4-+Uz9{3IBM|oG|hQ^cass`?;0-T~TA!qg=w`l(N7l)SY-@G_JX*$&28$4;j638d`PcBl3E8rv&7t(O+`e{)-O&
)(#OK$tj#QGU(23LOd)G`nqrdqZM-PWF5&Az6PRv?--`;NDreG^YjW*!Q6Z^zhT<+v_{1^JqNs}%7CgX(ePeeXW9@CNiRHuK|Z7PH;VppYk<^+SKPvufX^}z
na-TN&$9mwc7EmxXt~G&l{lmcc=to+=!~CFKQB*?&AMp%RQeF7ejco!yPE|GE{td0VGRrD3p`R$<mYCle!N2&<8M@s3wj#2vU!G+uk)u~5jRV$k2*b3tvO1*
<`>LA63(RDI8oJ~fqPLc$;RP2i+KE|iR9iuZw6ESM#s=Ar2vQd8c41qYr?H^M{?hAh3j4Jjr7y6h#%t+YHcJY2qM>E`O>(+w$z=jzBb{_FasT0i&(2h^i=-C
0L*%I@hjnq=Pp|Yra(Hg8Pp(X!>(bREfG${s@#o~9kCytJ<N!ec8Y#6$F!}*tV+$W{du`ZYbY2n5vN|`1d)A|UR^-DQhBr)5!e;AZ|CHj3+QoL7X=ovZGzVp
irmHNfh(4VQAM_wGeXB5Wsbpfe1VoxJA86i_dLfSo9}ac#9WRjkO$H#50O^baiWK%sqCxn!ND3kzlq`yb;2(;?j$+ndi^};sGQ>5h|LY_l@LDMQ}F15?ymku
a9ID_oF#}d_x-5KvxcN$m6LFVE?y_iPKR5S{0x11c#M52Z;Wvf0j*7rCu_qXx$7iU8r9{XR{f(T6Qd(r5JbO78Ue;pLQ=on%uB~<d7?J$aP63#=D32QAu2%5
YB0vc$DkoxB-=0gdivJ<=IwT>s4WV$3A?GSR!<UNvY*x3>;{2s9Wc~~7K&2~$P;#CNU#pyDhOz;Al>ma)*@4nVZq}V3C9~xeA=ToyzqO>t(^57I#zXzsOk4V
w&%_XN#G<iZLSjK6kBL}>=FguR*HHOqNrhBO`o-`9~As`T=}Afp_8)VrCPZBnrtHFKYgFL0~7VKondI(L){QfY7B*$dmXh%JP_FJN3%Q_zAtPM&7f0Lu}LgD
IlMG31xqWp-KCQV;xwz{s_w*u6umMASQNDtwGHV|zH%EKM};;+aG?el%6}~wTgdoxzz4*gRy?RM+5&e7H%y=Vr_19Yx);pIU!k1#|6kD?%Cowp$Fmz?QDW~~
Egqyt$6I31_O3;#^jcZn5OJrAqb{S5g10p_3!C^;|3?g3e7niQlO7z$vHYWJS)VU;*L28(0kUo}8Mm{q?y1kaT?=nyjrqN~Y53ioHDutWc2puw(IL_2EKp_4
PMXqq15rEWs|(_zC!mh}m1;^F(;wRLsBj%`Vw5SkxhJo7$tzLzvk0CbK*-0{OuI`1!++F27uoKhm-bJ%nr+^eHp;s&nf=6CeBI&h*>HX5bqiXZ1NqrMIiLi^
_T9g8w*xDhXk!5%^KQgleZu)J`<BXB@}LoHw2n%xZVm1M<%Oenn^JHoeg{w0J@xmYe{C;CEIL0fj57<Uq>AafHqm%JJ?VkGQ!H%P1BMUOBgOYpyGYtJ(wWG9
!Qg6&?nM+j9$5T_AC-dEp3>?81=7^}iD%+};}zJFyAIYzd%fhqkUnsT7xC9%Z%LZ1F|&_sMI{8zK%9W32};`Z%)CD$0A?IK$Qx2V&BUI+W&ywB+gu}wq3*mX
E`%<?PNxG7pLE@T_U2)HV{*);55JnC=7O1YRJ<!}(Pml#2BfDLM%FNhSc@GB#)`9f-ES!e93rWR>S#>j---P=5cA`dEwvL6hfx$r{?C!P_$vhU^EDs#b$XKQ
{%Wn(Da+$rVXAT$7<nlo>9ki8yggUEU2Ro;>SMs5%lzp}cy)eKq&gSl!Z(0cpGes8YvS=TKqfMRU)ReAHLl1Pa^eV1<s?Hl2IeXEcwsFd_?z1;){Mj9?{3^K
WQ0+EWo<HzY#WI8O3!CE=*CVyOAEmAoZjCRUT7L{W=+tuOtl~zyc?fBY6wj;u{&ao!_-2s#na@RG&h739e;kFZk7kzl?b^--AoX9A21EcLJXQCHULyAg5Yqs
_;tc;H#~$iBW+Brr`^x3ti0NJ#gaThIL0SpXr#0-0w}9}>+k+CrZ(#NwKOD9!u-JBN4;0inR^OcVaCVdo(A+7Br@K}#v@aq<PywGmWb5^L&nz@z8xC0gIS4k
lrOT<v4IK{V6R3HYD(>KaWD3L(;ei_ORW>?xE%+9;-gbz`g)dmC0MRCmfwq;xSaXI!*3a^Spud_UBcz`kBxL}wYi%}459?gey0yY%xlVY#onyV)wn6j<DZSe
;?E)LTX?YvBe!uT&bi>TswY-pvy1`Oje7|i87##I>5b7%B>b}V$6_<yNMJivL-CBv%+zFcs>vK@GFgP~Iwb*gzkO%Yi@_MmBJ-+B9bo2d+r{V^e?xr_`~0x*
ba^TE14=19VEl3xX+4q`k4Ml~pIXl8Oni*M-_W-<LCTwKjM<ZERSk3gl>zGHxFI27hV$zubJ*iF&5kA2oS1KDHmR{FG>TZfOJM%0J~B}u<Ur%J7LxJ6TbQwO
#S<rTzb49}k*y2(_F7nyd-E4i;n^Vpd4oZ%dhu6O2b{wbf25aUB@TY-N7}$w&mn5^m~)yeoo(kNH3Q9sPlg=Z^WwyXR!gln!>^dR&j16M#>N{qCy9zPE9?ws
`hB~M$(=Y0k{XA~ays*3{6>E0H^0ol>H`M^?otgU8NgVZ%o=75c#6(CweI}5Zh3=a3Y(X|pE_AFR$6V|+TdLPzg}CdX(-pb^vDCzqKg`Xv4#ai;Y6MSyHig6
wqh+*wS0~_U~?7QPkLLpI(dozSJ{1y+FN`SK=30iZ-cJGxl1NlWbXHAK@Gjft6y=LB@SCPv_tHc;6Vxw=hi2<Rb_mFsmAfuJ|}TF)>_1OM<ZaWrmHY=*42m0
{23eVV~p{L4(&PUU@Ko}FSWX=^Q7yBdqbOZA^YLhTk`DQZ+Li04YA;3nIFkiYrDjAv28eVxnRUaou!c;Eu}uHNq+&RVEPe~-8bZ{n9?H64GIOTqofVg571r|
dD>WH6DFs}$hjE??!ThLrbLo;sZZJ~hnI^m=@Z@%6-0w?Oc6ee@*q?7jX{}(Aqpb-L@Ac~woer<7}SO@FDWAr%I@)z@7oe)F2oH!ThaV4_iFntK)0+L+r3c@
wjf=dtJIQ4iUsF*My_|=Np>`I^}sGL<n6pL&O~<Lh#-!F1?`z<3{2ELhLu}$HlhV0MzqPouhN8u2b8_q+)`}eA+I#emJ(b$uZ_mIu9156j2-^XcB&iIY$lnU
n!LY3_Q;q=(AIYf-S9T;V!8YX`^CX{Os%=X8dI3CB2Mqb{MIM6qa&k7YT;Q$BB>&^=(}ZbooIe#OWsS|JjN_zD(pRsT*76e6|BL*2G%f|aS)QHmw=F1dS$EG
x%~WT;SBr%vy<(wJ3Y(E#T=nmh30U$EPGJ%(c8&z5S1mh>fP1O`0Pl)Jn65ueWX3>{FM%%P+g4BVCUYS+vqt#nXQ(Y@Y{xsRsRq=VoZqhGEuiq*Fc&b7&>bT
Q*w0l{~|`Gcs^|r4hIu*s>|k>l$7nZDk*_UFX{6=pFbXbT>hu;iU1Z^^V`z{o}Gut0f!P3#ze}&Ca8xINrNi*Ap5qe@mR^xZUxIC-0<RnXQCz}yVQS&?ua$4
&BkxOYz31Ii|;M)(2B|;4GQ=TM;y`(>Be)NMIZSE`X|;Qx2qv`)z`98(?4S%lwD8NNSMvV#2UGoo;P{dpSg?j++FMX3*O$^3Xay?IbS7{;R*D*MjJJFc%g_0
;~X75t7i+U&W#YSKyZT^F%(K-{pmrhI*5U7Kr2D-WqJkSeC6v<MxNGLoCy|>F91(Us46WdB<R_A6A<>&GjkMv4yl?pY9Gvip?X}7xzVRIE!M5Z<S0|c<+z#M
36^M^a_apOPC?zi@!vq%>Y2+yolsZv*OdfJt*DDbtt6aY*sNr8IKw=WR6eXDH5>;nBg^NihRj(;_PE{YbT+n2cSiRcbK53~RmWo1#Sjc2;1BUz-&r_nV?3T#
f1`&h?%3FL&Q1-WgqrOz3+S;C`uzX<aVTol3de|Q+|O=Y1M}8prnsILVy(<P)dz8VBD)@C^30p!hL2vXFb{t>?G8n&kap(Y9$&Wip7df7#*wIXQ75csTw7Rg
`pt8#`Jm_D@j#ncWAKx?hpo<EDP%$wFEHW@Q5mssizrO&#{zedKDEY*fc*(0rCjh-j@B*8nGEqn`2p$dnsat=k>iD&N*80H6!)ZTnfSf{eSh~Y63{!qYzxD&
pk6fz5Y=}XQ$)wKT|YW4`B|n?6QN@S3JtW5<5qCy<M02j_40HP_+?FllRd-BFWV)Cg~IO*ZYFDECmOcBZ1kL#p=lQh@6k<^?J3Qo6dgR-N>7?T3o}qn0Ii6K
`aOJSpCutD_BmNeU*XJPBlcnhyjqj1NQ?oqQ?6ou4bd=3Kp*NKEDg*nfCZL7Z|Pc6Y_A=40NJOboovSB<Ny4<ZZawJcp?u6tF#t2>P%I$P2nAr5b<Hsq0-)C
)zJ^T-tGz+CT8It!h_z)ymtpj99OOo)~uybc`4(@PFnS%0itU7#Q<PCm)WHk>$L4;Q{Zd&!9Tk;y>ZN171X^QXe-wPplp!I=SB(LCXp6NbR6fBZ1w?fuT|WC
n#pD??shB*C={?&R}oufx_HpOFhQ*$rg2{oNZ~uG=sDw11|CCTmR;q2@~<RCSWJ>)RIoZF#Q?|end-a6=snUL6n<A;lFubX&!8&uCC`lGI&@q#EcZ@Beh)u)
b_L8NWK_vsT>mzrkN$0z&J&_TGGh8|rwiOqYa)xfsaUlQ<MyDjf0cH0=3L>sPXlpqJa3#_GX&|{#PHBy2Zurr)V7QwiB3P(<js4g%Hal7;?y?YxSKtB|0_^1
W1X*JXDd~6Vr`!ExpVA}W_li6t3c!=%I$-0(9sL}d1Zu#7LWdexTpxj|GBRyWSWVEf;H)a0dw4c0PjN<2V}?I>#|X5US>lzMd+xynM^PSyz<4c_h!8y@oLTJ
4jo|)^ufRxlAN|mn-TPQSXy?0v&?0UsKczxYM9z4QJ?GRh_uF@NPBr|dv<yOFSy>Q3=}yeelu!lDd3pl;rm1r(u!n$M3`Bl6%CTdR(}EYFJBY)2GM=RtV1#S
BQ$EdVWZZsF9heJAGA8zk%_o_9jM>b)?aJ7WveZ7lfypK<MGweDu}kIH)bqSnguXR<h38lg?jYK&}?IBjtH&?aE?gP3QX2Cd@?UU>q~!~QKAZpf!$Q$24AFH
ceNT5t=yqfeM%HYODAX^5CUt)Er7iy0T_!xew4W}MbKIANylH3h(h#H%6>T)j@fOhNA3$UsoJ0`eY)QJ#tPwD-N-^IE}et7voGuBs}mYsHMakCZm_kJ@+8+h
a!(7O_PLwq1^l$Yws()+RB9VYodknOpK8r2<*E)#qHZt&GP}q4!EBLq2pAr13(W0EeL~6X?AA8&Qi4n_TrF`R;n`A*ymaIT=5Gv4Ws}X%|J(t2$IfNM`s3!`
m`R87V0mn5;kpbP^CLJT^!0!h9Q=zZN;@6}=CpYPyO-XKQy2UR__qH=1_kmSM3u@>p#L1v>MQh2xFPNk#<c;quak`3G>S8Olyyli?v94&ih)@V8P>52Zj1u1
wryxN5f+F7rRY!U16aL}#l}(!5O*U-1$*M6gssE63nOisvuXx21SQ~vT^|=|XqL|%L&r_or1A<FWE4*9jLl#R?#E(*J#b_{f)w0AtZHm1&{!Fjlz!@5&wuwg
NpO3XF(T1MzDhdp(NMJ|*Yv&1RqVflqNjST!4{nMBiEXa1_S?Zw2qO*L#%NI3P?T%vh72m^i|_W>bXj$JU%hugW(<<!)BFyjF-2BAY;B-F}q@7983PY`HL;)
k@n(~Io@^<KD9>rL0s~Es8@06F4~?T_WE@E3OeG4jOfELA=FTs9U(xwxP)1ewbS46la#Uu)6V_B8RH~tl*SX1FtUQ#hnkDec2Oy_Ptzhp4S0*OFX4g2*{@`0
T{id2X*O$LkO5xwv?Sy<L{k7329#rNAz)!Kx=j{dkLOEBYd!y!X@?b<#V3W3;Njpp%y)TqenN3CZ~+U0ur~F#180o~VC#*5;d1Yw;m7Y#3UzbbY30=RHYziE
&FZcLTlUK>8$@`pD@0T3env0m+B_V}u7w4LS#}+?`2%WdaExf7PNibJMpG5GGqEsijb>lxs=pxcH25`YJF-GNT>s}U5^c!R_!_#)jXr(e)R-S2FUKsL`Vd<&
^A|IoZggOiBE_X<v6zn(rCw1@RddDR)Oo}u)b`*?!cTh4=+-vvs22DCFk$`iW-k5r$U6Gef6?@VKLhWlywO@^Pd2^z@rKFa?AqL&rOHm_zQ@;*^m(I7kb8rL
3SPRo{8$i>%O1<BM3%%qQQZw87V;@54TP~Flf(q4<ZI1IuhvEmNqBaYKlR7%Vcer4YsrS80x)G!*6(xyVoXKr8<z*9W9KrU!}x)xEq-)tO?{&+<i}hgR_HyK
SSO@~8VVNvcC?0YHX*ho_EwD)Ctd{Pt#KSe6z16~TA=*1lS=>pjjeI$NVQTCpb<lc&C6sBlaeZ-_Q4|397v?ZS~fmn;XmiS1hD?4`u<Jte6t|tcL%Zgt2dBV
feT<RDx{r6nWUmBq4_rv0WFkp$`4n2QJJpnbb{UaYp6hjJ8ZvE9r&TyzV{bh;?sf@k<6oNqc2v0bGJ}m_<>@#3oCzCzK)(U$b<q;2Rm>=uO|ys+|>;YPzngg
BbsGr0pPjXUTSj|=<4@5u-P*70F$e#3b8^m@fCJS12&b{Uh1;|GcsGQUmT}lD)zGQ-pv@u*{u>gy<QUvj0TI&m4$iNT*RjI49Pmm$}kw!{&JL@a4}{!Gm3EL
8Aa1`A72{w!dAVwpmHw18_HF}!fZvXwEo;WldAxGh52Gp@$*{uMhbol<bgRNm=pCt!Tb^8q$QOp9h+sgjAt>wkrJxr(WJT~Mx?cY<ho&jSLpzHR*ngYt^IuQ
PnDGrdl4mJQTCDsgA-R#fQ@oH&_WiVK2JkKBUa>s{)K(>MH*4Xgm`rzS{VJ5dx;(NVT;2d>Xn~FIf8!xREB-*35KdyYM)dY324Y01e?A8)YLqy`7PJE&G7x9
%vsBEQJ4e;{?rEop^s9_ja3{$Cairs$l`omoAE~bV^pTy!@)$<co7gsIZf2m#Q7YUNQolp#k1UhPAx3troL=6ROj~_(`j9_N$W_YhQnrO&9v0}sKy~vTcY2^
OFi9qhz+@iqdev>IN-qFH4-L^m(et*3#u|TAWSS$qdmQ8L-C`OcVwn;P6=gMO|{?>cfd|PZg@)i%gdx7@$UZlEV8lH8B2Uh3`IM$?6Ibi6d-DRgZ+*${-Npb
Pr_u+0roG_9)VsG`~%kH!+X73G67ABUgg?}upEL07zFLdXS^hu{Pc2(Lf?AU>x5Qr&R}$EBzi6yc)bt>{PhigY?!%*X>E&{;HGa&_-;a(g?vGzj85Mn`InZ<
Mn52~FxzXYnq&iN)*&EL`_{#5foG!S=6@@%b$1V;vz366mOXbJ8kRS({08T?BcTZmn%^aOW3P{FDxRHMLa&1G{I2zZ<X3LyS+3&5+42cH0V=QR^d(T|Fb3a1
OjELxfFifC=W;gcODCMi5Wp-i!Y0#EgWl(M|CUTHtdBMaOFe5YUXPlZypu8q!^>`TYjy;Jj>D8T?0LVUS(N*WKENyln@l;|XKOn`_S5lCS0LXVdxktIJ)@s8
%q+SF)U{cs+9LxYo$z4xFZ}E_*3s;iZv?@(Xm&}Oj=X97LF7E!%pMv=Na^NE6PgWkXc>`j^Dl=5%4DRPTa*(|gVfP9t!yv96|9WPZM5EiMS~<S9evw|kKg6m
xg8$!A|YaCP*qE>oOA%-DSMGzOb9#YdIxUr`)jpabGwc!(`+ZOMGtX`wFk{eG<<D8R9DWvh|rpYUe)0=$4NF+l8ZefuV*8>V|rd(Hb1(C*gKp~YPAWwY|(-Q
mGIq<`wN#-v`AO-@e-}84RDGIfLUyx_jTG{_%>QM7<kx}%`iHD+nl0EC7a^V`SxO2Y^QBg02^t%Q_3$@M3Ut1=D#)`Hz4nl7Bdj^7?j{imyRb#TLD&nomiHk
y@Af4R6_%obxBxjGYQhZ#M+J7!)yo9o$N({de;LFdtn$E;Qv>8Sry*0w#E0obrw#e1R>XNjqg%TO$HVNcQMa%s|};>+naJDB*`={n9IfTn|b8aO%1>*8b%e*
ykXcIVx+3Y_`$s29u+nPjJ;d>aonpP(!ek9yljfBdI?>_Hym4&xMRsnnbbM0GX@4mAcF*LigDM#-yM=FPT8bZoC*a7A8Wr`S-D3k3UE~8QQYA~gW|`mMU5F+
vR+amH7M_~jiC^JKtvo~^0ce?<@?>di)5#qF2-52DpkKwYMNeBA-mbmQ1~Iz*YXeBsc?J@RD{Lnd=F|Va;3M{_Y>3K{hDZK$Tl4;)nT3)u)H!+`%mjHL5rQJ
7PcKoGCJ&$Zx$m1$W{Fdh~j9_^Gy{?zk(*0CK{a+TkUGuJ<kF!b8bwOvq{GpI?Qtm@}_$Ig4;nt63mTk+fbPPp4Yu87sx)=N6Vq-RMvT2`MYuph&a!jbd%g~
*-_LknN6HtrGhO+OlxLqZ(UIT)#m9Ii0WkeMgtmUMr?ce@T!vxjr(@HL`2&u*U@81F4f%|uO5>UEX?^1Ps&fl*fhh582wh;D@DEnOg&jQp3PS+-l-*J+YQSw
wQG_nplzz>bt?G5T&bnCPash4otjYAKB*eTbq`cx$hKk~)BQYssrcXo-$Xph?~quGg7OEg_|y6YnLu&wG&?AHG)rpU4rhipc!7aVA{N5|t5={#1|$k?-Q$!)
MOzPb|Cb#tV|>b<EMimoxMia&1}c`7R{5INd9;TN(1HlvxB2C>&JEIL0N@BzY6x$o_QGfJV+-6V<1KB=;HrmhF-#Blg}%Q1`{hy0_SlQ8nkio^f9wv$;Qvpj
95F3>qvoX~_$N3xD6%X83Q$oO{@bOLGJZj)=eziNUeU|r7!ET0d0P<o)N}=>Qr)Eh7HbY7(2b;}^*#o|*$rSQkq*#d(JgKZD2&OlTIm2MQJA^pFH=Ip74f@b
0zxak-PmT=O^*|*ip^~2^Uc4Q`X4rIr`moOIVcp#ZKm8#oI&de0ybpaN+z7j^4kZBG%VP83~T0o$Zs25{bhfc?gnFEl?>ZAc@5zw`k}#RYiZJcw-G^@I^^=E
uqwLWnNarutc`&U5k`iXeH7|O7!Wg-Rw_?%NwRtY`|);uUB0G<jst);g^A%${LZpROlYqC-$_JLg3Sm9K-e~mu}<Ji+qs%S@fB<G4|h}a(~hyitSpY}8MmBd
CbINM%9gkp4~;l!P6cgA=a-6`tJTqwAEgj?UW~y@?o^HH4tA7?HA-r1c8$Olzz>i*N!x@*9=A?$5fYB611;Umdr;1*jculxP?8fzaH8x<vh=pY^8RuXer!hP
^$wTZ;3_9h{&_%UWoe=SX_^(mA4-n9P3NNQ6mexI`BFSEI!(~~cT!+-F=YYuPLVrI$^ZZW!p&S3r%DXG00EM@1(f|5NbZ*LvBYQl0ssI200dcD"""
chunks = list(certificates())


def diameter_nine():
    """Exclude height <= 4 or undirected diameter <= 8, for any number of labels."""
    from functools import cache
    from math import isqrt

    U = 15 * 2**18

    def ceildiv(a, b):
        return -((-a) // b)

    def check(ok):
        if not ok:
            raise ArithmeticError("diameter bound failed")

    def upper4(r, f):
        """Upper bound for r T_4(f/r)."""
        check(r >= abs(f))
        return ceildiv(3*r + f + 2*(isqrt(2*r*(r+f))+1), 8)

    def upper3(r, f):
        a,b = 4096,8192
        while a < b:
            y = (a+b)//2
            if y*(4*y*y-3*8192**2)*r >= f*8192**3:
                b = y
            else:
                a = y+1
        return ceildiv(b**3*r, 8192**3)

    @cache
    def upper(k, c):
        """Upper bound for U T_k(c/U), using Chebyshev polynomials."""
        check(abs(c) <= U)
        start = {5:809017, 6:866026, 7:900969, 8:923880}
        a,b = ceildiv(start[k]*U, 10**6),U
        while a < b:
            y = (a+b)//2
            x,w = 1,y
            for _ in range(1, k):
                x,w = w,2*y*w-x*U**2
            if w >= c*U**(k-1):
                b = y
            else:
                a = y+1
        return ceildiv(b**k, U**(k-1))

    @cache
    def fan(n, k=5):
        """Integer rays, upper length and upper support from the younger label."""
        rows = []
        for sign in (-1,1):
            for i in range(-n,n):
                z,x = -sign*i,sign*(n-abs(i))
                t = isqrt((z*z+x*x)*U**2)
                r = t+1
                c = ceildiv(z*U**2, r if z < 0 else t)
                rows.append((z,x,r,ceildiv(r*upper(k,c),U)))
        return rows

    def fan_sum(rows, n):
        """Lower bound for 12 U times the negative second moment."""
        total = 0
        a,u = rows[-1]
        for b,v in rows:
            if u >= 0 and v >= 0:
                s,t = u*b,v*a
                total += (s*s+s*t+t*t)*U**3*n//(a*b)**3
            a,u = b,v
        return total

    @cache
    def cs(t):
        norm = U*U+t*t
        return U*(U*U-t*t)//norm,2*t*U*U//norm

    def angles(lo, hi):
        c0,s0 = cs(lo)
        c1,s1 = cs(hi)
        return c1,c0+1,min(s0,s1),U if lo <= U <= hi else max(s0,s1)+1

    def paircheck(k, n):
        """k = 1,2,3 for the pairs (B,C), (A,B), (A,C) respectively."""
        m = 8 if k == 1 else 7
        rays = fan(n,m)

        def visit(lo, hi, rl, rh):
            cL,cH,sL,sH = angles(lo,hi)
            rl = max(rl, U+lo*lo//U)
            if k <= 2:
                if cH <= 0:
                    return 0
                rl = max(rl, U*U//cH)
            rh = min(rh, 3*upper(m,-cL))
            if rl > rh:
                return 0
            if k == 1 and rh*sH <= U**2:
                return 0
            if k == 2 and rh*sH*25 <= 18*U**2:
                return 0
            if (k == 3 and rh*sH*5 <= 4*U**2
                    and rh*cH*5 <= 8*U**2 and rl*cL*25 >= 21*U**2):
                return 0
            a = min(24,max(16,(12*U+11*((lo+hi)//2)+U//2)//U))
            rows = []
            for z,x,r,h in rays:
                f = min(r, max(z*cL,z*cH)+max(x*sL,x*sH))
                if k == 3:
                    cap = upper3(r,f)
                elif k == 2:
                    g = max(abs(x*c-z*s) for c in (cL,cH) for s in (sL,sH))
                    cap = max(f+g,ceildiv(8*f,5)+g,ceildiv(r+f,2))
                else:
                    cap = max(f,0)
                bound = ceildiv(rh*cap,U)
                height = -ceildiv((32-a)*z*U+a*ceildiv(max(rh*f,rl*f),U),32)
                rows.append((max(h,bound),height))
            if fan_sum(rows,n)*a*(32-a)*sL*rl > 8*32**2*U**3:
                return 1
            check(max(hi-lo,rh-rl) > 1)
            if rh-rl > 2*(hi-lo) or hi-lo <= 1:
                mid = (rl+rh)//2
                return visit(lo,hi,rl,mid)+visit(lo,hi,mid,rh)
            mid = (lo+hi)//2
            return visit(lo,mid,rl,rh)+visit(mid,hi,rl,rh)

        return visit(0,3*U//2,U,3*U)

    def outer(D, F):
        """Bound for the last three groups, with any common scale."""
        g = D if F >= 0 else isqrt(D*D-F*F)+1
        return max(ceildiv(max(84*F,160*F)+80*g,100),
                   ceildiv(max(1250*D+1000*F,1620*D+1450*F)+720*g,2000))

    def controls():
        check(3*upper(8,-U)*5 < 8*U)
        check(3*upper(7,-U)*20 < 29*U)
        check(3*upper(5,-U)*25 < 26*U)
        # Tilt by 2/25 relative to -A/|A|.  Bound the W group by cos(alpha).
        D = ceildiv(251*U,250)
        check(3*outer(D,-U) < U)
        for i in range(2048):
            x,y = i*U//2048,(i+1)*U//2048
            f = -x-2*isqrt(U*U-y*y)//25
            check(3*y*upper4(D,f) < U**2)
        # Nearly axial bounds relative to -v.
        check(3*outer(ceildiv(1040*U,1000),-U) < U)
        check(3*upper4(ceildiv(1037*U,1000),-U) < U)
        for j in (1,2):
            check(3*(25-2*j*j)*(5+j)**2 < 4*5**4)

    def near_axis():
        """First-child test on the plane spanned by v and the child."""
        n = 80
        R = ceildiv(26*U,25)
        lines = []
        for o in (-1,1):
            for k in (-1,1):
                rows = []
                for z,x,r,h in fan(n):
                    if z > 0:
                        continue
                    F = R*z+ceildiv(R*abs(x)*282*(o*x >= 0),1000)
                    D = ceildiv(R*1040*r,1000*U)
                    G = R*z+ceildiv(R*abs(x)*274*(k*x >= 0),1000)
                    W = ceildiv(R*1037*r,1000*U)
                    rows.append((z,x,max(h,outer(D,F),upper4(W,G))))
                lines.append(rows)

        def visit(a, b, data):
            rL = 4*U**3//(3*(U+b)**2)
            cL = U-ceildiv(2*b*b,U)
            rH = U-2*a*a//U
            if rL > rH:
                return 0
            sL = 2*a*isqrt(U*U-a*a)//U
            sH = ceildiv(2*b*(isqrt(U*U-b*b)+1),U)
            qL,qH = rL*sL//U,ceildiv(rH*sH,U)
            pL = rL*cL//U
            for j in (35,32,40,30,44,37,42):
                rows = [(bound,-ceildiv(z*((100-j)*U+j*pL)+j*x*(qH if x >= 0 else qL),100))
                        for z,x,bound in data]
                if fan_sum(rows,n)*qL*j*(100-j) > 8*100**2*U**2:
                    return 1
            check(b-a > 1)
            m = (a+b)//2
            return visit(a,m,data)+visit(m,b,data)

        return tuple(visit(U//5,2*U//5,data) for data in lines)

    @cache
    def radius_bound(cL, sH):
        t = min(U,-cL+ceildiv(2*sH,25))
        if t < 0:
            t = ceildiv(t*250,251)
        return ceildiv(753*upper(5,t),250)

    def main_boxes():
        n = 12
        rays = fan(n)
        tally = [0]*4
        u5 = upper(5,-U)

        def visit(lo, hi, rl, rh, ul, uh, bl, bh):
            cL,cH,sL,sH = angles(lo,hi)
            rl = max(rl,U+lo*lo//U)
            rh = min(rh,radius_bound(cL,sH))
            if rl > rh:
                return
            pl = min(rl*cL,rh*cL)//U
            ph = ceildiv(max(rl*cH,rh*cH),U)
            ql,qh = rl*sL//U,ceildiv(rh*sH,U)

            # (2u-p)^2 + (2b-q)^2 <= R^2.
            uh = min(uh,(rh+ph)//2+1)
            e = max(0,2*ul-ph,pl-2*uh)
            if ul > uh or e > rh:
                return
            d = isqrt(rh*rh-e*e)+1
            bl = max(bl,(ql-d)//2)
            bh = min(bh,(qh+d)//2+1)
            f = max(0,2*bl-qh,ql-2*bh)
            if bl > bh or f > rh:
                return
            uh = min(uh,(ph+isqrt(rh*rh-f*f))//2+1)
            if ul > uh:
                return
            if sH*1000 <= cL*282 and bh*1000 <= ul*274:
                tally[0] += 1
                return

            # Lower bound for |W|^2-pu, then signed transverse projections.
            m = max(ul,min(uh,ph//2))
            H = m*m-ph*m-1+bl*bl
            if H > bh*qh:
                return
            wr = min(rh,isqrt(uh*uh+bh*bh)+1)
            if ul > wr or pl > rh:
                return
            mW = isqrt(U*U+(bh*U//ul+1)**2)+1
            if 3*max(ceildiv(uh*upper4(mW,-U),U),ceildiv(rh*outer(U,-cL),U),u5) < max(ul,pl):
                tally[1] += 1
                return

            # Try the two planes, starting with the larger determinant bound.
            small = min(hi-lo,rh-rl,uh-ul,bh-bl) < U//64
            for mode in ((1,0) if bl > ql else (0,1)):
                low = ql if mode == 0 else bl
                if low < U//5 or (not small and 4*low < 3*max(ql,bl)):
                    continue
                if mode == 0:
                    L = max(-bh,H//(qh if H >= 0 else ql))
                    a = min(24,max(16,(13*U+11*((lo+hi)//2)+U//2)//U))
                else:
                    K = max(-qh,H//(bh if H >= 0 else bl))
                    kL = max(-sH,K*U//(rh if K > 0 else rl))
                    a = min(23,16+7*bl//(2*ul))
                rows = []
                for z,x,r,h in rays:
                    if mode == 0:
                        f = (cH if z >= 0 else cL)*z+(sH if x >= 0 else sL)*x
                        F = ceildiv(f*(rh if f >= 0 else rl),U)
                        height = -ceildiv((32-a)*z*U+a*F,32)
                        if height < 0:
                            rows.append((1,-1))
                            continue
                        G = (uh if z >= 0 else ul)*z+(bh if x >= 0 else L)*x
                        g = max((cH if x >= 0 else cL)*x-(sL if z >= 0 else sH)*z,
                                -(cL if x >= 0 else cH)*x+(sH if z >= 0 else sL)*z)
                        C = max((84 if f < 0 else 160)*f+80*g,0)
                        B = max(1250*r+1000*f,1620*r+1450*f)+720*g
                        o = ceildiv(max(20*C,B)*rh,2000*U)
                    else:
                        G = (uh if z >= 0 else ul)*z+(bh if x >= 0 else bl)*x
                        height = -ceildiv((32-a)*z*U+a*G,32)
                        if height < 0:
                            rows.append((1,-1))
                            continue
                        F = (cH if z >= 0 else cL)*z+(sH if x >= 0 else kL)*x
                        if F < -r:
                            return
                        o = ceildiv(rh*outer(r,F),U)
                    W = ceildiv(wr*r,U)
                    if G < -W:
                        return
                    rows.append((max(h,o,upper4(W,min(W,G))),height))

                # Cut a smaller triangle off the positive moment bound using W.
                reduced = U
                if mode == 0 and L > 0 and ph < U:
                    alpha = uh-(pl*L//qh if pl > 0 else pl*bh//ql)
                    excess = ul-U+L*(U-ph)//qh
                    X = min(U,excess*(32-a)*U//(32*alpha)) if alpha > 0 else U
                    Y = min(U,excess*a*ql//(32*bh))
                    reduced -= X*Y*(6*U**2-4*U*(X+Y)+X*X+X*Y+Y*Y)//U**3
                if fan_sum(rows,n)*a*(32-a)*low > 8*32**2*U*reduced:
                    tally[2+mode] += 1
                    return

            lengths = [3*(hi-lo),rh-rl,uh-ul,bh-bl]
            i = lengths.index(max(lengths))
            args = [lo,hi,rl,rh,ul,uh,bl,bh]
            check(args[2*i+1]-args[2*i] > 1)
            m = (args[2*i]+args[2*i+1])//2
            left,right = args.copy(),args.copy()
            left[2*i+1] = right[2*i] = m
            visit(*left)
            visit(*right)

        visit(0,3*U//2,U,4*U,U,4*U,0,4*U)
        return tuple(tally)

    def stem5(second=False):
        """Original root at most three steps above a height-five subtree."""
        n = 32
        rays = fan(n,6)
        check(3*upper3(U,-4*U//5) < U)
        check(3*upper(6,-U)*100 < 127*U)

        def visit(lo, hi, rl, rh):
            cL,cH,sL,sH = angles(lo,hi)
            if second:
                if cH <= 0:
                    return 0
                rl = max(rl,U**2//cH)
                rh = min(rh,ceildiv(139*U,100))
            else:
                rl = max(rl,U**2//upper3(U,min(U,cH)))
                rh = min(rh,3*upper(6,-cL))
            if rl > rh:
                return 0
            if rh*sH*100 <= 55*U**2 and (second or (
                    rl*cL*100 >= 85*U**2 and rh*cH*100 <= 155*U**2)):
                return 0
            ph = ceildiv(max(rh*cH,rl*cH),U)
            qh = ceildiv(rh*sH,U)
            dL = -rh
            if second:
                pass
            elif ph*100 < 84*U:
                disc = 10000*qh**2-4*84*U*(84*U-100*ph)
                if disc < 0:
                    return 0
                dL = (100*qh-isqrt(disc)-1)//168
            else:
                ql = rl*sL//U
                j = 100*ph
                phi = U*(j-84*U) if j < 168*U else ceildiv(j*j,336)
                dL = (100*ql-isqrt(10000*ql**2+4*84*phi)-1)//168
            a = min(24,max(16,(12*U+11*((lo+hi)//2)+U//2)//U))
            rows = []
            for z,x,r,h in rays:
                f = min(r,max(z*cL,z*cH)+max(x*sL,x*sH))
                wt = max(U*z,rh*z)+abs(x)*(isqrt(rh*rh-U*U)+1)
                if x < 0:
                    wt = min(wt,max(U*z,rh*z)+x*dL)
                if second:
                    side = ceildiv(max(102*r+85*z*U,139*r+127*z*U)+55*abs(x)*U,200)
                else:
                    side = ceildiv(rh*r+wt*U,2*U)
                bound = max(side,ceildiv(rh*(r+f),2*U))
                height = -ceildiv((32-a)*z*U+a*ceildiv(max(rh*f,rl*f),U),32)
                rows.append((max(h,bound),height))
            if fan_sum(rows,n)*a*(32-a)*sL*rl > 8*32**2*U**3:
                return 1
            check(max(hi-lo,rh-rl) > 1)
            if rh-rl > 2*(hi-lo) or hi-lo <= 1:
                mid = (rl+rh)//2
                return visit(lo,hi,rl,mid)+visit(lo,hi,mid,rh)
            mid = (lo+hi)//2
            return visit(lo,mid,rl,rh)+visit(mid,hi,rl,rh)

        return visit(0,3*U,U,3*U)

    def single5(n=20, pieces=512):
        """At height five the deepest vertices need two depth-two ancestors."""
        # D=(-1, .7) controls the clipped support at rays close to -e.
        r = isqrt(149*U**2)+1
        check(1000*ceildiv(r*upper(6,ceildiv(-10*U**2,r)),U) <= 7042*U)

        def from_child(k,z,x,r):
            # For P, -L in the first projection, P+(11/5)L <= 6/5.
            value = 0
            for i in range(pieces):
                a,b = i*U//pieces,ceildiv((i+1)*U,pieces)
                j = max(a,min(U//2,b))
                L = min(isqrt(j*(U-j))+1,ceildiv(6*U-5*a,11))
                F = max(z*a,z*b)-x*L
                D = ceildiv(r*(isqrt(b*U)+1),U)
                F = min(D,F)
                if k == 4:
                    h = upper4(D,F)
                else:
                    h = ceildiv(D*upper(5,ceildiv(F*U,D)),U)
                value = max(value,h)
            return value

        @cache
        def lines(depth,high):
            data = []
            for z,x,r,h in fan(n):
                if not high and x < 0:
                    h = min(h,from_child(4,z,x,r))
                if depth == 4:
                    a = ceildiv(r*upper(6,ceildiv(z*U**2,r if z<0 else r-1)),U)
                    if 10*abs(x) <= -7*z:
                        a = min(a,ceildiv(U*(546*abs(x)-322*z),1000))
                    if not high and x < 0:
                        a = min(a,from_child(5,z,x,r))
                    h = max(h,a)
                h = max(h,ceildiv(max(102*r+85*z*U,139*r+127*z*U)+55*abs(x)*U,200),
                         ceildiv(max(100*z,139*z)*U+97*abs(x)*U,100))
                data.append((z,x,r,h))
            return data

        def visit(depth,high,lo,hi,rl,rh):
            cL,cH,sL,sH = angles(lo,hi)
            cH = min(U,cH)
            cap = upper4(U,-cL) if depth == 5 else upper3(U,-cL)
            rl = max(rl,161*U**2//(500*cap) if depth == 5 else U**2//(3*cap))
            rh = min(rh,(U+cH)//2)
            if rl > rh:
                return 0
            pl = min(rl*cL,rh*cL)//U
            ql,qh = rl*sL//U,ceildiv(rh*sH,U)
            rows = []
            for z,x,r,h in lines(depth,high):
                f = (cH if z>=0 else cL)*z+(sH if x>=0 else sL)*x
                F = ceildiv(f*(rh if f>=0 else rl),U)
                if depth == 5:
                    h = max(h,ceildiv(rh*upper4(r,min(r,f)),U))
                rows.append((z,F,h))

            # Lower estimates for the parent corner intercepts divided by
            # 1-lambda and lambda respectively.
            A = B = 0
            if rl > cH:
                eta = 2*rl-cH
                top = min(U,2*rh-cL)
                H = isqrt(U**2-eta**2)+1
                J = isqrt(U**2-top**2)
                if H < sL:
                    den = sH*top+max(cH*H,cH*J)
                    A = U-ceildiv(cH*U,rl if cH>=0 else rh)
                    B = U*(rl-cH)*(sL-H)//den
            choices = (4,6,3,7,5,8,2,9) if high else (10,9,11,12,8,13,14,15,16)
            for a in choices:
                X = min(U,(32-a)*A//32)
                Y = min(U,a*B//32)
                red = U-X*Y*(6*U**2-4*U*(X+Y)+X*X+X*Y+Y*Y)//U**3
                if high:
                    d = max(0,((32-a)*5*U+a*(5*pl-11*qh))//160)
                    red -= (32-a)*2000*d**3//(32*2187*U**2)
                score = fan_sum([(h,-ceildiv((32-a)*z*U+a*F,32)) for z,F,h in rows],n)
                if score*a*(32-a)*ql > 8*32**2*U*red:
                    return 1
            check(max(hi-lo,rh-rl) > 1)
            if rh-rl > 2*(hi-lo) or hi-lo<=1:
                m = (rl+rh)//2
                return visit(depth,high,lo,hi,rl,m)+visit(depth,high,lo,hi,m,rh)
            m = (lo+hi)//2
            return visit(depth,high,lo,m,rl,rh)+visit(depth,high,m,hi,rl,rh)

        return tuple(visit(d,h,0,3*U//2,U//4,U) for d in (4,5) for h in (False,True))

    def two5(n=26,pieces=512):
        # Lower and upper M times 1000, hundredths of opposite and same-side
        # height slopes, hundredths of the B budget.
        cases=[(322,335,14,18,900),(335,350,14,20,900),(350,362,14,22,900),
               (362,375,16,22,875),(375,390,16,24,835),(390,403,18,28,791),
               (403,410,18,28,776),(410,415,18,28,763),(415,418,18,28,751),
               (418,420,18,30,744),(420,422,18,30,737)]
        rays=[]
        for i in range(-n,n+1):
            z,x=i,n-abs(i)
            r=isqrt((z*z+x*x)*U**2)+1
            extra=ceildiv(U*(max(85*z,127*z)+55*x),100)
            rays.append((z,x,r,max(upper4(r,z*U),extra)))
        def case(low,high,D,E,C):
            l=low*U//1000
            m=ceildiv(high*U,1000)
            def smax(p):
                return min((U+isqrt(U*(U+8*p))+1)//4,24*m-p-isqrt(512*m*m-64*m*p))
            weak=[h for z,x,r,h in rays]
            strong=weak.copy()
            for i in range(pieces):
                a=9*U*i//(8*pieces)-U//8
                b=ceildiv(9*U*(i+1),8*pieces)-U//8
                s=smax(b)
                t=s*s-max(0,a,-b)**2
                if t<0:
                    continue
                q=isqrt(t)+1
                for j,(z,x,r,h) in enumerate(rays):
                    if z>=1:
                        break
                    r0=ceildiv(s*r,U)
                    p=a*z if z<0 else b*z
                    weak[j]=max(weak[j],upper4(r0,min(r0,p)))
                    strong[j]=max(strong[j],upper4(r0,min(r0,p+q*x)))
            weak[0]=strong[0]=n*m
            def negative(h,d):
                return fan_sum([(a,-ceildiv(U*(100*z+d*x),100))
                                for a,(z,x,r,_) in zip(h,rays)],n)//8
            side=negative(strong,E)+negative(weak,-E)
            countA=countB=0
            def testB(a,b,u,v):
                nonlocal countB
                countB+=1
                s=smax(b)
                t=s*s-max(0,a,-b)**2
                if u*u>t:
                    return
                v=min(v,isqrt(t)+1)
                cap=[]
                for j,(z,x,r,h) in enumerate(rays):
                    y=ceildiv(s*r,U)
                    f=(a if z<0 else b)*z+v*x
                    cap.append(max(weak[j],upper4(y,min(y,f))))
                cap[0]=n*m
                val=negative(cap,-D)
                K=D*a+100*u
                if K>D*U:
                    val+=U*(K-D*U)**4//(10000*D*K*u**3)
                if 100*val>C*U:
                    return
                if max(b-a,v-u)<2:
                    raise ArithmeticError(('B',high,a,u,val))
                if b-a>v-u:
                    w=(a+b)//2
                    testB(a,w,u,v)
                    testB(w,b,u,v)
                else:
                    w=(u+v)//2
                    testB(a,b,u,w)
                    testB(a,b,w,v)
            def testA(a,b,i,j):
                nonlocal countA
                countA+=1
                cl,ch,sl,sh=angles(a,b)
                ch=min(U,ch)
                rl=max((cl+U-j)//2,l*U//upper4(U,-cl))
                rh=min((ch+U-i+1)//2,ceildiv(m*U,upper4(U,-ch)-2))
                if rl>rh:
                    return
                pl=min(rl*cl,rh*cl)//U
                ph=ceildiv(max(rl*ch,rh*ch),U)
                ql=rl*sl//U
                qh=ceildiv(rh*sh,U)
                A=B=0
                if rl>ch and j<U:
                    H=isqrt(j*(2*U-j))+1
                    J=isqrt(i*(2*U-i))
                    den=sh*(U-i)+max(ch*H,ch*J)
                    if H<sl and den>0:
                        A=U-ceildiv(ch*U,rl if ch>=0 else rh)
                        B=U*(rl-ch)*(sl-H)//den
                def pos(d):
                    if ql<=0 or 100*ql<=d*ph:
                        return 1000000*U
                    X=min(U,A*(100*ql-d*ph)//(100*ql+d*(U-ph)))
                    Y=d*min(B,U,U-ph)*U//(100*qh+d*(U-pl))
                    red=U-X*Y*(6*U**2-4*U*(X+Y)+X*X+X*Y+Y*Y)//U**3
                    return max(ceildiv(red*(100*ql+d*(U-p))**4,10000*d*ql**3*(100*ql-d*p)) for p in (pl,ph))
                if pos(E)<side:
                    cap=[]
                    for k,(z,x,r,h) in enumerate(rays):
                        w=(ch if z>=0 else cl)*z+sh*x
                        cap.append(max(weak[k],ceildiv(rh*upper4(r,min(r,w)),U)))
                    cap[0]=n*m
                    if pos(D)<negative(cap,D)+C*U//100:
                        return
                if max(b-a,j-i)<2:
                    raise ArithmeticError(('A',high,a,i))
                if 2*(b-a)>j-i and b-a>=2:
                    w=(a+b)//2
                    testA(a,w,i,j)
                    testA(w,b,i,j)
                else:
                    w=(i+j)//2
                    testA(a,b,i,w)
                    testA(a,b,w,j)
            testB(-U//8,U,0,U)
            testA(0,3*U//2,0,2*U)
            return countA,countB
        return tuple(case(*q) for q in cases)

    controls()
    pairs = paircheck(1,32),paircheck(2,64),paircheck(3,48)
    return pairs,near_axis(),main_boxes(),(stem5(),stem5(True))+single5(),two5()


def covered13(parent):
    """Apply the diameter theorem and the verified arm descriptors of PR #273321."""
    if len(parent) != 13 or parent[0] != -1:
        raise ArithmeticError("expected thirteen labels")
    paths = [()]
    for i, p in enumerate(parent[1:], 1):
        if not 0 <= p < i:
            raise ArithmeticError("parents must precede children")
        paths.append(paths[p] + (i,))
    h = max(map(len, paths))

    def branch(a, ps):
        return [()] + [p[p.index(a)+1:] for p in ps if a in p and p[-1] != a]

    def distance(p, q):
        common = 0
        for a,b in zip(p,q):
            if a != b:
                break
            common += 1
        return len(p)+len(q)-2*common

    if h > 8:
        return False
    if all(distance(p,q) <= 8 for j,p in enumerate(paths) for q in paths[:j]):
        return True

    # Height five after changing coordinates by at most three edges.
    # Off this stem and its terminal subtree allow children of the root
    # and direct children of the last ancestor.
    deep = [p for p in paths if len(p)==h]
    stem = deep[0][:h-5]
    if len({p[:h-3] for p in deep})==1 and all(
            len(p)<=1 or p[:h-5]==stem or p==stem[:len(p)] or
            (len(p)==len(stem) and p[:-1]==stem[:-1]) for p in paths):
        return True
    if h<=7 and all(p[:h-5]==stem or p==stem[:len(p)] for p in paths):
        if len({p[:h-3] for p in paths if len(p)>=h-1})<=2:
            return True

    def fits(lengths, bound, code):
        if max(lengths)>bound:
            return False
        if code==0:
            return lengths.count(bound)<=1 and sum(v>=bound-1 for v in lengths)<=2
        return code==3 or lengths.count(bound)<=code

    def pair(ps,m,j,k,l,e,shared=0,split=False):
        if max(map(len,ps))>max(m,j,e):
            return False
        for a in ps:
            if len(a)!=2+(shared==2):
                continue
            A=[p for p in ps if a[-1] in p]
            if not fits(list(map(len,A)),m,k):
                continue
            if split and len({p[2] for p in A if len(p)>2})!=1:
                continue
            # The low-angle 6+3 test can leave siblings of the third
            # anchor outside it only if they have no descendants.
            if (m,j)==(6,3) and len({p[2] for p in A if len(p)>3})!=1:
                continue
            for b in ps:
                if len(b)!=2 or a==b:
                    continue
                if shared and a[:-1]!=b[:len(a)-1]:
                    continue
                B=[len(p) for p in ps if b[-1] in p and a[-1] not in p]
                if not fits(B,j,l):
                    continue
                outside=[len(p) for p in ps if p!=a[:-1] and p!=b[:-1]
                         and a[-1] not in p and b[-1] not in p]
                if max(outside)>e:
                    continue
                if e==4 and not fits(outside,4,0):
                    continue
                return True
        return False

    # SINGLE11 and DATA11. A deleted root needs a descriptor allowing extras.
    ps=paths
    for shifts in range(3):
        if max(map(len,ps))<=6:
            long=[p for p in ps if len(p)>3]
            if len({p[1] for p in long})==1:
                if sum(len(p)==6 for p in long)<=1 or len({p[2] for p in long})==1:
                    return True
            if pair(ps,5,4,3,3,3) or pair(ps,6,4,0,0,0,1) or pair(ps,5,5,0,0,0,1):
                return True
            if not shifts and pair(ps,6,5,3,3,2,2):
                return True
        first=[p[-1] for p in ps if len(p)==1]
        if len(first)!=1 or shifts==2:
            break
        ps=branch(first[0],ps)

    # PATH8 entries 36 through 43 with one first child.
    if h==8:
        if sum(len(p)==1 for p in paths)!=1:
            return False
        ps=branch(next(p[0] for p in paths if p),paths)
        for t in ps:
            if len(t)==7:
                x,y,z=([len(p) for p in ps if a not in p] for a in t[1:4])
                if max(x)<=2 and max(y)<=3 and max(z)<=4:
                    return True
                if fits(list(map(len,ps)),7,0) and max(y)<=3 and y.count(3)<=1 and max(z)<=3:
                    return True
        return False

    # PAIR12 and GAP12.
    if pair(paths,4,4,0,0,4) or pair(paths,5,5,3,3,2):
        return True
    if pair(paths,6,4,1,3,2) or pair(paths,6,4,3,3,2,split=True):
        return True
    d=list(map(len,paths))
    for t in paths:
        if len(t)==7:
            x,y,z=([len(p) for p in paths if a not in p] for a in t[1:4])
            if max(z)>5:
                continue
            if max(x)<=3 and x.count(3)<=1 and max(y)<=3:
                return True
            if fits(d,7,0):
                if max(y)<=3 and y.count(3)<=2:
                    return True
                if max(x)<=2 and max(y)<=4 and y.count(4)<=2:
                    return True
        elif len(t) in (1,2):
            outside=[p for p in paths if t[-1] not in p]
            r=max(map(len,outside))
            if r>len(t):
                continue
            ps=branch(t[-1],paths)
            if len(t)==1:
                if r==0 and (pair(ps,5,5,0,0,0) or pair(ps,6,4,0,0,0)):
                    return True
                if pair(ps,5,4,0,0,0) or pair(ps,6,3,0,0,0):
                    return True
            else:
                if any(p[0]!=t[0] for p in outside if len(p)==2):
                    continue
                if h<=6 and d.count(6)<=2:
                    return True
                if r<2 and (pair(ps,5,3,3,3,1) or pair(ps,5,4,0,0,1)):
                    return True
                if fits(d,7,0) and pair(ps,5,3,0,0,1):
                    return True
    return False


def verify_sibling_group():
    """Recheck the low-angle 6+3 record with extra third-level leaves."""
    spec = (6, 3, 0, 0, 640, ((0, 3, 0, 1), (2, 3, 640, 3)), -6)
    replay_gap12(spec, read12(20))
    print("Record 20 verified with the extra depth-three group")


"""An extra label using the previously verified path boxes."""
from functools import lru_cache

@lru_cache(maxsize=50000)
def fits_slots(tags, slots):
    # Unit-capacity slots. For every set of <=3 live terms the union of
    # their available slots has cardinality >= the size of that set.
    eligible = []
    for i,j in tags:
        mask = sum(1<<v for v,(a,b) in enumerate(slots) if a<=i and a+b>=i+j)
        if not mask:
            return False
        if mask.bit_count()<3:
            eligible.append(mask)
    for k,m in enumerate(eligible):
        if m.bit_count()==1 and m in eligible[:k]:
            return False
        if sum((r&m)==r for r in eligible)>=3:
            return False
    return True

def extend_profiles(trees, parents, lab, groups, covered13, S):
    from functools import cache
    ready = {}
    for (mode, _, k, cuts), row in groups.items():
        for g,depth in row.items():
            terms = tuple(a for a in g if a[1])
            ready.setdefault((mode>0,k),[]).append((cuts[:k+1],depth,terms))
    for key in ready:
        ready[key].sort(key=lambda v:-v[0][-1])

    @cache
    def tests(angular,k,d,terms):
        return [v for v,D,h in ready.get((angular,k),()) if d<=D and fits_slots(terms,h)]

    def route(p,path,angular):
        d = len(path)
        # Reaching step k forces every earlier level to clear its best cutoff.
        cleared = [S,S//10]
        for k in range(2,d+1):
            terms = tuple(a for a in lab(p,path[k-1]) if a[1])
            bound = -S
            for cut in tests(angular,k,d,terms):
                if all(a<=b for a,b in zip(cut,cleared)):
                    bound = cut[-1]
                    break
            if bound>=S or (k==d and bound>=0):
                return True
            cleared.append(bound)
        return False

    count=0
    survivors=[]
    for idx,t in enumerate(trees(13)):
        p=parents(t)
        if covered13(tuple(p)):
            continue
        paths=[[]]
        for i,j in enumerate(p[1:],1):
            paths.append(paths[j]+[i])
        live=[v for v in paths if len(v)>=4 and not (route(p,v,False) or route(p,v,True))]
        if live:
            survivors.append((idx,p,live))
        else:
            count+=1
    return count,survivors


"""Centroid and area verification. No floating-point predicates."""
from fractions import Fraction as Q
from itertools import combinations as choose

def require_geom(condition):
    if not condition:
        raise ArithmeticError("invalid solid")

def scalar3(u, v):
    return sum(a*b for a,b in zip(u,v))

def wedge3(u, v):
    return (u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0])

def determinant3(u,v,w):
    return scalar3(u,wedge3(v,w))

def polygon(vertices, n):
    # Drop a coordinate with nonzero normal component. The planar projection
    # is injective on the facet, including its boundary.
    axis = max(range(3),key=lambda j: abs(n[j]))
    x,y = (axis+1)%3,(axis+2)%3
    pts = sorted(vertices,key=lambda p:(p[x],p[y]))
    def chain(iterator):
        out = []
        for u in iterator:
            while len(out)>1:
                a,b = out[-2:]
                if (b[x]-a[x])*(u[y]-a[y]) > (b[y]-a[y])*(u[x]-a[x]):
                    break
                out.pop()
            out.append(u)
        return out[:-1]
    loop = chain(pts)+chain(reversed(pts))
    require_geom(len(loop)>=3 and len(loop)==len(set(loop))==len(vertices))
    return loop if n[axis]>0 else loop[::-1]

def solid(planes, root, smallest=0, gap=0, path=False):
    # n.x <= d. The nonuniform right hand sides are useful for the 2014 solid.
    N = len(planes)
    require_geom(all(d>0 and any(n) for n,d in planes))
    require_geom(len({tuple(Q(c,d) for c in n) for n,d in planes})==N)
    # A spanning four-tuple of normals with positive dependence rules out
    # every nonzero recession direction, certifying boundedness.
    for T in choose([n for n,d in planes],4):
        minors = [(-1)**i * determinant3(*(T[:i]+T[i+1:])) for i in range(4)]
        if min(minors)>0 or max(minors)<0:
            break
    else:
        raise ArithmeticError("boundedness not witnessed")
    faces = [set() for _ in planes]
    points = set()
    for (a,A),(b,B),(c,C) in choose(planes,3):
        det = determinant3(a,b,c)
        if not det:
            continue
        coords = tuple(sum(coef*t for coef,t in zip((A,B,C),col))
                       for col in zip(wedge3(b,c),wedge3(c,a),wedge3(a,b)))
        slacks = [d*det-scalar3(n,coords) for n,d in planes]
        if any(s*det<0 for s in slacks):
            continue
        v = tuple(Q(t,det) for t in coords)
        points.add(v)
        for f,s in enumerate(slacks):
            if s==0:
                faces[f].add(v)
    if path:
        require_geom(N==15 and root==7)
        incidence = sorted(tuple(i for i,f in enumerate(faces) if v in f)
                           for v in faces[root])
        require_geom(incidence==[(5,6,7),(5,7,8),(6,7,8)])
    six_volume = 0
    moment = [0]*3
    four_area2 = []
    for (n,d),vertices in zip(planes,faces):
        loop = polygon(vertices,n)
        # Cone to the origin from the oriented edges and the face average.
        center = tuple(sum(col)/len(loop) for col in zip(*loop))
        area = [0]*3
        for u,v in zip(loop,loop[1:]+loop[:1]):
            cross = wedge3(u,v)
            w = scalar3(center,cross)
            require_geom(w>0)
            six_volume += w
            for j in range(3):
                moment[j] += w*(u[j]+v[j]+center[j])
                area[j] += cross[j]
        require_geom(not any(wedge3(area,n)) and scalar3(area,n)>0)
        four_area2.append(scalar3(area,area))
    centroid = tuple(t/(4*six_volume) for t in moment)
    normal = []
    for n,d in planes:
        h = d-scalar3(n,centroid)
        require_geom(h>0)
        normal.append(tuple(q/h for q in n))
    ratios = []
    for i,n in enumerate(normal):
        margin = max(scalar3(n,w)/scalar3(n,n)-1 for j,w in enumerate(normal) if i!=j)
        require_geom(margin<0 if i==root else margin>gap)
        if i!=root:
            if path:
                j = i+1 if i<root else i-1
                require_geom(scalar3(n,normal[j])>(1+gap)*scalar3(n,n))
            ratios.append(four_area2[i]/four_area2[root])
    require_geom(min(ratios)>smallest**2)
    return len(points), min(ratios), centroid, normal

RESHETOV = (
    (19,70,-410), (0,289,-186), (-26,-389,-2), (-6,207,-331), (13,-329,101),
    (1,-167,233), (-5,-263,181), (0,-73,253), (-27,-85,-443), (0,107,201),
    (0,181,103), (0,287,-27), (32,-394,-134), (0,18,244)
)
def check_reshetov():
    data = [(v,scalar3(v,v)) for v in RESHETOV]
    require_geom(len(data)==14 and solid(data,10)[0]==24)
    print("2014 witness confirmed, 14 faces, 24 vertices")


SMALL = (
    (-12, 193, -250),
    (11, 298, -176),
    (6, 371, -49),
    (19, 397, 126),
    (21, 342, 301),
    (22, 192, 473),
    (17, -32, 564),
    (17, -35, 564),
    (10, -215, 483),
    (-1, -364, 296),
    (-7, -414, 122),
    (-16, -393, -43),
    (-10, -317, -180),
    (-23, -211, -260),
    (-4, -117, -301),
)


MARGIN = (
    (-75652703, 1468323175, -2085449777),
    (60568016, 2274542156, -1523041771),
    (-26200521, 2955441030, -510085722),
    (23008123, 3185647016, 819547443),
    (7834697, 2819616764, 2244001362),
    (4687579, 1716875589, 3630163890),
    (-6950122, -32093389, 4457765576),
    (-6573864, -43400673, 4458103044),
    (2212836, -1461024537, 3930761831),
    (2754760, -2746554617, 2540384173),
    (11149367, -3242339243, 1201851345),
    (-20072287, -3184508524, -136430470),
    (40385036, -2669851384, -1241013746),
    (-61973459, -1842957940, -1999608353),
    (75538838, -1013444449, -2352309491),
)


RATIO = (
    (-2028947, -1442617011, 2091670615),
    (1616967, -2246893203, 1536968652),
    (-711148, -2931182950, 536609473),
    (603424, -3172601219, -782111858),
    (197948, -2824309142, -2194945955),
    (121366, -1741072110, -3588783868),
    (-174713, -3413220, -4431797222),
    (-174212, -2780704, -4431798617),
    (55571, 1293689331, -4013947316),
    (67523, 2660032021, -2634209726),
    (268975, 3201703775, -1294963871),
    (-521841, 3176850549, 58340534),
    (1055339, 2681589961, 1181963962),
    (-1652736, 1865972445, 1958890434),
    (2021526, 1041030756, 2327812319),
)


def verify_areas():
    for label, rows, factor, gap in (("SMALL", SMALL, Q(1021,1000), Q(7,100000)),
                                     ("MARGIN", MARGIN, Q(6,5), Q(9,100000)),
                                     ("RATIO", RATIO, Q(1), Q(1,10000000))):
        vertices, sq, _, _ = solid([(a,1) for a in rows], 7, factor, gap, True)
        require_geom(vertices == 26 and (label != "RATIO" or sq > 2))
        print(label, "15 facets, 26 vertices, smallest stable triangle")


"""Finite exclusions for monostable solids with a cyclic symmetry axis."""
from fractions import Fraction


def rotation_factor(n, pieces, grid, scale):
    # Certified upper bound for n*tan(pi/n)/pi, then round the mesh allowance up.
    # Machin's formula and the alternating series for arctan on (0,1).
    def series(b, r):
        return sum(Fraction((-1)**i, (2*i+1)*b**(2*i+1)) for i in range(r))

    pi_lo = 16*series(5, 10) - 4*series(239, 3)
    c = Fraction({3: 16539867, 4: 12732396, 5: 11563284, 6: 11026578}[n], 10**7)
    a = (pi_lo*c)**2
    if n == 5:
        valid = (125-a)**2 < 12500
    else:
        valid = a > {3: 27, 4: 16, 6: 12}[n]
    if not (valid and 1 < c < Fraction(5, 3) and grid >= max(1024, 16*pieces)):
        raise ArithmeticError("angular mesh assumptions")
    c *= Fraction(grid**2 + 4*(7*pieces+210), grid**2 - 24)
    return -((-c.numerator*scale)//c.denominator)


def rotation_dp(n, pieces, grid):
    # On a grid of directions (x_i,y_i), certify the least possible
    # weighted moment of a product of secants with at most 'pieces' pieces.
    S = 10**12
    C = rotation_factor(n, pieces, grid, S)
    end = 2*grid
    rays = [(grid-i, min(i, end-i)) for i in range(end+1)]
    lengths4 = [(x*x+y*y)**2 for x, y in rays]
    first = end
    dp = [0]*(end+1)

    def rows(lo, hi, left, right):
        if lo > hi:
            return
        i = (lo+hi)//2
        x, y = rays[i]
        xx, yy = x*x, y*y
        q = xx+yy
        # At a transition i -> j, a/b = tan(theta_j-theta_i).
        # The crossing term is zero unless theta_i < pi/2 < theta_j.
        v = yy if 0 < i < grid else 1
        den = 3*q*v
        lead = den*q*q
        u, w = 2*x*y*v, 3*(xx-yy)*v
        cross = (C-S)*xx*(3*yy+xx) if 0 < i < grid else 0
        best_j = -1
        for j in range(max(left, i), min(right, i+grid-1)+1):
            z, r = rays[j]
            a, b = x*r-y*z, x*z+y*r
            bb = b*b
            b4 = bb*bb
            ab = a*b
            g = ab*(u*(3*bb-a*a)+w*ab)
            num = lead*future[j] - (C*g if j <= grid else S*g+cross*b4)
            # Exact comparisons choose the leftmost minimizer, without rounding.
            if best_j < 0 or num*best_b4 < best_num*b4:
                best_j, best_num, best_b4 = j, num, b4
        if best_j < 0 or best_num < 0:
            raise ArithmeticError("no nonnegative optimum for a suffix")
        dp[i] = best_num//(den*best_b4)
        rows(lo, i-1, left, best_j)
        rows(i+1, hi, best_j, right)

    for _ in range(pieces):
        future = [d*r for d, r in zip(dp, lengths4)]
        start = max(0, first-grid+1)
        rows(start, end, first, end)
        first = start
    if first != 0 or dp[0] <= 0:
        raise ArithmeticError("cyclic symmetry not excluded")
    return dp[0]


def verify_rotations():
    for n, k, mesh in ((3, 16, 1024), (4, 33, 1024), (5, 55, 2048), (6, 82, 8192)):
        gap = rotation_dp(n, k, mesh)
        print("Rotation order", n, "facets at least", n*k+1, "grid gap x 10^12", gap)


C3_SUPPORT = (
    (1000000, 1000000, 1000000),
    (1279627, 582838, 867743),
    (1394902, 331860, 766520),
    (1455253, 136913, 675960),
    (1485857, -27557, 591252),
    (1496799, -171839, 510439),
    (1493225, -301205, 432507),
    (1478137, -418751, 356854),
    (1453439, -526456, 283090),
    (1420404, -625658, 210944),
    (1379838, -717411, 140108),
    (1332232, -802467, 70184),
    (1277889, -881263, 1025),
    (1217015, -954013, -67360),
    (1149797, -1020730, -134911),
    (1076481, -1081213, -201639),
    (997461, -1134990, -267777),
    (913204, -1181497, -333515),
    (824159, -1220284, -398687),
    (730439, -1251684, -461682),
    (604137, -1313273, -451378),
    (472180, -1363073, -438508),
    (333877, -1400091, -425046),
    (190614, -1424700, -405770),
    (35021, -1405106, -475053),
    (-128522, -1365970, -535506),
    (-302819, -1300287, -590634),
    (-411321, -1162891, -745090),
    (677068, -1178677, -649653),
    (607994, -1082628, -826251),
    (511315, -962622, -992400),
    (370026, -806800, -1147466),
    (71014, -1452773, -109041),
)


def verify_threefold():
    """Exact 97-facet body with rotation through cyclic coordinate permutation."""
    from fractions import Fraction as Q
    from itertools import combinations

    def dot(u, v):
        return u[0]*v[0]+u[1]*v[1]+u[2]*v[2]

    def cross(a, b):
        return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])

    def check(ok):
        if not ok:
            raise ArithmeticError("threefold witness")

    a = [C3_SUPPORT[0]]
    check(a[0][0] == a[0][1] == a[0][2] > 0)
    for v in C3_SUPPORT[1:]:
        a.extend((v, v[1:]+v[:1], v[2:]+v[:2]))
    check(len(a) == len(set(a)) == 97 and any(sum(v) < 0 for v in a))

    # Intersect every independent triple of n.x = 1. Keep common denominators.
    labels = range(len(a))
    products = {(i, j): cross(a[i], a[j]) for i, j in combinations(labels, 2)}
    faces = [[] for _ in a]
    edges = {}
    vertices = 0
    for i, j, k in combinations(labels, 3):
        u, v, w = products[i, j], products[j, k], products[i, k]
        det = dot(u, a[k])
        if not det:
            continue
        sign = 1 if det > 0 else -1
        den = abs(det)
        x = tuple(sign*(u[t]+v[t]-w[t]) for t in range(3))
        tight = 0
        for n in a:
            z = dot(n, x)
            if z > den:
                break
            if z == den:
                tight += 1
        else:
            check(tight == 3)
            vertices += 1
            for t in (i, j, k):
                faces[t].append((x, den))
            for pair in ((i, j), (i, k), (j, k)):
                edges.setdefault(pair, []).append((x, den))
    check(vertices == 190 and len(edges) == 285 and min(map(len, faces)) >= 3)

    # Cone a triangulation of each face to the origin. By symmetry all three
    # centroid coordinates equal one third of the mean coordinate sum.
    volume = moment = Q(0)
    for (i, j), ends in edges.items():
        check(len(ends) == 2)
        (b, db), (c, dc) = ends
        for index in (i, j):
            h, dh = faces[index][0]
            m = Q(abs(dot(h, cross(b, c))), dh*db*dc)
            volume += m
            moment += m*(Q(sum(h), dh)+Q(sum(b), db)+Q(sum(c), dc))
    check(volume > 0)
    g = moment/(12*volume)
    height = [g.denominator-g.numerator*sum(v) for v in a]
    check(min(height) > 0)
    for i, u in enumerate(a):
        norm2 = dot(u, u)
        if i == 0:
            check(all(height[0]*dot(u, a[j]) < height[j]*norm2 for j in labels if j))
        else:
            check(any(100000*height[i]*dot(u, a[j]) > 100003*height[j]*norm2
                      for j in labels if j != i))
    print("Threefold witness", len(a), "facets", len(edges), "edges", vertices, "vertices")


"""Grid certificate for short or highly asymmetric projected support chains."""
def arm_dp(pieces, end, grid, slow=False, inflate=802):
    # Directions theta_i increase from -pi to pi, theta_0 = 0.
    # Return min over grid starts in [-pi, 0] of a downward rounded suffix cost.
    S = 10**12
    C = inflate * (S // 100)
    low = -2 * grid
    rays = [(grid-abs(i), min(i, 2*grid-i) if i>=0 else max(i, -2*grid-i))
            for i in range(low, end+1)]
    powers = [(x*x + y*y)**2 for x, y in rays]
    values = [0]*len(rays)
    first = len(rays)-1

    def rows(lo, hi, left, right):
        if lo > hi:
            return
        i = (lo + hi) // 2
        x, y = rays[i]
        xx, yy, xy = x*x, y*y, x*y
        q = xx + yy
        v = x if x > 0 and y < 0 else 1
        den = 3*q*v
        lead = den*q*q
        cross = (C+S)*y*yy if x > 0 and y < 0 else 0
        best_j = -1
        for j in range(max(left, i), min(right, i+grid-1)+1):
            z, w = rays[j]
            a, b = x*w-y*z, x*z+y*w
            bb = b*b
            b4 = bb*bb
            ab = a*b
            g = ab*v*(3*yy*bb + 3*xy*ab + xx*a*a)
            num = lead*future[j] + (-C*g if w <= 0 else S*g + cross*b4)
            if best_j < 0 or num*best_b4 < best_num*b4:
                best_j, best_num, best_b4 = j, num, b4
        if best_j < 0 or best_num < 0:
            raise ArithmeticError(("negative arm suffix", pieces, end, level, i+low, best_j+low))
        values[i] = best_num//(den*best_b4)
        rows(lo, i-1, left, right if slow else best_j)
        rows(i+1, hi, left if slow else best_j, right)

    for level in range(1, pieces+1):
        future = [v*p for v,p in zip(values, powers)]
        start = max(0, first-grid+1)
        rows(start, len(rays)-1, first, len(rays)-1)
        first = start
    ans = min(values[first:1-low])
    if ans <= 0:
        raise ArithmeticError("nonpositive initial arm cost")
    return ans


def verify_projected():
    grid = 2048
    budgets = [(1, 13, 820), (2, 12, 1035), (3, 10, 1304),
               (4, 9, 1488), (5, 8, 1684), (6, 7, 1914)]
    gaps = [(arm_dp(k, i, grid), arm_dp(l, 2*grid-i, grid))
            for k, l, i in budgets]
    print("Projected arms, grid gaps times 10^12", gaps)
    return gaps


def verify_five_profiles():
    """Exclude any half-turn symmetric example with at most five nonroot profiles."""
    from fractions import Fraction as Q

    scale = 10**7
    N = 720
    # Alternating arctangent series and Machin's identity.
    def atan(b, count):
        return sum(Q((-1)**i, (2*i+1)*b**(2*i+1)) for i in range(count))

    p = 31415926
    if not (p < (16*atan(5, 10)-4*atan(239, 3))*scale and
            (16*atan(5, 9)-4*atan(239, 4))*scale < p+1):
        raise ArithmeticError("pi enclosure")

    def cos_bound(j, k, upper):
        # Bound scale*cos(j*pi/(2*N*k)). All arguments are between 0 and pi/2.
        a = Q(j*(p if upper else p+1), 2*N*k*scale)
        y = term = Q(scale)
        for i in range(1, 5 if upper else 6):
            term *= -a*a/((2*i-1)*(2*i))
            y += term
        if upper:
            return -((-y.numerator)//y.denominator)
        return max(0, y.numerator//y.denominator)

    lo = [cos_bound(j, 1, False) for j in range(N+1)]
    hi = [cos_bound(j, 1, True) for j in range(N+1)]
    if not 3*hi[N-416] < 4*lo[416]:
        raise ArithmeticError("angle comparison")

    for k in (4, 5):
        # With h = pi/(2*N), the samples are floor bounds for
        # scale^2*sin(j*h)^2 and scale*sec(j*h/k)^(4*k), respectively.
        sine2 = [lo[N-j]**2 for j in range(N)]
        secant = [scale**(4*k+1)//cos_bound(j, k, True)**(4*k)
                  for j in range(2*N)]
        start = 0 if k == 4 else 2*N//9
        for i in range(start, N):
            # For t in [i*h,(i+1)*h], I_k(t) >= integral/(2*N*scale^4).
            integral = p*sum(a*secant[j+N-i-1] for j, a in enumerate(sine2))
            if k == 4:
                passed = 81*integral > 2048*2*N*hi[N-i-1]*hi[i]**3
            else:
                passed = (3*lo[N-i]*integral >
                          16*N*hi[i]**3*(4*scale**2-3*lo[i+1]**2))
            if not passed:
                raise ArithmeticError("unresolved angular cell", k, i)
        print("Five-profile integral", k, "passed on", N-start, "cells")


def verify_two_mirrors():
    """Fifteen facets, with the planes x = 0 and y = 0 as mirrors."""
    from fractions import Fraction
    normals = [(0, 0, 99)]
    for x, z in ((44, 72), (63, 44), (69, 17), (65, -9), (53, -30)):
        normals.extend(((x, 0, z), (-x, 0, z)))
    normals.extend((35*s, 3*t, -44) for s in (-1, 1) for t in (-1, 1))
    count, _, center, _ = solid([(v, 1) for v in normals], 0, gap=Fraction(1, 1000))
    if len(normals) != 15 or count != 25 or any(center[:2]):
        raise ArithmeticError("mirror witness")
    print("Two mirrors, 15 facets, 25 vertices, strict blocker gap above 1/1000")
    verify_center_shift(normals, center)


def verify_center_shift(normals, center):
    """Threshold for a centroid displacement with all planes held fixed."""
    g = center[2]
    rho2 = (8 + 99*44**2*g)**2 / (99**2 * 44**2 * 7120)
    span = Q(2, 3) * (1 + Q(44, 99))
    require_geom(Q(24, 1000000)**2 < rho2/span**2 < Q(2401, 100000000)**2)
    for i, n in enumerate(normals):
        length2 = scalar3(n, n)
        height = 1 - scalar3(n, center)
        require_geom(height**2 > rho2*length2)
        p = tuple(x + y*height/length2 for x, y in zip(center, n))
        require_geom(scalar3(n, p) == 1)
        witness = False
        for j, m in enumerate(normals):
            if j == i:
                continue
            v = tuple(x - y*Q(scalar3(m, n), length2) for x, y in zip(m, n))
            s = 1 - scalar3(m, p)
            d = scalar3(v, v)
            if i == 0:
                require_geom(s > 0 and s*s >= rho2*d)
            elif s < 0 and s*s >= rho2*d:
                witness = True
            if i in (1, 2) and j == 0:
                require_geom(s < 0 and d > 0 and s*s == rho2*d)
                q = tuple(x + y*s/d for x, y in zip(p, v))
                require_geom(all(scalar3(a, q) == 1 if k in (i, j) else scalar3(a, q) < 1
                                 for k, a in enumerate(normals)))
        require_geom(i == 0 or witness)
    print("Fixed planes, sharp center shift per million of the y-span between 24 and 24.01")


def verify_orbit_depth():
    """Pointwise southern rays, allowing the ancestry to change with the ray."""
    from fractions import Fraction as Q
    S, N = 10**7, 720
    p, U = 31415926, 160
    # pi in [p/S,(p+1)/S] as certified in verify_five_profiles.
    def cosine(i, k=1, upper=True):
        t = Q(i*(p if upper else p+1), 2*N*S*k)
        y = term = Q(S)
        for j in range(1, 5 if upper else 6):
            term *= -t*t/((2*j-1)*(2*j))
            y += term
        if upper:
            return -((-y.numerator)//y.denominator)
        return max(0, y.numerator//y.denominator)

    lo = [cosine(j, 1, False) for j in range(N+1)]
    hi = [cosine(j) for j in range(N+1)]
    # If all angles are < pi/9 then sin(alpha) < 1/2.
    if not 2*hi[N-U] < S:
        raise ArithmeticError("sine estimate")
    # For each southern cell store a lower bound for scale*R(theta)^4/T.
    lower = [6*S if i < U else 100*S for i in range(N)]
    for k in (3, 4, 5):
        powers = [S**(4*k+1)//cosine(j, k)**(4*k) for j in range(2*N)]
        for i in range(U, N if k == 5 else N+U):
            sine = lo[N-i] if i < N else lo[i-N+1]
            c = lo[i+1] if i < N else -hi[2*N-i-1]
            if k == 5:
                b = hi[i]
            elif k == 4:
                b = (S+hi[i]+1)//2 if i <= 2*U else (hi[U]*hi[i-U]+S-1)//S
            else:
                b = hi[i-U]
            b = min(b, S)
            factor = 3*sine*S**5//(b**3*(4*S**2-3*c*b))
            for j in range(N):
                v = factor*powers[max(0, j+N-i-1)]//S
                if v < lower[j]:
                    lower[j] = v
    total = sum(v*lo[N-j]**2 for j, v in enumerate(lower))
    if not p*total > 16*N*S**4:
        raise ArithmeticError("five-step reach")
    print("Maximum orbit depth at least six, lower ratio in millionths",
          (10**6*p*total)//(2*N*S**4))


"""A finite-label obstruction for lifting a polygon to a centered solid."""
from fractions import Fraction as Q


def lift_root(x):
    # Lower rational bound on x^(1/3), error less than 10^(-7).
    n = 10**7
    lo, hi = 0, n
    while hi**3 <= x*n**3:
        hi *= 2
    while lo+1 < hi:
        m = (lo+hi)//2
        if m**3 <= x*n**3:
            lo = m
        else:
            hi = m
    return Q(lo,n)


def lift_integral(h, q):
    # Integral of the inverse fourth power of the upper envelope of lines.
    order = []
    for i in sorted(range(len(q)), key=lambda i: (q[i],h[i])):
        if order and q[i] == q[order[-1]]:
            order.pop()
        while len(order) >= 2:
            j, k = order[-2:]
            if (h[k]-h[j])*(q[i]-q[k]) > (h[i]-h[k])*(q[k]-q[j]):
                break
            order.pop()
        order.append(i)
    if not q[order[0]] < 0 < q[order[-1]]:
        raise ArithmeticError("unbounded section")
    total = Q(0)
    left = None
    for i,j in zip(order, order[1:]+[None]):
        right = None if j is None else (h[i]-h[j])/(q[j]-q[i])
        if q[i]:
            a = 0 if left is None else 1/(h[i]+q[i]*left)
            b = 0 if right is None else 1/(h[i]+q[i]*right)
            if min(a,b) < 0:
                raise ArithmeticError("nonpositive envelope")
            total += (a**3-b**3)/(3*q[i])
        else:
            if h[i] <= 0 or left is None or right is None:
                raise ArithmeticError("invalid flat piece")
            total += (right-left)/h[i]**4
        left = right
    return total


def lift_section():
    # Build two matched arms with strict blocking.
    arm = [(Q(1),Q(0))]
    for t in (Q(5,8), Q(4,9), Q(2,5), Q(2,5), Q(2,5), Q(3,7)):
        p,q = arm[-1]
        f = Q(9999,10000)/(1+t*t)
        a,b = (p-t*q)*f, (q+t*p)*f
        if not a*p+b*q > a*a+b*b:
            raise ArithmeticError("blocking")
        arm.append((a,b))
    sides = arm+[(p,-q) for p,q in reversed(arm[1:])]
    p,q = zip(*sides)
    m = [Q(0)]*4
    vertices = []
    for (a,b),(c,d) in zip(sides,sides[1:]+sides[:1]):
        det = a*d-b*c
        if det <= 0:
            raise ArithmeticError("polygon order")
        z,y = (d-b)/det, (a-c)/det
        v = [u*z+w*y for u,w in sides]
        if max(v) != 1 or v.count(1) != 2 or min(v) < -3:
            raise ArithmeticError("polygon vertex or opposite inclusion")
        vertices.append((z,y))
    for (a,b),(c,d) in zip(vertices,vertices[1:]+vertices[:1]):
        if a*c < 0:
            split = (Q(0),(a*d-b*c)/(a-c))
            pairs = [((a,b),split),(split,(c,d))]
        else:
            pairs = [((a,b),(c,d))]
        for (u,r),(v,s) in pairs:
            det = u*s-r*v
            j = 0 if u+v >= 0 else 2
            m[j] += det*(u*u+u*v+v*v)
            m[j+1] += det*(r*r+r*s+s*s)
    if not (m[0] < m[2] < 7*m[0] and m[1] < m[3] < 3*m[1]):
        raise ArithmeticError("section moments")
    return p,q,m


def verify_lift():
    p,q,m = lift_section()
    J = lift_integral([-x for x in p],q)
    K = lift_integral(p,q)
    if m[0] != 3*K or m[2] != 3*J:
        raise ArithmeticError("section integral mismatch")
    err = Q(1,10**7)
    r3 = K/J
    r2 = lift_root(r3**2)+err
    amp = lift_root(2/(3*max(q)*J))
    base = (1-3*r2)/2-r3
    pos = tuple(i for i in range(len(p)) if p[i]<0 and abs(q[i])<max(q))
    if len(pos) != 6:
        raise ArithmeticError("wrong number of selected labels")
    knots = [Q(x,16) for x in (0,1,2,3,4,6,8,12,16,24,32,48,64)]
    versions = []
    for mask in range(64):
        w = [Q(0)]*len(p)
        for j,i in enumerate(pos):
            if (mask>>j)&1:
                w[i] = amp*(1-abs(q[i])/max(q))
        gaps = []
        for t in knots:
            D = lift_integral([-x-t*y for x,y in zip(p,w)],q)
            gap = 1-lift_root(J/D)-err
            gaps.append(max(Q(0),gap))
        versions.append(gaps)

    def weights(t):
        return [((1+t*x)**-2-(1+t*y)**-2)/(2*t*(y-x))
                for x,y in zip(knots,knots[1:])]

    def gain(g,w):
        return r3*g[-1]+sum(c*(b-a) for a,b,c in zip(g,g[1:],w))

    for i in range(20,30):
        l,r = Q(i,60),Q(i+1,60)
        wr,wl = weights(r),weights(1-l)
        for k,g in enumerate(versions):
            cost = base+(1-r)*gain(g,wr)+l*gain(versions[63-k],wl)
            if cost <= Q(49,10000):
                raise ArithmeticError("uncertified lift")
    print("Thirteen-edge section passes all quadratic tests but has no single-label lift.")


"""Exact lifts for every surviving thirteen-edge split."""
from fractions import Fraction as Q
TARGETS=[
 ((88,74),(61,41,34,32,31,31,31,32,34,38),40),
 ((76,59,59),(60,41,35,32,32,32,33,34,38),29),
 ((69,51,49,51),(59,41,36,34,34,34,35,39),18),
 ((65,47,44,44,46),(60,42,37,36,36,37,40),9),
 ((62,44,40,39,40,42),(62,44,40,39,40,42),0)]
def polyrows(left,right):
    def arm(lst):
        p,q=Q(1),Q(0)
        rows=[]
        for i in lst:
            t=Q(i,100)
            h=Q(9999,10000)/(1+t*t)
            a,b=(p-t*q)*h,(q+t*p)*h
            if a*p+b*q<=a*a+b*b:
                raise ArithmeticError("strict predecessor")
            p,q=a,b
            rows.append((p,q))
        return rows
    return [(Q(1),Q(0))]+arm(left)+[(x,-y) for x,y in reversed(arm(right))]
def checkpoly(rows,res=16):
    verts=[]
    for (a,b),(c,d) in zip(rows,rows[1:]+rows[:1]):
        det=a*d-b*c
        if det<=0:raise ArithmeticError("det")
        z,y=(d-b)/det,(a-c)/det
        projections=[p*z+q*y for p,q in rows]
        if max(projections)!=1 or projections.count(1)!=2 or min(projections)<-3:
            raise ArithmeticError("projection")
        verts.append((z,y))
    def moment(p,q):
        s,t=0,0
        for (z,y),(x,w) in zip(verts,verts[1:]+verts[:1]):
            det=z*w-y*x
            a,b=p*z+q*y,p*x+q*w
            if b>a:a,b=b,a
            full=det*(a*a+a*b+b*b)
            s+=full
            if b>=0:t+=full
            elif a>0:t+=det*a**3/(a-b)
        return s,t
    for axis in (0,1):
        turn=moment(axis,1-axis)[0]
        for j in range(-res,res+1):
            t=Q(j,res)
            S,A=moment(*((t,1) if axis else (1,t)))
            if 8*S-9*max(A,S-A)<=2*turn/(res*res):
                raise ArithmeticError("projected moment test")

def singleloss(rows,d,split):
    p,q=zip(*[(p,q+Q(d,100)*p) for p,q in rows])
    J=lift_integral([-x for x in p],q); K=lift_integral(p,q)
    e=Q(1,10**7)
    r3=K/J
    base=(1-3*(lift_root(r3*r3)+e))/2-r3
    amp=lift_root((1/max(q)-1/min(q))/(3*J))
    w=[amp*(1-a/(max(q) if a>0 else min(q))) for a in q]
    knots=[Q(x,16) for x in (0,1,2,3,4,6,8,12,16,24,32,48,64)]
    ss=[i for i in range(len(p)) if w[i]>0 and p[i]<0]
    if not J < 8*K or not 1<=len(ss)<=6:
        raise ArithmeticError("section input")
    def loss(S,t):
        h=[-x-t*w[i] if i in S else -x for i,x in enumerate(p)]
        if (all(x<=0 for x,v in zip(h,q) if v==0) and
                max(-x/v for x,v in zip(h,q) if v<0) <= min(-x/v for x,v in zip(h,q) if v>0)):
            return None  # The modified gauge vanishes.
        b=lift_integral(h,q)
        return b/J-1
    def dval(d):
        if d is None:return Q(1)
        if d<0:raise ArithmeticError("negative loss")
        return max(Q(0),1-lift_root(1/(1+d))-e)
    def gain(g,t):return r3*g[-1]+sum((b-a)*((1+t*x)**-2-(1+t*y)**-2)/(2*t*(y-x)) for a,b,x,y in zip(g,g[1:],knots,knots[1:]))
    if split <= 3:
        g=[]
        for t in knots:
            ds=[loss([i],t) for i in ss]
            g.append(dval(None if None in ds else sum(ds)))
        cost=base+gain(g,Q(2,3))/3
    else:
        gs=[]
        for k in range(1<<len(ss)):
            S={i for j,i in enumerate(ss) if (k>>j)&1}
            gs.append([dval(loss(S,t)) for t in knots])
        cost=min(base+(1-Q(a+1,60))*gain(g,Q(a+1,60))+Q(a,60)*gain(gs[-1-k],1-Q(a,60))
                 for k,g in enumerate(gs) for a in range(20,30))
    if cost <= Q(2,1000):
        raise ArithmeticError("asymmetric lift test")
    print("Nonroot split",split,12-split,"ratio x 10^6 and gap x 10^6, floored",
          1000000*J//K,1000000*cost//1)

def verify_splits():
    for k,(a,b,t) in enumerate(TARGETS,2):
        if (len(a),len(b))!=(k,12-k):
            raise ArithmeticError("arm lengths")
        rows=polyrows(a,b)
        checkpoly(rows)
        singleloss(rows,t,k)


from fractions import Fraction as Q
from itertools import combinations as pairs_of


def line_sum(a,b):
    return tuple(x+y for x,y in zip(a,b))


def signed_area_test(profiles):
    """Return a lower bound for M-/M+ independent of the transverse tilts.

    Each entry (h,g) gives a width h-g*z in |x+b*y|<=h-g*z.
    The input uses rationals, with the upper horizontal face at z=1.
    """
    profiles = [(Q(h),Q(g)) for h,g in profiles]
    if not all(h>0 and h>g for h,g in profiles):
        raise ArithmeticError("invalid widths")
    lower = max(h/g for h,g in profiles if g<0)
    n = len(profiles)
    cross = {(h-u)/(g-v) for (h,g),(u,v) in pairs_of(profiles,2) if g!=v}
    cuts = sorted({Q(0),Q(1)} | {t for t in cross if 0<t<1})
    D = [Q(0)]*n
    for a,c in zip(cuts,cuts[1:]):
        h,g = min(profiles,key=lambda w:2*w[0]-w[1]*(a+c))
        for i,(r,s) in enumerate(profiles):
            r -= h/2
            s -= g/2
            D[i] += (h*r*(c**2-a**2)/2 - (g*r+h*s)*(c**3-a**3)/3
                     + g*s*(c**4-a**4)/4)
    if min(D)<=0:
        raise ArithmeticError("nonpositive tilt bound")
    forms = {(2*h,-2*g,Q(0)) for h,g in profiles}
    forms.update(line_sum((r,-s,-D[i]),(h,-g,-D[j]))
                 for (i,(r,s)),(j,(h,g)) in pairs_of(enumerate(profiles),2))
    h,g,d = next(t for t in forms if t[2]<0)
    top = max(h,h+g*lower)/(-d)
    rectangle = [(lower,Q(0)), (Q(0),Q(0)), (Q(0),top), (lower,top)]

    def value(F,P):
        return F[0] + F[1]*P[0] + F[2]*P[1]

    def clip(poly,F):
        out = []
        for P,R in zip(poly,poly[1:]+poly[:1]):
            a,b = value(F,P),value(F,R)
            if a>=0:
                out.append(P)
            if a*b<0:
                out.append(tuple((a*v-b*u)/(a-b) for u,v in zip(P,R)))
        return out

    ans = Q(0)
    for F in sorted(forms):
        poly = clip(rectangle,F)
        for H in sorted(forms):
            poly = clip(poly,tuple(a-b for a,b in zip(H,F)))
            if len(poly)<3:
                break
        for A,B in zip(poly[1:],poly[2:]):
            O = poly[0]
            twice = (A[0]-O[0])*(B[1]-O[1]) - (A[1]-O[1])*(B[0]-O[0])
            if twice<0:
                raise ArithmeticError("reversed clipping polygon")
            u = [-P[0] for P in (O,A,B)]
            v = [value(F,P) for P in (O,A,B)]
            ans += twice*(sum(u)*sum(v)+sum(x*y for x,y in zip(u,v)))/48
    return ans


def verify_pair_example():
    slopes = [Q(i,1000) for i in [1521,607,139,-274,-804,-1702]]
    profiles = []
    eps = Q(10001,10000)
    h = Q(1)
    for i,g in enumerate(slopes):
        r = 1+g*slopes[i-1] if i else g
        h *= eps*(1+g*g)/r
        profiles.append((h,g))
    arbitrary_azimuth(profiles)
    ans = signed_area_test(profiles)
    print("Pair test, M-/M+ times 1000000, rounded down:",ans*1000000//1)
    c,m = Q(499,500),Q(501,500)
    if ans*(c*c/m)**2<=1:
        raise ArithmeticError("insufficient gap in transverse moment test")
    lower = max(h/g for h,g in profiles if g<0)

    def section(a,b):
        cross = {(h-u)/(g-v) for (h,g),(u,v) in pairs_of(profiles,2)}
        cuts = sorted({a,b} | {t for t in cross if a<t<b})
        val = Q(0)
        for r,s in zip(cuts,cuts[1:]):
            h,g = min(profiles,key=lambda w:2*w[0]-w[1]*(r+s))
            val += h*(s**3-r**3)/3-g*(s**4-r**4)/4
        return val

    ratio = section(lower,Q(0))/section(Q(0),Q(1))
    print("Section ratio times 1000000, rounded down:",ratio*1000000//1)
    if not 7<ratio<8:
        raise ArithmeticError("unexpected section moment ratio")


"""Bounds on the actual meridional profiles, at arbitrary azimuths."""
from fractions import Fraction as Q
from itertools import combinations as pairs_of
from math import isqrt


def arbitrary_azimuth(profiles):
    from bisect import bisect_right
    S = 10**8
    pi0,pi1 = 314159265,314159266
    n = len(profiles)
    def up(x):
        return -((-x)//1)
    def arctan(d,k):
        return sum(Q((-1)**j,d**(2*j+1)*(2*j+1)) for j in range(k))
    if not pi0 < S*(16*arctan(5,10)-4*arctan(239,3)) < pi1 or not S*(16*arctan(5,9)-4*arctan(239,4)) < pi1:
        raise ArithmeticError("pi")

    pairs=list(pairs_of(range(n),2))
    knots = {Q(0), Q(1)}
    for (a,b),(c,d) in pairs_of(profiles,2):
        if b!=d and 0<(a-c)/(b-d)<1:
            knots.add((a-c)/(b-d))
    knots=sorted(knots)
    ds, es = [Q(0)]*n,[Q(0)]*len(pairs)
    for x,y in zip(knots,knots[1:]):
        order=sorted(range(n),key=lambda j:2*profiles[j][0]-profiles[j][1]*(x+y))
        a,b=profiles[order[0]]
        def linear(h,g):
            return a*h*(y**2-x**2)/2-(b*h+a*g)*(y**3-x**3)/3+b*g*(y**4-x**4)/4
        for i,(h,g) in enumerate(profiles):
            ds[i]+=linear(h-a/2,g-b/2)
        for k,(i,j) in enumerate(pairs):
            h,g=profiles[min((i,j),key=order.index)]
            es[k]+=linear(h-a,g-b)
    D=[up(S*v) for v in ds]
    E=[(S*v)//1 for v in es]
    if min(E)<0:
        raise ArithmeticError("negative correction")
    # At high M choose horizontal axis along strip 1 (zero based).
    ratio=Q(1007,1000)
    if not ratio * Q(999,1000)**4 > Q(1001,1000)**2:
        raise ArithmeticError("neighborhood")
    cap=30*S
    if not (max(D)+D[1] < cap and
            (cap**2-(max(D)+D[1])**2)*signed_area_test(profiles)>ratio*cap**2):
        raise ArithmeticError("large positive moment")

    def arcs(M):
        # Upper bounds on projective angle separations in units of 1/S.
        P=[0]*(n*n)
        def trig(t):
            # Integer downward Taylor enclosures for sine and 2(1-cos(t/2)).
            a=t*t
            T=S*S
            u=t*(5040*T**3-840*a*T*T+42*a*a*T-a**3)//(5040*T**3)
            v=a*(48*T-a)//(192*S**3)
            return u,v
        for k,(i,j) in enumerate(pairs):
            left=0
            right=(pi1+1)//2
            while right-left>1:
                t=(left+right)//2
                u,v=trig(t)
                if M*u+E[k]*v>(D[i]+D[j])*S:
                    right=t
                else:
                    left=t
            P[n*i+j]=P[n*j+i]=right
        result=P.copy()
        for i,j in pairs:
            s=P[n+i]+P[n+j]
            v=P[n*i+j]
            result[n*i+j]=result[n*j+i]=min(v,s) if s+v<pi0 else s
        return result

    # Valid tangent pairs (b,a) satisfy asin(u)>=b*u/S-a/S for 0<=u<=1.
    table=[]
    thresholds=[]
    for j in range(157):
        x=Q(j,100)
        t=Q(1)
        cosine, sine=t,x
        for k in range(1,10):
            t*=-x*x/((2*k-1)*2*k)
            cosine+=t
            sine+=x*t/(2*k+1)
        t*=-x*x/(19*20)
        table.append((S//(cosine+t),up(S*((sine+x*t/21)/cosine-x))))
        thresholds.append((sine*S)//1)

    def mesh(widths):
        v=[(w*S)//1 for w in widths]
        x=min(v)
        if x<=0:
            return 0,[]
        area=pi0*x*x
        panels=[]
        for _ in range(76):
            y=min([x+max(1,x//8)]+[i for i in v if i>x])
            ids=[j for j in range(n) if v[j]<=x]
            terms=[]
            for j in ids:
                u=2*S*v[j]//(x+y)
                b,a=table[max(0,bisect_right(thresholds,u)-1)]
                terms.append((j,b*v[j]-a*x,b*v[j]-a*y))
            panel=[(n*i+j,l+h,m+g) for i,l,m in terms for j,h,g in terms if i<=j]
            panels.append((x,y,panel))
            x=y
        return area,panels

    def section(data,P):
        area,panels=data
        for x,y,panel in panels:
            low=high=None
            for k,l,r in panel:
                u,v=l-x*P[k],r-y*P[k]
                if low is None or u<low:
                    low=u
                if high is None or v<high:
                    high=v
            if low<=0:
                break
            if high<0:
                area+=(y-x)*low*low//(low-high)
                break
            area+=(y-x)*(low+high)
        return isqrt(area//(4*S))

    count=20
    length=min(-h/g for h,g in profiles if g<0)
    data=[mesh([h+g*length*j/count for h,g in profiles]) for j in range(count)]
    M=rounds=0
    while M<cap:
        P=arcs(M)
        roots=[section(row,P) for row in data]+[0]
        acc=sum(4*j*(a*a+a*b+b*b)+a*a+2*a*b+3*b*b
                for j,(a,b) in enumerate(zip(roots,roots[1:])))
        v=(acc*length**2)//(12*count*count*S*ratio)
        if v<=M or rounds>=650:
            raise ArithmeticError(("azimuth step",rounds,M,v))
        M=v
        rounds+=1
    print("Meridional strips at all azimuths excluded, steps",rounds)


def verify_equal_turns():
    """Integer boxes bounding the lift of each six-turn section."""
    S = 10**8
    knots = (0,1,2,3,4,6,8,12,16,24,32,48,64)


    def cube(a,b):
        # floor of the positive cube root of a/b.
        z = 1 << max(0,(a.bit_length()-b.bit_length()+3)//3)
        if a<b:
            return 0
        while True:
            t = (2*z+a//(z*z*b))//3
            if t>=z:
                return z
            z=t


    def integral(rows,up=False):
        # Twice the integral on y >= 0. Both input and output are scaled by S.
        hull=[]
        for q,h in sorted(rows):
            if hull and hull[-1][0]==q:
                hull.pop()
            while hull:
                v,w,a,b=hull[-1]
                if (w-h)*b>a*(q-v):
                    break
                hull.pop()
            x,y=(w-h,q-v) if hull else (0,1)
            hull.append((q,h,x,y))
        val=0
        if not hull or hull[-1][0]<=0:
            return None
        for i,(q,h,a,b) in enumerate(hull):
            c,d=hull[i+1][2:] if i+1<len(hull) else (1,0)
            x,y=h*b+q*a,h*d+q*c
            if min(x,y)<=0:
                return None
            if q:
                val+=2*S**5*((b*y)**3-(d*x)**3)//(3*q*(x*y)**3)
            else:
                val+=2*S**5*(b*c-a*d)//(h**4*b*d)
        return val+(len(hull) if up else 0)


    def enclose(m,n,epsilon):
        # For |t-m/n| <= 1/n the i-th complex normal is (1-it)^(-i),
        # here using the imaginary unit inside and the row index outside.
        out=[]
        p,q,d=1,0,1
        for i in range(1,7):
            p,q,d=n*(n*p-m*q),n*(m*p+n*q),(n*n+m*m)*d
            u,v,w=n*(n*p-m*q),n*(m*p+n*q),(n*n+m*m)*d
            # Derivative = i times the imaginary unit times the next normal.
            err=epsilon+S*i*(i+1)//(2*n*n)+3
            a,b=S*p//d,S*q//d
            ep,eq=S*i*abs(v)//(w*n)+err,S*i*abs(u)//(w*n)+err
            out.append((a-ep,a+ep,b-eq,b+eq))
        return out


    def obstruction(box,m):
        a,b,c,d=box[m]
        if b<0 or max(g for e,f,g,h in box[:m+1])>d:
            return True
        if d<=0:
            return True
        rows=[]
        peak=c
        for e,f,g,h in box[m:]:
            # Maximal radial factor for this and following rows
            peak=max(g,peak)
            mult=max(d,peak)
            rows.append(((d*h+mult-1)//mult,(-d*e+mult-1)//mult,-(d*max(0,g)//mult)))
        # For y >= 0 a row is bounded above by max(0,h+q*y),
        # its opposite by max(0,h+n*y), in this integer scaling.
        outer=[(q,h) for q,h,n in rows]
        if max(3*h for q,h in outer)<S:
            return True
        if c<=0:
            return False
        Kup=integral([(g,e) for e,f,g,h in box[:m+1]]+[(0,S)],True)
        if not Kup:
            return False
        Jlo=integral(outer)
        if not Jlo:
            return False
        if Jlo>8*Kup:
            return True
        if 1000*Jlo<19**3*Kup:
            return False
        amp=cube(S**5,12*Kup*d)
        fall=[amp*max(0,c-q)//c for q,h in outer]
        # Only the single largest line can lose to the runner-up at each y.
        J0=integral(outer,True)
        candidates=[(i,[(n,h)]+outer[:i]+outer[i+1:])
                    for i,(q,h,n) in enumerate(rows) if fall[i] and i]
        s0,y0,twice=0,S,0
        for k in knots[1:]:
            Jstar=Jlo
            for i,base in candidates:
                q,h=outer[i]
                z=integral(base+[(q,h-fall[i]*k//16)])
                if z is None:
                    return False
                Jstar+=max(0,z-J0)
            w=464*max(0,S-1-cube(S**3*Jlo,Jstar))//1000
            s=536*k*S//16000
            y=S+s-w
            # Integrate twice the inverse cube of a linear interpolant.
            twice+=S**3*(s-s0)*(y+y0)//(y*y0)**2
            y0,s0=y,s
        twice+=S**3//y0**2
        r2=1+cube(S**3*Kup**2,Jlo**2)
        return (twice-3*r2)*Jlo>2*(S-w)*Kup


    def verify_chain(epsilon=250000):
        stack=[(1,2)]
        cells=depth=0
        while stack:
            m,n=stack.pop()
            if 3*(m-1)**2>=n*n:
                continue
            box=enclose(m,n,epsilon)
            if any(d<0 for a,b,c,d in box) or all(-3*a<S for a,b,c,d in box):
                continue
            if not all(obstruction(box,i) for i in range(6)):
                if n>2**19:
                    raise ArithmeticError(("six-turn box not certified",m,n))
                stack.extend([(2*m-1,2*n),(2*m+1,2*n)])
            else:
                cells+=1
                depth=max(depth,n)
        print("Six-turn chains",cells,depth)


    def joint(a,b,m,n):
        # u=a/b +/-1/b, t=m/n +/-1/n
        p,q,d=b*b,a*b,a*a+b*b
        box=[]
        for j in range(6):
            u,v,w=n*(n*p-m*q),n*(m*p+n*q),(n*n+m*m)*d
            x,y,z=b*(b*p-a*q),b*(a*p+b*q),(b*b+a*a)*d
            err=S//(b*b)+S*j//(n*b)+S*j*(j+1)//(2*n*n)+6
            ep,eq=S*j*abs(v)//(w*n)+S*abs(y)//(z*b)+err,S*j*abs(u)//(w*n)+S*abs(x)//(z*b)+err
            f,g=S*p//d,S*q//d
            box.append((f-ep,f+ep,g-eq,g+eq))
            p,q,d=u,v,w
        return box


    def verify_joint():
        stack=[(i,1,1,2) for i in [1,3]]
        cells=depth=0
        while stack:
            a,b,m,n=stack.pop()
            box=joint(a,b,m,n)
            if any(d<0 for e,f,c,d in box) or all(-3*e<S for e,f,c,d in box):
                continue
            if not all(obstruction(box,i) for i in range(6)):
                if n>2**16:
                    raise ArithmeticError(("joint box not certified",a,b,m,n))
                if n>=4*b:
                    stack.extend([(2*a+j,2*b,m,n) for j in (-1,1)])
                else:
                    stack.extend([(a,b,2*m+j,2*n) for j in (-1,1)])
            else:
                cells+=1
                depth=max(depth,n)
        print("Joint chains",cells,depth)
    verify_chain()
    verify_joint()


def verify_supplements():
    check_reshetov()
    verify_areas()
    print("Height and diameter", diameter_nine())
    verify_projected()
    verify_lift()
    verify_splits()
    verify_equal_turns()
    verify_five_profiles()
    verify_orbit_depth()
    verify_pair_example()
    verify_two_mirrors()
    verify_threefold()
    verify_rotations()


if __name__ == "__main__":
    from collections import Counter
    import json
    verify_supplements()
    verify11()
    verify12()
    verify_sibling_group()
    verify_cut12()
    verify8()
    checkdual()
    extra, remaining = verify_paths12(short12)
    if extra != 117 or len(remaining) != 397:
        raise ArithmeticError("unexpected tree counts")
    print("Twelve-label tests passed, including every path row.")
    print("Extra cases removed by slot comparison", extra)
    print("Unresolved out of 12486", len(remaining))
    print("Deepest possible mark in unresolved cases",
          sorted(Counter(max(map(len,v)) for i,p,v in remaining).items()))
    print("Unresolved tree indices (zero-based)", [i for i,p,v in remaining])
    print(json.dumps({"interval":["13","14"]}))
