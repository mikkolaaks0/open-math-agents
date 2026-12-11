"""Replay a rational certificate for the seven-vector scalar inequality."""
from fractions import Fraction
from math import comb

def add_linear_term(coeffs, d_power, scalar):
    for j in range(d_power + 1):
        coeffs[9*j] += scalar * comb(d_power, j) * 2**j * (-1)**(d_power-j)

def coefficients():
    a = [0]*46
    a[8], a[9] = 200000, -200000
    for d, c in ((0,-8005),(2,8005-2670),(4,2670),(3,-1976),(1,1976+2019),(5,-2019)):
        add_linear_term(a, d, c)
    assert not any(a[:8]) and sum(a)==0
    a = a[8:]
    ps, cur = [], 0
    for c in a[:-1]:
        cur += c
        ps.append(cur)
    assert cur == -a[-1]
    return ps  # numerator = u^8 * (1-u) * sum_j ps[j] u^j

def shifted_prefix(cs, start, den):
    degree = len(cs) - 1
    b = [sum(cs[k] * comb(k, j) * start**(k-j) * den**(degree-k)
             for k in range(j,degree+1)) for j in range(degree+1)]
    accum, out = 0, []
    for v in b:
        accum += v
        out.append(accum)
    return out

def intervals(cs):
    todo=[(0,1)]
    result=[]
    while todo:
        i,d=todo.pop()
        vals=shifted_prefix(cs,i,d)
        if min(vals)>=0:
            result.append((i,d,vals))
        else:
            assert d < 1<<15
            todo.extend(((2*i+1,2*d),(2*i,2*d)))
    return result

if __name__ == "__main__":
    cs = coefficients()
    leaves = intervals(cs)
    endpoint = Fraction(0)
    for start, denominator, values in leaves:
        assert Fraction(start, denominator) == endpoint
        assert min(values) >= 0
        endpoint = Fraction(start + 1, denominator)
    assert endpoint == 1
    print("Verified", len(leaves), "dyadic intervals for the degree", len(cs) - 1, "polynomial.")
