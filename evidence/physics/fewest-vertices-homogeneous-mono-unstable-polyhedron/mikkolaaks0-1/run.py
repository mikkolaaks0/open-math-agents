"""Vertex blocker bounds and two convex hulls. Python 3.12, standard library."""
from fractions import Fraction as Q
from itertools import product
import json

if not __debug__:
    raise ArithmeticError("run with assertions enabled")

# LP: for direction opposite a centered vertex, the three greatest
# projections must sum to at least the length of that vertex.
def check_lower():
    # cos(pi/5)^5=(11+5*sqrt(5))/64
    a=Q(7,20)
    assert 64*a-11>0 and (64*a-11)**2 > 125
    assert a+Q(1,20)==Q(2,5)
    assert 2*a+Q(1,4)<1
    assert a+Q(1,4)+Q(1,8)<1
    # Long arm split cases. Certify the Chebyshev bounds at R0.
    for R,x,bs in [(Q(17,10),-Q(10,17),(Q(3,4),Q(6,7),Q(91,100))),
                   (Q(47,20),Q(7,47),(Q(89,100),Q(469,500),Q(24,25)))]:
        vals=[]
        for m,b in enumerate(bs,3):
            assert b > {3:Q(1,2),4:Q(3,4),5:Q(5,6)}[m]
            u,v=1,b
            for _ in range(m-1):
                u,v=v,2*b*v-u
            assert v>x
            vals.append(b**m)
        assert sum(vals)<R
    assert (Q(17,10)-1)/2==Q(47,20)-2==a
    # Enumerate every increasing parent list (duplicates harmless).
    count=0
    for n in range(4,8):
        for par in product(*(range(i) for i in range(1,n))):
            count+=1
            g=[[] for _ in range(n)]
            for j,i in enumerate(par,1):
                g[j].append(i)
                g[i].append(j)
            def distance(i,j=-1):
                return max([0]+[1+distance(k,i) for k in g[i] if k!=j])
            if distance(0)<4 or max(map(distance,range(n)))<=5:
                continue
            assert n==7 and sorted(map(len,g))==[1,1,2,2,2,2,2]
            assert distance(0) in (4,5,6)
    assert count==870
    print('Parent lists checked',count)

check_lower()

from fractions import Fraction as Q
from math import factorial
lo=Q(3141592653589793,10**15)
hi=lo+Q(1,10**15)
def at(d,k):return sum(Q((-1)**i,(2*i+1)*d**(2*i+1)) for i in range(k))
assert lo<16*at(5,14)-4*at(239,5)<16*at(5,13)-4*at(239,4)<hi
lo=16*at(5,32)-4*at(239,13)
hi=16*at(5,31)-4*at(239,14)
L=[Q(1),lo/4]; H=[Q(1),hi/4]
for j in range(2,21):
    a=Q(j*(j-1),4)
    L.append((lo/2)**j/2-a*H[j-2])
    H.append((hi/2)**j/2-a*L[j-2])
def estimate(p,n):
    q=[Q(1)]
    s=0
    for i in range(n+1):
        for j,c in enumerate(q):s+=c*(L if (n%2==1)==(c>0) else H)[j]/factorial(i)
        z=[Q(0)]*(len(q)+2)
        for j,b in enumerate(q):
            for l,c in enumerate(p):z[j+l]+=b*c
        q=z
    return s
assert (4*hi/3)**2 < 3*Q(121,50)**2
for p in range(1,7):
    x=estimate([0,0,Q(2,p)],7)
    y=estimate([0,0,Q(-2,7-p)],10)
    if p==4:
        h=Q(2,25)
        x1=estimate([Q(-3,2)*h*h,h,Q(1,2)],7)
        y1=estimate([0,2*h,-1],10)
        assert 50*x1>121*y>0 and 50*x>121*y1>0
    else:
        assert 50*x>121*y>0

from fractions import Fraction
from itertools import combinations
if not __debug__:
    raise ArithmeticError('Run without -O')

def check14(V):
    n = len(V)
    assert n == len(set(V)) == 14
    def sub(v,w):
        return tuple(i-j for i,j in zip(v,w))
    def dot(v,w):
        return sum(i*j for i,j in zip(v,w))
    def cross(v,w):
        return tuple(v[k-2]*w[k-1]-v[k-1]*w[k-2] for k in range(3))
    total = 0
    moments = [0]*3
    facets = []
    for I in combinations(range(n),3):
        a,b,c = (V[j] for j in I)
        h = cross(sub(b,a),sub(c,a))
        if not any(h): continue
        gaps = [dot(h,sub(p,a)) for j,p in enumerate(V) if j not in I]
        if min(gaps)<0<max(gaps): continue
        assert min(gaps)>0 or max(gaps)<0
        facets.append(I)
        # Apex V[0] belongs to the convex hull. Boundary triangles
        # through it yield zero volume, all others partition the solid.
        vol6 = abs(dot(h,sub(V[0],a)))
        total += vol6
        for k in range(3):
            moments[k] += vol6*(V[0][k]+a[k]+b[k]+c[k])
    assert total>0 and len(facets)==2*n-4
    edges = {e for face in facets for e in combinations(face,2)}
    assert len(edges)==3*n-6 and set.union(*map(set,edges))==set(range(n))
    gaps = []
    for i,p in enumerate(V):
        d = tuple(4*total*p[k]-moments[k] for k in range(3))
        best = max((dot(d,sub(q,p)),j) for j,q in enumerate(V) if i!=j)
        assert tuple(sorted((i,best[1]))) in edges
        gaps.append(best)
    assert gaps[0][0]<0 and all(g[0]>0 for g in gaps[1:])
    return total, moments, gaps

strong14 = ((-5529965,-250074,-270831),(-3656500,-2936228,-126523),(-1805971,-4003032,-19355),(-33824,-4212893,77117),(1538660,-3747363,125596),(2608196,-2930719,208869),(3267705,-1905721,162395),(3485017,954116,192215),(3103145,2099529,80692),(2338100,3027640,79518),(1024250,3822276,-35719),(-501857,4041536,-108827),(-2102011,3668672,-178360),(-3739948,2556260,-240892))

def check_metric(V):
    t,moments,gaps = check14(V)
    # Relative perturbation of the normalized affine metric.
    threshold = Fraction(101**2-100**2,101**2+100**2)
    barrier = Fraction(1,100)
    cosines=[]
    for i,p in enumerate(V):
        d = tuple(4*t*x-y for x,y in zip(p,moments))
        for j,q in enumerate(V):
            if i==j: continue
            e = tuple(x-y for x,y in zip(q,p))
            c = sum(x*y for x,y in zip(d,e))
            sq = Fraction(c*c,sum(x*x for x in d)*sum(x*x for x in e))
            if i!=0 and j==gaps[i][1]:
                assert c>0 and sq>threshold**2
                cosines.append((sq,i,j))
            else:
                assert c<0 and sq>barrier**2
    sq,i,j=min(cosines)
    assert (i,j)==(8,9) and len(cosines)==13 and threshold**2 < sq < barrier**2
    print('Squared critical cosine:',sq,'active pair',i,j)
    return sq


upper_sq=check_metric(strong14)


small14=((-105,-1,-6),(-72,-55,-3),(-41,-77,-1),(-4,-84,1),(31,-74,2),(53,-56,5),(65,-35,2),(71,20,5),(63,42,1),(47,60,2),(22,74,0),(-7,78,-2),(-43,70,-4),(-69,51,-5))
shifted=tuple((x+17,y+3,z) for x,y,z in small14)
assert max(abs(i) for v in shifted for i in v)==88
t,m,g=check14(shifted)
assert t==178726
for i in range(1,14):
    d=[4*t*x-y for x,y in zip(shifted[i],m)]
    assert 800*4*t*g[i][0]>sum(x*x for x in d)
print('Small integer example, six times volume',t)
print(json.dumps(dict(interval=['8','14'])))
