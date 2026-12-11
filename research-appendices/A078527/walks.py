"""Verify an alternate construction for the previously solved OEIS A078527."""
from math import isqrt


def adjacent(v):
    x, y = v
    return ((x+1,y),(x-1,y),(x,y+1),(x,y-1))


def dimensions(m):
    r = isqrt(4*m-3)+1
    for w in range((r+1)//2, r-1):
        h = r-w-1
        t = m-w*h
        if h >= 2 and 4 <= t <= w:
            return w,h,t


def peel(w,h,t):
    vertices = [(t-1,1),(t-1,0),(t,0),(t,1)]
    vertices += [(x,1) for x in range(t+1,w+1)]
    vertices += [(w,y) for y in range(2,h+1)]
    vertices += [(x,h) for x in range(w-1,0,-1)]
    vertices += [(1,y) for y in range(h-1,-1,-1)]
    vertices += [(x,0) for x in range(2,t-1)]
    vertices += [(x,1) for x in range(t-2,1,-1)]
    for y in range(2,h):
        cols = range(2,w) if y%2==0 else range(w-1,1,-1)
        vertices += [(x,y) for x in cols]
    return vertices[::-1]


def exceptional(m):
    n=m-1
    target=n-isqrt(4*n+1)-2
    def search(path,visited,count):
        free=[u for u in adjacent(path[-1]) if u not in visited]
        if len(path)==m:
            return path if len(free)==0 and count==target else None
        if len(free) not in (2,3) or count>target:
            return None
        for u in free:
            result=search(path+[u],visited|{u},count+(len(free)==2))
            if result is not None:
                return result
    return search([(0,0),(1,0)],{(0,0),(1,0)},0)


def check(path,m):
    assert len(set(path))==len(path)==m
    x,y=path[0]
    dx,dy=path[1][0]-x,path[1][1]-y
    path=[((a-x)*dx+(b-y)*dy,(b-y)*dx-(a-x)*dy) for a,b in path]
    assert path[:2]==[(0,0),(1,0)]
    visited=set()
    count=0
    for i,v in enumerate(path):
        visited.add(v)
        free=set(adjacent(v))-visited
        if i==m-1:
            assert not free
        else:
            assert path[i+1] in free
            if i:
                assert 2<=len(free)<=3
                count+=len(free)==2
    assert count==m-3-isqrt(4*m-3)


if __name__=="__main__":
    missing=[]
    for m in range(8,10001):
        d=dimensions(m)
        if d is None:
            missing.append(m)
            check(exceptional(m),m)
        elif m<=500 or m%100==0:
            check(peel(*d),m)
    assert missing==[8,9,10,11,13],missing
    print("Dimensions passed m=8..10000; every visit verified up to 500, then each multiple of 100.")
    for m in missing:
        p=exceptional(m)
        print(m,''.join({(1,0):'E',(-1,0):'W',(0,1):'N',(0,-1):'S'}[b[0]-a[0],b[1]-a[1]]
                        for a,b in zip(p,p[1:])))
