"""Verify the uniform removal disjunction for every odd N >= 101, exactly."""
from fractions import Fraction as F
from math import isqrt

D = 1 << 13
C = F(16,25)
N = 101
L, E1, E2, E3, beta = F(693,1000),F(193,1000),F(109,1000),F(76,1000),F(182,1000)
margin=F(1,10000)


def sqrt_lo(x):
    return F(isqrt((x.numerator*D**2)//x.denominator),D)


def sqrt_hi(x):
    l=sqrt_lo(x)
    return l if l*l==x else l+F(1,D)


def verify():
    todo=[((0,D),(0,D),(0,D),(0,2*D))]
    energy=remove=empty=split=0
    while todo:
        box=todo.pop()
        (sl,sh),(zl,zh),(rl,rh),(ml,mh)=[(F(l,D),F(h,D)) for l,h in box]
        if zl>sh: empty+=1; continue
        sl=max(sl,zl); zh=min(sh,zh);mh=min(mh,F(17,10))
        tl=rl*(2-rl);th=rh*(2-rh)
        g=max(0,zl+rl-1,1-zh-rh)
        ml=max(ml,F(2,25),1-sh*sh,(2-rh)*(1-zh),tl+g*(2-g))
        if ml>mh: empty+=1; continue
        ul,uh=max(0,ml-th),max(0,mh-tl)
        b=2*ml*(1-mh/N)
        J=max(0,(1-th)*ml,min(tl*(1-tl),th*(1-th))+min(ul*(1-ul),uh*(1-uh)))
        b1=max(0,(1-2*mh)*b,2*(1-4*mh/N)*J)
        br=max(0,b-2*(mh/N+th))
        f=max(0,1-2*uh)
        gain=C*(L*b+E1*max(b1,br*f)+E2*br*f**2+E3*br*f**3-beta*sh*sh/N)
        if gain>=1-sl*sl:energy+=1;continue
        if uh<1 and zh+1-rl+uh<2:
            ds=uh/(1+sqrt_lo(1-uh))
            rho=min(sh,(1-rl)*zh+sqrt_hi(th)*sqrt_hi(max(0,sh*sh-zl*zl)))
            row=C*(L*(1-F(1,N))-(1-tl+mh/N))
            # rho -> rho - sl^2 + (1+sl^2-2rho)/(N-1) increases in rho
            # and decreases in sl^2. The actual residual norm term is nonnegative.
            loss=rho-sl*sl+max(0,1+sl*sl-2*rho)/(N-1)+ds
            if row>=loss+margin:remove+=1;continue
        axis=max(range(4),key=lambda i:box[i][1]-box[i][0])
        a,b=box[axis];m=(a+b)//2
        if not a<m<b: raise RuntimeError((box,ml,mh,gain,1-sl*sl))
        todo.append(box[:axis]+((a,m),)+box[axis+1:])
        todo.append(box[:axis]+((m,b),)+box[axis+1:])
        split+=1
    assert energy+remove+empty==split+1
    return energy,remove,empty,split


if __name__=="__main__":
    print("energy, removal, infeasible, split:", *verify())
