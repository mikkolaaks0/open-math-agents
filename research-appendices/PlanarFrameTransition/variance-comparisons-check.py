"""Exact interval certificates for further planar-frame threshold comparisons."""
from fractions import Fraction as F
from math import isqrt, comb
from pathlib import Path
from sys import argv

D = 1 << 19
K = 10**8


def floor_k(x):
    return x.numerator*K//x.denominator


def ceil_k(x):
    return -floor_k(-x)


def root_up(x, q, scale=K):
    a,b=q.numerator,q.denominator
    lo,hi=0,2*scale
    t=x.numerator**a * scale**b; den=x.denominator**a
    while hi-lo>1:
        j=(hi+lo)//2
        if j**b*den>t: hi=j
        else: lo=j
    return hi


def ceiling_sqrt(x):
    a=isqrt(x)
    return a+(a*a<x)


def parameters(n,q,r,count):
    b=(1-r)/2; v=root_up(b,q,10**14); w=root_up(r,2*q,10**14)
    assert 2*v+((n-3)//2)*w < 10**14
    assert 2**(q.denominator-q.numerator)*(n-1)**q.denominator < n**q.denominator
    z=F(root_up(F(2),1-q)-1,K)
    assert z**q.denominator < 2**(q.denominator-q.numerator)
    term=F(1); tail=z-1; gam=[floor_k(tail)]
    for m in range(1,2*count+1):
        term *= (q-m+1)/m
        if m%2==0:
            tail += z*term
            gam.append(floor_k(tail))
    beta=ceil_k(1-z*(q+F(3,4)*q*(q-1)*(q-2)/6))
    assert min(gam)>0 and 0<=beta<K
    c=1-q*z
    # z<=2^(1-q)<z+1/K.
    return gam,beta,floor_k(c-q/K),ceil_k(z+1/F(K)-1+c),floor_k(c-q/K-(z+1/F(K))*q*(q-1)*(q-2)/6)


def verify(n,q,r,num_moments,phase):
    gam,beta,odd_lower,loss_upper,tail5=parameters(n,q,r,num_moments)
    # An upper bound for 1/(1-q) gives a rational lower bound on tau.
    h=-(q.denominator//(q.numerator-q.denominator))
    assert F(1,1-q) <= h
    todo=[((0,D),(0,D),(0,D),(0,n*D//2))]
    passed=skip=split=0
    while todo:
        box=todo.pop(); (sl,sh),(zl,zh),(rl,rh),(ml,mh)=box
        if zl>sh: skip+=1; continue
        sl=max(sl,zl); zh=min(sh,zh)
        tl=rl*(2*D-rl)//D; th= -(-(rh*(2*D-rh))//D)
        v=isqrt(rl*(2*D-rl))
        w2=sh*sh-zl*zl; w=isqrt(w2); w+=w*w<w2
        vh=ceiling_sqrt(rh*(2*D-rh))
        wl=isqrt(max(0,sl*sl-zh*zh))
        if phase==1:
            yl=max(0,v-w,wl-vh)
            yh=max(vh-wl,w-v)
        else:
            yl=v+wl
            yh=vh+w
        g=max(0,zl+rl-D,D-zh-rh)
        ml=max(ml,(D*D-sh*sh)//D,(2*D-rh)*(D-zh)//D,
               ((n-1)*rl*(2*D-rl)+yl**2)//((n-1)*D),
               (2*D*((n-1)*D)**h)//(n*D+sh)**h,
               tl+g*(2*D-g)//D)
        uh=max(0,mh-tl)
        if n>=15 and uh<D and zh+D-rl+uh<2*D:
            meanpart=yl**2//((n-1)*D)
            if uh and g:
                ml=max(ml,tl+meanpart+(D-uh)*g*g//(uh*D))
            c=max(0,(D-rh)*v//D-yh*uh//((n-1)*D)-1)
            ml=max(ml,tl+meanpart+c*c//((n-1)*D))
        if ml>mh: skip+=1; continue
        b=2*ml*(n*D-ml)//D
        needed=K*D-(K-beta)*sl*sl//D
        if gam[0]*b>=needed: passed+=1; continue
        ul,uh=max(0,ml-th),max(0,mh-tl)
        j=max(0,(D-th)*ml//D,
              (min(tl*(D-tl),th*(D-th))+min(ul*(D-ul),uh*(D-uh)))//D)
        bp=max(0,(D-2*mh)*b//D,2*(n*D-4*mh)*j//D)
        # Bound the exceptional row above using mh in the first term
        # and ml in the subtracted coefficient of the second term.
        br=max(0,b-2*mh - (2*(n*D-2*ml)*th+D-1)//D)
        f=max(0,D-2*uh)
        low=gam[0]*b+gam[1]*max(bp,br*f//D)
        run=br*f//D
        for c in gam[2:]:
            run=run*f//D
            low+=c*run
        if low>=needed: passed+=1; continue
        if n>=13 and uh<D and zh+D-rl+uh<2*D:
            vh = isqrt(rh*(2*D-rh)); vh += vh*vh < rh*(2*D-rh)
            rho = min(sh, ((D-rl)*zh+(vh*w if phase==1 else -v*wl)+D-1)//D)
            H = max(0,(n-1)*D-ml-(n*D-2*mh)*tl//D)
            Hlo = max(0,(n-1)*D-mh - ((n*D-2*ml)*th+D-1)//D)
            ub=uh
            if n>=15:
                variance=max(0, uh-yl**2//((n-1)*D))
                v1=(ceiling_sqrt(2*yh*yh)+n-2)//(n-1)
                v2=isqrt(variance*D)
                v2 += v2*v2<variance*D
                ub=min(ub,((v1+v2)**2+D-1)//D)
                wV=(n-2)*variance*D
                v3=isqrt(wV//(n-1))
                v3+= v3*v3*(n-1)<wV
                ymax=min(vh,(yh+(n-2))//(n-1)+v3)
            rest=max(0,D+sl*sl//D-2*rho)
            M=n-1
            varlo=max(0,ul-(yh*yh+M*D-1)//(M*D))
            sg=( (D-rl)*vh + ymax*uh +D-1)//D
            rest+=max(0,(M*varlo*D-sg*sg)//(2*D))
            if rest>0 and ymax<D:
                # Bound the fourth perpendicular moment of ordered cross pairs.
                m=(yh+M-1)//M
                a=2*m
                babs=ceiling_sqrt(2*variance*D)
                num=M*M*a**4+12*a*a*M*variance*D+8*a*babs*M*variance*D+4*M*variance**2*D**2
                # num/(2D^4) bounds sum(y_i+y_j)^4.
                den=8*(D*D-ymax*ymax)**2*rest
                ub=min(ub,(num*D**2+den-1)//den)
            safeu=max(1,ub)
            shift=(2*D//safeu).bit_length()-1
            scaled=safeu<<shift
            y = D*(2*D-scaled)//(2*D+scaled)
            term=y
            lg=term
            for hlog in range(3,14,2):
                term=term*y*y//(D*D)
                lg+=term//hlog
            logtwo=sum((2*D)//(j*3**j) for j in range(1,22,2))
            logbound=shift*logtwo+2*lg
            coeff=((q.denominator-q.numerator)*K*logbound)//(q.denominator*D)
            coeff+=coeff*coeff//(2*K)
            rest=max(0,D+sl*sl//D-2*rho)
            alt=2*gam[0]*(n-1)*D-2*loss_upper*H+2*odd_lower*(D-rho)+coeff*rest
            if n>=15:
                rootu=isqrt(uh*D); rootu += rootu*rootu<uh*D
                ymax=min(ymax,rootu)
                # The angular dot bound increases over y<=v. If the box upper
                # bound for y exceeds v_lower, use the safe separate maxima.
                co=isqrt(D*D-ymax*ymax);co+=co*co<D*D-ymax*ymax
                ad=min(D,D-rl+rootu,(D-rl)*D//D+(vh*ymax+D-1)//D)
                if ymax<=v: ad=min(ad,((D-rl)*co+vh*ymax+D-1)//D)
                bonus=gam[1]*(D*D-ad*ad)//(D*D)+odd_lower*(D-ad)//D
                bonus+=tail5*ad*(D*D-ad*ad)//(D**3)
                alt+=2*bonus*Hlo
                alt+=2*gam[2]*(D*D-ad*ad)*Hlo*Hlo//((D**3)*(n-1))
                hnum,hden=q.denominator-q.numerator,q.denominator
                if coeff*hden>=K*hnum:
                    alt+=max(0,K*hnum*(br-2*rest)//(2*hden))
            if alt>=K*(D-sl*sl//D): passed+=1; continue
        axis=max(range(4),key=lambda j:box[j][1]-box[j][0])
        a,b=box[axis]; c=(a+b)//2
        if not a<c<b:
            raise RuntimeError((box,ml,mh,low,needed))
        todo.append(box[:axis]+((a,c),)+box[axis+1:])
        todo.append(box[:axis]+((c,b),)+box[axis+1:])
        split+=1
    assert passed+skip==split+1
    return passed, skip, split


if __name__=="__main__":
    rows=Path(__file__).with_name("variance-parameters.tsv").read_text().splitlines()[1:]
    assert [int(r.split()[0]) for r in rows]==list(range(75,100,2))
    for row in rows:
        ns,qs,rs,ms,*counts=row.split()
        n,q,r,m=int(ns),F(qs),F(rs),int(ms)
        if len(argv)==1 or str(n) in argv:
            results=[verify(n,q,r,m,phase) for phase in (1,-1)]
            assert tuple(map(int,counts))==results[0]+results[1]
            print(n,q,r,m,results,flush=True)
