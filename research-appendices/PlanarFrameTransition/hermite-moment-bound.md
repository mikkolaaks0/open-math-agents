# Finite interpolation for general planar frame exponents

The energy estimate used for seven vectors extends to every fixed number of even moments and every real exponent $0<q<1$. Hermite interpolation gives a finite proof. This also keeps the degrees independent of the denominator when $q$ is rational.

Put $z=2^{1-q}$ and $g(d)=z(1+d)^q-1-d$ for $-1\le d\le1$. For a nonnegative integer $H$, let $P$ be the polynomial of degree at most $2H+3$ that agrees with $g$ at $-1$ and $1$ and agrees with $g$ and its first $2H+1$ derivatives at zero. Then

$$
                               P(d)\le g(d)\qquad(-1\le d\le1).
$$

At the interpolation nodes this follows from equality. For any other $d$, put $w(x)=(x+1)(x-1)x^{2H+2}$ and $\lambda=(g(d)-P(d))/w(d)$. The function $g-P-\lambda w$ has distinct endpoint roots, a root of multiplicity $2H+2$ at zero, and a root at $d$. Repeated Rolle's theorem gives $\xi\in(-1,1)$ at which its derivative of order $2H+4$ vanishes. The function is continuous at the endpoints and the differentiations only take place in the interior. Thus

$$
   (2H+4)!\lambda
     =zq(q-1)\cdots(q-2H-3)(1+\xi)^{q-2H-4}<0 .
$$

As $w(d)<0$, this proves the inequality.

The coefficients can be calculated directly. Write

$$
\alpha_h=z-1+z\sum_{j=1}^h{q\choose 2j},\quad
c_1=zq-1,\quad c_{2j+1}=z{q\choose 2j+1}\quad(1\le j\le H).
$$

Since $g(-1)=g(1)=0$, its interpolant is

$$
P(d)=\sum_{h=0}^H\alpha_h d^{2h}(1-d^2)+
     \sum_{j=0}^H c_{2j+1}d^{2j+1}-
        \left(\sum_{j=0}^H c_{2j+1}\right)d^{2H+3}.
$$

The final odd coefficient is strictly positive. The difference $g-P$ vanishes at both endpoints and has a root of multiplicity $2H+2$ at zero. Repeated Rolle's theorem gives an interior point $t$ at which its derivative of order $2H+3$ vanishes. The derivative of $P$ of that order is $(2H+3)!$ times its highest coefficient. It equals
$$zq(q-1)\cdots(q-2H-2)(1+t)^{q-2H-3}>0.$$
There are $2H+2$ negative factors. This sign argument also works for $H=0$.

For unit vectors $u_i$ in the plane and $d_{ij}=u_i\cdot u_j$, the sums of all positive integer powers $\sum_{i,j}d_{ij}^m$ are nonnegative by the binomial theorem in two coordinates. The cubic sum is at least $3|\sum u_i|^2/4$ by the triple-angle identity. For $H\ge1$ this gives

$$
\sum_{i,j}g(d_{ij})\ \ge\
\sum_{h=0}^H \alpha_h \sum_{i,j}d_{ij}^{2h}(1-d_{ij}^2)
-\left[1-z\left(q+\tfrac34{q\choose3}\right)\right]\Big\|\sum_i u_i\Big\|^2 .
$$

This recovers the finite moment inequality used in the seven-, nine- and eleven-vector comparisons. The separate seven-vector Lean proof uses a low-degree integer certificate for its fixed exponent. [Seven-vector certificate](seven-moment-certificate.md)
