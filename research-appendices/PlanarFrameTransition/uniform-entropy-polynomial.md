# A finite logarithm bound for the uniform frame calculation

Let \(L=\log 2\), \(v=319/420-L\), and
\[
T(x)=x-\frac{x^2}{2}+\frac{x^3}{3}-\frac{x^4}{4}+
         \frac{x^5}{5}-\frac{x^6}{6}+\frac{x^7}{7}.
\]
Then \(\log(1+x)\le T(x)-vx^8\) for \(-1<x\le1\). To see this, subtract the logarithm from the right side. The difference vanishes at 0 and 1 and has derivative
\[
 \frac{x^7}{1+x}\{1-8v(1+x)\}.
\]
The estimates \(0<v<1/8\) imply that the derivative is nonpositive on \((-1,0)\). On \((0,1)\) its sign can change at most once, from positive to negative. The difference therefore stays nonnegative on both intervals.

Write \(d_{ij}=u_i\cdot u_j\) for planar unit vectors, \(s^2=\|\sum_i u_i\|^2\), \(G(d)=-(1+d)\log((1+d)/2)\), and \(B_m=\sum_{i,j}d_{ij}^{2m}(1-d_{ij}^2)\). Multiplying the polynomial inequality by \(1+d\) gives
\[
\begin{aligned}
G(d)\ \ge{}&L(1-d^2)+(L-\tfrac12)d^2(1-d^2)
 +(L-\tfrac7{12})d^4(1-d^2)+(L-\tfrac{37}{60})d^6(1-d^2)\\
 &+(L-1)d+\tfrac16d^3+\tfrac1{20}d^5+\tfrac1{42}d^7+v d^9 .
\end{aligned}
\]
At \(d=-1\) both sides vanish. Every odd Gram power has nonnegative double sum; the binomial theorem in two coordinates expresses it as a sum of squares. Also \(\sum d_{ij}^3\ge 3s^2/4\) by the triple-angle identity. Consequently,
\[
\sum_{ij}G(d_{ij})\ \ge\
 \frac{693B_0+193B_1+109B_2+76B_3-182s^2}{1000}.
\]
The coefficients follow from \(0.6931471803<\log 2<0.6931471808\). The argument is finite and holds for every number of vectors.
