# A polynomial bound for the planar frame potential at exponent 16/9

Let $u_1,\ldots,u_n$ be planar unit vectors, write $d_{ij}=u_i\cdot u_j$ and set $t_{ij}=(1+d_{ij})/2$. For doubled-angle vectors, $t_{ij}$ is the square of the original inner product. Define

$$
C=\sum_{i,j}(t_{ij}^{8/9}-t_{ij}),\quad
B=\sum_{i,j}(1-d_{ij}^2),\quad
D=\sum_{i,j}d_{ij}^2(1-d_{ij}^2),\quad
S=\Big\|\sum_i u_i\Big\|^2.
$$

Then for every $n$,

$$
                  200000C\ \ge\ 8005B+2670D-2513S .
$$

The seven-vector comparison uses the slightly weaker coefficient $2515$.

## Scalar inequality

For $0\le t\le1$ and $d=2t-1$, the following polynomial minorizes the energy correction.

$$
200000(t^{8/9}-t)\ \ge\
8005(1-d^2)+2670d^2(1-d^2)+1976(d^3-d)+2019(d^5-d).
$$

Set $u=t^{1/9}$. The left side minus the right side is $u^8(1-u)P(u)$. In ascending order, the 37 integer coefficients of $P$ consist of the constant $200000$, followed by nine copies each of $-66756,123136,-139632,64608$ in that order.

On each interval $[i/D,(i+1)/D]$ below, substitute $u=(i+x)/D$. After multiplying by $D^{37}$, the transformed polynomial has integer coefficients. Bound a Horner expression $c+xR(x)$ below on $[0,1]$ by $c+\min(0,L)$, where $L$ bounds $R$ below. All fourteen final lower bounds are nonnegative. The pairs $(i,D)$ are

$$
 (0,2),(2,4),(12,16),(26,32),(54,64),(55,64),
 (112,128),(113,128),(114,128),(115,128),(116,128),(117,128),(59,64),(15,16).
$$

The intervals cover $[0,1]$. The generator computes the integer polynomials and their lower bounds with exact arithmetic. The Lean source also checks each lower bound from its defining recursion. [Certificate generator](moment_certificate.py) and [Lean source](SevenComparison.lean)

## Summing the odd terms

Write $u_i=(a_i,b_i)$ and $v_i=(a_i^3-3a_i b_i^2,3a_i^2 b_i-b_i^3)$. The unit-vector identity $v_i\cdot v_j=4d_{ij}^3-3d_{ij}$ gives $4\sum d_{ij}^3-3S=\|\sum v_i\|^2\ge0$. The binomial expansion gives

$$
\sum_{i,j}d_{ij}^5
=\sum_{k=0}^5{5\choose k}\left(\sum_i a_i^{5-k}b_i^k\right)^2\ge0.
$$

Since $\sum d_{ij}=S$, the two odd terms in the scalar bound contribute at least $-1976S/4-2019S=-2513S$. Summing the remaining terms proves the stated inequality.
