# Consecutive odd transition exponents

Let $p(N)$ be the critical exponent of the repeated coordinate axes for $N$ planar unit vectors. Use the ordered off-diagonal frame potential, as in the [main note](proof.md). The [leading-order estimate](sharp-asymptotic.md) and its entropy bound will be used below. Write $L=\log 2$.

**Theorem.** As $N$ tends to infinity through odd integers,
$$
 N^2\bigl(p(N+2)-p(N)\bigr)\longrightarrow {2\over L}.
$$
In particular $p(N+2)>p(N)$ for all sufficiently large odd $N$. The argument gives no explicit starting index. Monotonicity at every finite index in Conjecture 3.3 remains a separate question. This supplement is a mathematical proof on paper.

## Configurations just above the transition

For doubled-angle vectors $u_i$, write $s=\sum_i u_i$, $\delta=1-|s|^2$, $d_{ij}=u_i\cdot u_j$, $t_{ij}=(1+d_{ij})/2$, $B=\sum(1-d_{ij}^2)$, and $H=\sum-t_{ij}\log t_{ij}$. Take $0\log0=0$. The smaller eigenvalue of $\sum_i u_i u_i^{\mathsf T}$ is $\mu$, so $B=2\mu(N-\mu)$ and $\delta\le\mu$ by the odd-cardinality estimate in the main note. Write $\Phi_p(t)=t^{p/2}-t$. The discrepancy from the repeated axes is
$$
 D_N(X,p)=F_p(X)-F_p(A_N)=-\delta/2+\sum_{i,j}\Phi_p(t_{ij}).
$$
The diagonal terms in the correction vanish. For $0<p\le2$ all corrections are nonnegative.

For each sufficiently large odd $N$, take $p=p(N)+N^{-4}$, and put $\epsilon=2-p$. Then $1<p<2$ and $N\epsilon\to1/L$ by the leading-order estimate. At this $p$ there is a configuration $X=X_N$ with $D_N(X,p)<0$. Indeed, each configuration has nonincreasing discrepancy as a function of its positive exponent, since every absolute inner product is at most one and the axes have constant energy. Thus global optimality at any one positive exponent implies optimality at all smaller positive exponents. A strict violation at an exponent $q>0$ conversely implies $p(N)\le q$.

We have $0<\delta\le1$. The inequality $\Phi_p(t)\ge(\epsilon/2)(-t\log t)$ gives $H<\delta/\epsilon$. The entropy bound in the leading-order note supplies the reverse estimate $H\ge((N-1)L-64(1-L))\delta$. Consequently
$$
 {H\over N\delta}\to L.
\tag{1}
$$
Also $H\ge B/4\ge N\mu/4$, so $\mu=O(\delta)$. Along any subsequence with $\delta\to0$ this would give $\mu\to0$. For $0<\mu\le1/32$ the cross-group estimate in the same note gives $H/(N\delta)\ge(1-1/N)\log(1/(2\mu))/4$. This contradicts (1). Thus $\liminf\delta>0$ and $\mu=O(1)$.

## Stability and the exceptional point

Retain the fourth-power term in the entropy series from the leading-order note. Its coefficient is $1/12$. Since all the other differences $d^2-d^{2j}$ are nonnegative for $|d|\le1$, and the sums of odd tensor powers used there are nonnegative, the same expansion proves
$$
 2H\ \ge\ LB+\tfrac1{12}\sum_{i,j}d_{ij}^2(1-d_{ij}^2)-(1-L)|s|^2.
\tag{2}
$$
Now $B/(2N\delta)=(\mu/\delta)(1-\mu/N)$, where $\mu/\delta\ge1$. Dividing (2) by $2N\delta$ and using (1) gives
$$
 \mu/\delta\to1,\qquad
 E:=\sum_{i,j} d_{ij}^2(1-d_{ij}^2)=o(N).
\tag{3}
$$

There is a row $j$ for which $\sum_i(1-d_{ij}^2)=O(1)$ and $\sum_i d_{ij}^2(1-d_{ij}^2)=o(1)$. Indeed, at least $N/2$ rows obey the first bound with constant $2B/N=O(1)$. Take a row in that set with second sum at most $2E/N$. Set $v=u_j$ and $c_i=u_i\cdot v$. Call an index regular when $c_i^2\ge1/2$ and exceptional otherwise. Then
$$
 \sum_{\rm reg}(1-c_i^2)=o(1),\qquad
 \sum_{\rm exc} c_i^2=o(1),\qquad J:=\#\{\mathrm{exceptional}\}=O(1).
\tag{4}
$$
The first two bounds follow by charging each summand to at most twice its contribution to the chosen row of $E$. Each exceptional index contributes more than $1/2$ to its row of $B$.

To identify $J$, write $\nu=\sum_i(1-c_i^2)=J+o(1)$. In axes $v,v^\perp$ the matrix $\sum_i u_i u_i^{\mathsf T}$ has diagonal $N-\nu,\nu$. Its off-diagonal $b$ is $o(\sqrt N)$, because Cauchy–Schwarz bounds the regular contribution by $\sqrt{N\sum_{\rm reg}(1-c_i^2)}$ and the boundedly many exceptional terms are bounded. The eigenvalue relation
$$
 (N-\nu-\mu)(\nu-\mu)=b^2
$$
therefore gives $\mu=J+o(1)$. As $0<\liminf\delta\le\delta\le1$ and $\mu/\delta\to1$, exactly one exceptional point $u_*$ remains for all sufficiently large $N$. We have $\mu\to1$, $\delta\to1$, and $s\to0$.

Split the regular points by the sign of $c_i$. From (4),
$$
 \sum_{\rm reg}|u_i-\operatorname{sign}(c_i)v|^2
 =2\sum_{\rm reg}(1-|c_i|)=o(1).
\tag{5}
$$
The exceptional projection $c_*$ tends to zero. The difference of the two regular group sizes equals $v\cdot(s-u_*)+o(1)=o(1)$ by (5), and is an integer. Both groups thus have size $k=(N-1)/2$. All $t_{i*}$ for regular $i$ approach $1/2$ uniformly, because each such point is uniformly close to an end of the axis and $c_*\to0$.

## Adding or deleting a pair

Take independent uniform regular indices $i,j$, one from each group. Write $W=u_i+u_j$. Then
$$
 \mathbb EW=(s-u_*)/k=O(N^{-1}),\qquad
 \mathbb E|W|^2\le(2/k)\sum_{\rm reg}|u_\ell-\operatorname{sign}(c_\ell)v|^2=o(N^{-1}).
$$
Deleting this pair, or adding copies of both points, changes the term $-\delta/2=(|s|^2-1)/2$ by $\mp s\cdot W+|W|^2/2$, respectively. Its expectation is $o(N^{-1})$ in both cases since $s\to0$.

Put $C=\sum_{i,j}\Phi_p(t_{ij})$. The strict violation gives $C<\delta/2\le1/2$. Uniformly for regular $i$,
$$
 \Phi_p(t_{i*})=(\epsilon/2)(-t_{i*}\log t_{i*})(1+o(1))
               =(\epsilon L/4)(1+o(1)).
$$
All ordered incidences with the exceptional point thus contribute $2(N-1)(\epsilon L/4)(1+o(1))=1/2+o(1)$. The regular-to-regular part of $C$ is $o(1)$ by nonnegativity. In particular
$$
 \sum_{\ell\ {\rm reg},h}\Phi_p(t_{\ell h})=1/4+o(1).
\tag{6}
$$
The expected sum of the two selected row sums, counting both directions, is $2/k$ times (6). Upon deletion this double-counts the two ordered incidences between the selected points. Upon copying one must add two incidences between the two new points. In either operation the correction has expected size
$$
 2\mathbb E\Phi_p(t_{ij}) \le {2\over k^2}
       \sum_{\ell,h\ {\rm reg}}\Phi_p(t_{\ell h})=o(N^{-2}).
$$
There are no additional contributions from an original point and its copy since $\Phi_p(1)=0$. It follows that some pair can be deleted to produce a configuration $Z_-$, and some pair can be copied to produce $Z_+$, with
$$
 D_{N-2}(Z_-,p)\le-(1+o(1))/N,\qquad
 D_{N+2}(Z_+,p)\le (1+o(1))/N.
\tag{7}
$$
Here we used $D_N(X,p)<0$ and in each case selected a pair with discrepancy at most its expectation.

## Changing the exponent

For the configuration $X$ above the magnitude of the exponent derivative is
$$
 G_X(q)=-\partial_q D_N(X,q)=\tfrac12\sum_{i,j}t_{ij}^{q/2}(-\log t_{ij}).
$$
Set a term with $t_{ij}=0$ to zero. Uniformly for $q=p+O(N^{-2})$,
$$
 G_X(q)=(L/2+o(1))N.
\tag{8}
$$
In fact, for $t\ge N^{-4}$, $t^{q/2-1}=1+O((\log N)/N)$. For $0<t<N^{-4}$, the function $t^{q/2}(-\log t)$ is increasing on this interval when $N$ is large. The contributions from all such terms total at most $4N^{2-2q}\log N=o(1)$. The same estimate applies with exponent $q=2$. Now use $H/N\to L$, which follows from (1) and $\delta\to1$.

Removing points decreases $G$ term by term, while copying points increases it. Fix $0<\eta<2/L$. On decreasing the exponent from $p$ by $(2/L-\eta)/N^2$, (7) and the upper derivative bound (8) show that $Z_-$ still has strictly negative discrepancy, at most $(-\eta L/2+o(1))/N$. Hence
$$
 p(N-2)\le p(N)+N^{-4}-(2/L-\eta)/N^2.
\tag{9}
$$
On increasing the exponent from $p$ by $(2/L+\eta)/N^2$, (7) and the lower derivative bound (8) show that $Z_+$ has strictly negative discrepancy, again at most $(-\eta L/2+o(1))/N$. Hence
$$
 p(N+2)\le p(N)+N^{-4}+(2/L+\eta)/N^2.
\tag{10}
$$
Replace $N$ by $N+2$ in (9), combine with (10), and let $\eta\downarrow0$. This proves the asserted limit and eventual strict monotonicity.
