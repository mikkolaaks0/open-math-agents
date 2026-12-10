# Strict increase from 4,001 planar vectors

The [averaged-deletion proof](effective-10001.md) gives, with a larger set of candidate rows and a one-sided chord estimate,
$$
p(N)-p(N-2)>0.011/N^3\qquad (N\ge4001,\ N\text{ odd}).
$$
Keep the notation and initial entropy estimates of that proof. All terminating decimals below are exact rationals, and $0.693<L=\log 2<0.694$.

## Entropy and selection of the row

Use the same comparison configuration but take $c=(1-0.00453)/L$. For $N\ge4001$, its parameter $y$ satisfies $y<0.003007$ by $c<1.45$ and the decrease of $\log t/t$ for $t\ge4000$. The error $3/N+(e^y-1)/2$ is less than $0.002258<0.00453/2$, using $e^y-1\le y/(1-y)$. The competitor therefore has lower energy at $2-c/N$.

Set $p=p(N)+N^{-4}$ and let $X$ violate the optimality of the axes at $p$. With $\epsilon=2-p$ this gives
$$
H<\delta/\epsilon<1.00456\,LN\delta,\qquad
0<\delta\le1,\quad \mu<2.8,\quad \mu<\delta+0.007.
$$
The last two bounds follow as before from $H\ge N\mu/4$ and the even- and odd-moment expansion, which also gives
$$
\frac{E}{N}\le12\left(2L(0.00456)\delta+
   \frac{2L\mu^2+(1-L)|s|^2}{N}\right)<0.1096.
\tag{1}
$$
At least $39N/40$ rows have defect sum at most $40B/N<224$. Choose a row with minimal quartic sum among those rows. This makes its quartic sum less than $(40/39)(0.1096)$. In the row coordinates $v,v^\perp$, its regular and exceptional parts satisfy
$$
\sum_{\mathrm{reg}}(1-c_i^2)<0.225,\qquad
\sum_{\mathrm{exc}}c_i^2<0.225,\qquad J\le448,
$$
where $c_i=u_i\cdot v$, regular means $c_i^2\ge1/2$, and $J$ is the exceptional count. The first two inequalities follow by charging each regular defect or exceptional square to twice its quartic contribution. Each exceptional index has defect greater than $1/2$, giving the count bound.

Write $\nu=\sum_i(1-c_i^2)$ and let $b'$ be the mixed entry of the second-moment matrix in these coordinates. As before,
$$
|\nu-J|<0.225,\quad
|b'|\le\sqrt{0.225N}+\sqrt{448\cdot0.225},\quad
0\le \nu-\mu=\frac{(b')^2}{N-\nu-\mu}<0.426 .
$$
The numerical comparison uses $\nu<224$, $\mu<2.8$ and $N\ge4001$. The upper bound after division by $N$ decreases with $N$. The lower bound $\mu>J-0.225-0.426$ rules out $J\ge2$ by $\mu<1.007$.

If $J=0$, then $\delta\le\mu\le\nu<0.225$. After aligning the vectors with the row axis, their total deviation $\sum_i(1-|c_i|)$ is less than $0.225/(1+\sqrt{0.775})<0.120$. Squared pair distances of aligned vectors are at most four times this deviation. Every squared inner product in every row then exceeds $0.76^2>1/2$. In particular a row of minimal quartic sum has defect at most $2E/N$, and $\mu$ is bounded above by that defect. Substitute $\delta\le\mu<0.225$ into (1) to obtain $E/N<0.0183$ and hence $\mu<0.037$. Substitute this again to get $E/N<0.00374$ and $\mu<0.0075$. The [small-eigenvalue entropy bound](sharp-asymptotic.md) now gives $H/(N\delta)\ge(1-1/N)\log(1/(2\mu))/4>1$, a contradiction.

Thus $J=1$, and the exceptional point is $u_*$. Now $\delta>0.342$, $|s|<0.813$, and $D=\sum_{\mathrm{reg}}(1-|c_i|)<0.120$. The absolute difference of regular sign-group sizes is at most $|s|+|c_*|+D<2$, and is even. Each group therefore has size $k=(N-1)/2$.

## A one-sided bound on the average gain

Put $f(t)=-t\log t$, with $f(0)=f(1)=0$. For any $0<t_0<1$, concavity bounds $f$ below by the two chords from $(t_0,f(t_0))$ to the endpoints. Hence
$$
f(t)\ge f(t_0)-\max\{-\log t_0,\,f(t_0)/(1-t_0)\}|t-t_0|.
$$
The second ratio is at most one by $\log x\le x-1$ with $x=1/t_0$. For regular $i$ use $t_i=(1+u_i\cdot u_*)/2$ and $t_i^0=(1+\operatorname{sign}(c_i)c_*)/2$. Since $c_*^2<0.225$, we have $t_i^0>0.26$ and the maximum chord slope is less than $1.35$. Cauchy–Schwarz bounds the mean of $|t_i-t_i^0|$ by $\tfrac12\sqrt{2D/(N-1)}$. Equal sign-group sizes and the binary entropy lower bound give
$$
\frac{1}{N-1}\sum_{\mathrm{reg}}f(t_i)
\ge \frac{L(1-c_*^2)}2-\frac{1.35}{2}\sqrt{\frac{2D}{N-1}}>0.2633 .
$$

Delete one independent uniform point from each regular group. The expected cost removed in their four incidences with $u_*$ alone is greater than $2(0.2633)\epsilon>0.755/N$. The expected change in the quadratic discrepancy is at most
$$
\frac{|s|-|s|^2+D}{k}+\frac{|s-u_*|^2}{2k^2}<0.742/N,
$$
as in the [same two-group averaging argument](effective-10001.md), now with $D<0.120$ and $|s-u_*|<1.813$. Some deletion leaves discrepancy less than $-0.013/N$. Decreasing the exponent by $0.012/N^3$ changes that discrepancy by at most $0.012/N$, since the absolute exponent derivative is at most $N^2$ for exponent at least one. The deleted configuration still beats the axes, proving
$$
p(N-2)\le p(N)+N^{-4}-0.012/N^3 .
$$
This yields the claimed strict gap for $N\ge4001$.
