# Growth of the A093503 prime recurrence

The named step `oeis-a093504.R1.H2.R1.H2` asks whether $(\log b(k))^2\leq k$ for every integer $k>500$. Here $b(0)=2$ and $b(k+1)$ is the least prime at least $b(k)+k+1$.

Write $\pi(x)$ for the number of primes at most $x$. For each $k\geq0$, every prime in $(b(k),b(k+1))$ lies in the list $b(k)+1,\ldots,b(k)+k$. Including the final prime gives $\pi(b(k+1))\leq\pi(b(k))+k+1$. Hence $\pi(b(k))\leq1+k(k+1)/2\leq(k+1)^2$.

For integer $k>500$, put $u=\sqrt{k}>22$. The tangent-line bound $\log(u/16)\leq u/16-1$ and $\log 2<0.7$ give

\[
3\log k=6\log u\leq24\log2+3u/8-6<10.8+3u/8\leq u .
\]

Put $x=k^3$. The explicit Chebyshev bound $x\leq3\pi(x)\log x$ is available for integers $x\geq16384$ as `PrimeRecordDensity.count_density` in the merged registry. If $x\leq b(k)$, then the bound and monotonicity of $\pi$ give the following chain. [Chebyshev bound in Lean](https://github.com/lefttosolve2/open-math-agents/blob/ce9248f87589fc3c6526d77dff23ad9a7d4f85e5/reductions/oeis-a246780.R3.lean)

\[
k^3\leq3(k+1)^2(3\log k)\leq3(k+1)^2\sqrt{k}<12k^2\sqrt{k}<k^3,
\]

because $k+1<2k$ and $\sqrt{k}>22>12$. Thus $2\leq b(k)<k^3$, which implies $0\leq\log b(k)<3\log k\leq\sqrt{k}$.

This is a mathematical proof outline. No Lean compilation or submission was performed for this step.
