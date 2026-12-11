# A certificate for 1,509 prime intervals

The intervals start at 3,275 and reach 1,050,253. For each successive pair of endpoints $(a,b)$ the Lean kernel checked $a<b$, $1025<b<1026^2$, and $\gcd(b,K)=1$, where $K$ is divisible by every integer from 1 through 1,025. Thus $b$ is prime. For the positive integer $k$ stored in that row, the kernel also checked

$$b^{16}500^k\le1359^k,\qquad 2k^2(b-a)\le256a.$$

Since $1359/500<e$, these inequalities give $2(\log n)^2(b-n)\le n$ throughout $a\le n<b$. In particular, if $n$ is prime, the next prime is at most $b$ and its gap from $n$ satisfies the same bound. The intervals cover every integer from 3,275 through $2^{20}$.

The [Lean arithmetic module](GapRows.lean) imports only Lean's `Init` and uses `decide +kernel`. The 63 block theorems check all 1,509 rows, and `smallFactors_ok` checks the 1,025 divisors. The [Lean audit](GapRowsAudit.log) records the check. The [elementary record-predecessor argument](record-crossing-unconditional.md) uses these intervals for its middle range.
