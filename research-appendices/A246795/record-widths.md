# Real widths at record primes in A246789

For the $k$th maximal gap let $r_k=p_{N_k}$ be its start. Firoozbakht asks whether $W(r_k)=r_k^{1+1/N_k}-r_k$ increases strictly with $k$. A246789 consists of the integer parts of these widths. The entry records terms and observations through the 75th gap. [Original OEIS source](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A246/A246789.seq) · [Left to Solve formal statement](https://lefttosolve.com/p/oeis-a246789)

**Finite result.** All 84 consecutive real comparisons through the 85th published record are strict. The consecutive integer parts are equal exactly at starting ranks $1,19,27,45,63,80$. The terms at ranks 76 through 85 are

$$1821,\ 1835,\ 1907,\ 1918,\ 1922,\ 1922,\ 1923,\ 1932,\ 2038,\ 2074.$$

They also equal the corresponding A246777 terms plus the respective forward gap sizes. The term at rank 75 is 1704 as in the original sequence.

The inputs are the A002386 table of 85 record starts, the A005669 list of their prime indices up to record 82, and the Rising Gap index table at ranks 83 through 85. Thus these checks rely on the published status and indices of the records. The independent computation in the companion record-margins.md verifies the last eleven integer parts via Axler's bounds for $\pi(p)$, without using the prime indices. [Record starts](https://oeis.org/A002386/b002386.txt) · [Prime indices through rank 82](https://oeis.org/A005669/b005669.txt) · [Rising Gap table](https://www.pzktupel.de/RecordGaps/Risinggap.php)

Run record-widths.py with assertions enabled. For $r=p_j$ write $u=\log r/j$ and use the exact rational bounds for $\log r$ described in record-predecessor.md. For the rows used here $0<u<1$. Summing the exponential through degree 16 gives a lower bound for $e^u-1$. The sum of the remaining terms is at most $(u^{17}/17!)/(1-u/18)$. Multiplying both bounds by $r$ gives disjoint rational intervals for every adjacent pair of widths, with the first width exactly 2. Every interval lies inside a single unit floor interval.

**Unconditional restriction on a future counterexample.** Fix any positive integer $K$. For every sufficiently large prime $p$ and every prime $q\ge p(1+1/(\log p)^K)$ we have $W(q)>W(p)$, where $W(r)=r^{1+1/\pi(r)}-r$. In particular two sufficiently late record starts violating the conjecture must be closer than this bound, for each fixed $K$.

To see this, put $L=\log p$ and expand the prime-counting function in inverse powers of $L$, as in width-plateaus.md, to any fixed order. Reciprocal series expansion and $p(e^{L/\pi(p)}-1)=pL/\pi(p)+O(L^4/p)$ give

$$W(p)=Q_K(L)+O_K(L^{-K}),$$

where $Q_K$ is a finite Laurent polynomial starting with $L^2-L-1$. Thus $Q_K'(v)\ge v$ for sufficiently large $v$. If $u=\log q$ and $q\ge p(1+L^{-K})$, then $u-L\ge\log(1+L^{-K})\ge(2L^K)^{-1}$. Hence $Q_K(u)-Q_K(L)\ge L^{1-K}/2$, while the two approximation errors have total size $O_K(L^{-K})$. This proves the claimed strict increase. The comparison for arbitrarily close future record starts is still open. [Prime-counting expansion, Axler (2018), equation (3.8)](https://math.colgate.edu/~integers/s52/s52.pdf#page=10)

**Separation in prime indices.** For two primes $p=p_N<q=p_M$ write $g=p_{N+1}-p_N$. If $W(q)\le W(p)$, then

$$M-N\ \ge\ \frac{N(\log p+1)(q-p)}{q\,e^{(\log q)/N}\log q}.$$

Indeed, for $\Phi(t,s)=t(e^{(\log t)/s}-1)$ the derivative in $t$, at $s=N$ and $p\le t\le q$, is at least $(\log p+1)/N$ by $e^u\ge1+u$. The magnitude of the derivative in $s$, at $t=q$ and $N\le s\le M$, is at most $q e^{(\log q)/N}\log q/N^2$. If the net change $\Phi(q,M)-\Phi(p,N)$ is nonpositive, the increase along the first segment is no larger than the loss along the second. This proves the inequality.

Along any hypothetical sequence of violations with $p\to\infty$ the preceding restriction gives $q/p\to1$. Since $N\sim p/\log p$ and $q-p\ge g$,

$$M-N\ \ge\ (1-o(1))\,\frac{g}{\log p}.$$

When $p$ starts a strict maximal gap, $g$ exceeds every earlier completed gap. The large-gap theorem of Ford, Green, Konyagin, Maynard and Tao consequently gives

$$M-N\gg \frac{\log_2 p\,\log_4 p}{\log_3 p},$$

where $\log_k$ denotes the $k$-fold iterated natural logarithm. In particular late counterexamples must contain increasingly many prime steps inside the relatively short interval identified above. [Ford, Green, Konyagin, Maynard and Tao, *Long gaps between primes*, Theorem 1](https://arxiv.org/abs/1412.5029)
