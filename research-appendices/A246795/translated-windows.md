# Counting Firoozbakht witnesses in a translated integer interval

Let $p_j$ be the $j$-th prime, $x_j=p_j^{1+1/j}$ and $W(p_j)=x_j-p_j$. Write $R=p_N$, $R'=p_{N+1}$ and $F=\lfloor W(R)\rfloor$. For any prime $R$, let $C(R)$ count the indices $1\le j<N$ with $R<x_j\le R'$. At a record prime $C(R)$ is A246796 by the exact counting criterion in the companion paper. [OEIS A246796](https://oeis.org/A246796)

**Theorem.** For every prime $R\ge10^9$, let

$$I_R=[R-F,\ \min(R'-F,R)).$$

The counts $C(R)$ and $\#(I_R\cap\mathbb P)$ differ by at most one. More precisely, the two sets of primes (the actual starting primes $p_j$ and those in $I_R$) can differ only at one integer at each boundary of $[R-F,R'-F)$. If one change occurs at each boundary, one adds a prime and the other removes a prime. Whenever

$$\operatorname{dist}(W(R),\mathbb Z)>32(\log R)^5/R,$$

the two sets agree exactly. For each fixed $A>0$, the number of primes $R\le X$ where the two sets differ is $O_A(X/(\log X)^A)$. This count ranges over all primes. The relative density within the sparse sequence of record starts remains undetermined.

**Local variation.** Put $L=\log R$. For every prime $r\ge3275$ we have $\pi(r)\ge r/\log r$ and $(\log r)^2/r\le1/2$. The latter follows since $t^2e^{-t}$ decreases for $t\ge2$ and $\log3275<9$. The inequalities $0\le e^v-1\le2v$ for $0\le v\le1/2$, applied with $v=\log r/\pi(r)$, yield $0<W(r)\le2(\log r)^2$. [Rosser and Schoenfeld (1962), Corollary 1](https://doi.org/10.1215/ijm/1255631807)

A prime $q=p_j$ in either set has $0<R-q\le2L^2$. For the translated set this follows from its left endpoint. For an actual witness with $q\ge3275$ it follows from $R<q+W(q)$. Smaller $q$ have $x_j\le q^2<10^9$. Include $q=R$ temporarily when discussing the width values. Throughout $R-2L^2\le q\le R$ we have $q\ge R/2\ge3275$ and $j=\pi(q)\ge R/(2L)$, since $4L^2/R<1$. These inequalities hold at $10^9$ by $\log(10^9)<21$ and improve thereafter by monotonicity.

For $\Phi(t,s)=t(e^{(\log t)/s}-1)$ on $q\le t\le R$, $j\le s\le N$, we have $0\le(\log t)/s\le2L^2/R<1/2$. Thus

$$0\le\partial_t\Phi=e^{(\log t)/s}(1+1/s)-1\le2(L+1)/s\le8L^2/R,\qquad
|\partial_s\Phi|\le2RL/s^2\le8L^3/R.$$

Because $N-j\le R-q\le2L^2$, integration along two coordinate segments gives

$$|W(q)-W(R)|\le 32L^5/R=:\delta_R<1/4.$$

Indeed $L^5e^{-L}$ decreases for $L>5$, and $128\cdot21^5<10^9$. The largest and smallest widths on this window differ by less than $1/2$. Their floors therefore form a subset either of $\{F,F+1\}$ or of $\{F-1,F\}$. If $W(R)$ is farther than $\delta_R$ from every integer, all these floors equal $F$.

**The two endpoints.** For every relevant $q=p_j$ we have $j\ge2$. Since $q$ is prime, $q^{1/j}$ is irrational by unique factorization. Hence $x_j$ is not an integer and the exact witness condition becomes

$$R\le q+\lfloor W(q)\rfloor<R',\qquad q<R.$$

Write $a=R-F$, $b=R'-F$. If the two possible floors are $F,F+1$, a new prime can appear only at $a-1$, and a prime can disappear only at $b-1$. If they are $F-1,F$, a new prime can appear only at $b$, and a prime can disappear only at $a$. Intersecting both sets with $(-\infty,R)$ preserves these bounds. This proves the claimed error and the exact equality criterion. In particular two or more primes in $I_R$ guarantee a witness.

**Parity refinement.** The count error is at most one already for $R\ge10^8$. On this range the full sets agree whenever $\operatorname{dist}(W(R),2\mathbb Z)>\delta_R$. Indeed all relevant $q$, $R$ and $R'$ are odd. Write $E(q)=2\lfloor W(q)/2\rfloor$. The differences $R-q$ and $R'-q$ are even, so the exact test is $R\le q+E(q)<R'$. Likewise the odd primes in $I_R$ are exactly those with $R\le q+E(R)<R'$ and $q<R$, even when $F$ is odd. The local variation argument still applies from $10^8$ onwards. The smaller primes have $q^2<3275^2<10^8$, and now $\delta_R<1$ since $\log(10^8)<19$ and $32\cdot19^5=79{,}235{,}168<10^8$. The widths have range strictly less than two. The possible $E(q)$ therefore lie in either $\{E(R),E(R)+2\}$ or $\{E(R)-2,E(R)\}$. Extending or shortening either boundary by two crosses exactly one odd integer, retaining the same add/remove argument. If every width remains on the same side of each even integer, all the $E(q)$ agree.

**Counting the possible exceptions.** To arbitrary fixed order, the prime number theorem with its classical remainder gives $W(r)=Q_K(\log r)+O_K((\log r)^{-K})$ at primes, where $Q_K$ is a finite Laurent polynomial with leading terms $t^2-t-1$. This follows by inverting the prime-counting expansion and using $r(e^{(\log r)/\pi(r)}-1)=r\log r/\pi(r)+O((\log r)^4/r)$. In particular $Q'_K(t)=2t+O_K(1)$. [Axler (2018), equation (3.8)](https://math.colgate.edu/~integers/s52/s52.pdf#page=10)

For large $Y$ and $r\in[Y,2Y]$, put $T=\log Y$. Any prime failing the distance test must satisfy $|Q_K(\log r)-m|\ll_K T^{-K}$ for an integer $m$, since $(\log r)^5/r=o_K(T^{-K})$. Only $O_K(T)$ integers $m$ occur because the image of $[T,T+\log 2]$ under $Q_K$ has length $O_K(T)$. For each $m$, the derivative lower bound makes the eligible logarithms an interval of length $O_K(T^{-K-1})$, hence the eligible integers $r$ lie in an interval of length $O_K(YT^{-K-1})$. Counting all integers gives $O_K(YT^{-K}+T)$ exceptions in the dyadic range. Sum these bounds over the dyadic intervals above $\sqrt X$ and absorb the at most $\sqrt X$ smaller primes. Choosing any integer $K\ge A$ proves the stated estimate.

**The 85 published records.** For every listed rank from 6 through 85, the translated interval gives the entire exact witness set. At ranks 2 and 4 it also agrees. The two discrepancies concern the indices $m=N-j$. At rank 3 the actual set is $\{1\}$ and the translated interval gives $\{1,2\}$. At rank 5 the sets are $\{2,3\}$ and $\{3,4\}$ respectively. Rank 1 precedes the sequence's scope.

Running the accompanying translated-windows.py certifies the distance test for rank 32 and ranks 34 through 85 using rational bounds and the published indices. It compares all relevant prime starts directly for the 31 remaining ranks, with trial division, rational power enclosures and strict endpoint tests. The elementary monotonicity of $x_j$ validates stopping the backward search once both windows have ended. The record status and indices are inputs from the published tables, as detailed in record-widths.md. For the final eleven ranks, the script also uses Axler's analytic bounds for $F$, Dusart's bounds for the individual witness comparisons, and the certified prime ladders from verify_record_values.py. This second route requires no prime indices. [OEIS A002386 record starts](https://oeis.org/A002386/b002386.txt) · [OEIS A005669 indices](https://oeis.org/A005669/b005669.txt) · [Rising Gap indices for ranks 83–85](https://www.pzktupel.de/RecordGaps/Risinggap.php)
