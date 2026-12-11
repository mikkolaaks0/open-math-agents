# A predecessor test for Firoozbakht’s record-gap sequence

Let $p_j$ be the $j$th prime, starting at $p_1=2$. Write $g_j=p_{j+1}-p_j$, $x_j=p_j^{1+1/j}$ and $w_j=x_j-p_j$. Let $B(j)$ count the primes strictly between $p_j$ and $x_j$. A record index $N$ satisfies $g_j<g_N$ for every $1\le j<N$. These are the definitions of A182134 and A005669 used by Farideh Firoozbakht in A246794 and A246795. The source asks whether for each record index $N\ge2$ there is an $m$ with $1\le m<N$ and $B(N-m)=m$. [OEIS A246795](https://oeis.org/A246795) · [OEIS A246794](https://oeis.org/A246794) · [OEIS A182134](https://oeis.org/A182134)

**Theorem.** For every record index $N\ge2$, such an $m$ exists if and only if

$$p_N < p_{N-1}^{\,1+1/(N-1)}.$$

This is the classical Firoozbakht inequality at the index immediately preceding the record. The original universal conjecture remains open. Its conclusion follows throughout the published verification range of Firoozbakht’s inequality, in particular whenever $p_{N-1}<2^{64}$. The finite check below also covers all 85 record starts in the cited table, up to $101412319996363309069$. [Visser, Mathematics 7 (2019), 691](https://doi.org/10.3390/math7080691) · [OEIS A002386, table](https://oeis.org/A002386/b002386.txt)

## Counting and crossing

For $1\le j\le N$ the exact counting relation is

$$ B(j)=N-j \quad\Longleftrightarrow\quad p_N<x_j\le p_{N+1}.\tag{1}$$

Indeed, $x_j>p_j$. There are exactly $N-j$ primes among $p_{j+1},\ldots,p_N$. The strict lower and weak upper bounds in (1) account for an endpoint equal to a prime.

The sequence $x_j$ is strictly increasing. Moreover, once $j\ge31$,

$$x_{j+1}-x_j<g_j+2.\tag{2}$$

We prove both assertions below. Thus every set of indices $j$ satisfying (1) is an interval of integers. In particular the existence of a suitable $j<N$ implies $p_N<x_{N-1}$.

Conversely suppose $p_N>200$ and $p_N<x_{N-1}$. Choose the least $i\ge1$ with $p_N<x_i$, so $i<N$. The initial computation below gives $x_{31}<200$, hence $j=i-1\ge31$ and $x_j\le p_N$. Both $g_j$ and $g_N$ are even and $g_j<g_N$, giving $g_j+2\le g_N$. Now (2) yields $x_i<x_j+g_N\le p_{N+1}$. By (1), $m=N-i$ works. The five record primes in $2<p_N\le200$ and their certified witnesses appear below.

## Uniform control of one step

Put $W(t,s)=t(e^{(\log t)/s}-1)$, so $w_j=W(p_j,j)$. Denote $p=p_j$, $q=p_{j+1}$ and $L=\log p$. For $p\ge3275$, Dusart’s prime-in-interval estimate gives $q-p\le p/(2L^2)$, hence $q<2p$. Rosser and Schoenfeld’s Corollary 1 gives $j=\pi(p)>p/L$ for $p\ge17$. [Dusart (1998), Theorem 9, p. 14](https://citeseerx.ist.psu.edu/document?doi=35d6df8f67afd4508d42a41988ae8c21677f167c&repid=rep1&type=pdf#page=15) · [Rosser and Schoenfeld (1962), Corollary 1](https://doi.org/10.1215/ijm/1255631807)

For $p\le t\le q$ and $s\ge j$, let $u=(\log t)/s$. Then $0<u\le(L+\log2)L/p$. Here $L>8$, $\log2<1$, and $(L+1)L/e^L$ is decreasing for $L\ge8$. Since $e^8>2500$, these inequalities give $u<72/2500<1/30$ and $e^u\le(1-u)^{-1}<30/29$. The derivative

$$ 0<\partial_t W=e^u(1+1/s)-1\le e^u(\log t+1)/s $$

shows that $W(q,j)-W(p,j)<\tfrac{30}{29}(L+2)/(2L)<1$. Increasing the index from $j$ to $j+1$ can only decrease $W$. Therefore $w_{j+1}-w_j<1$.

For the lower bound first decrease $W(p,j)$ to $W(p,j+1)$, then increase $t$ from $p$ to $q$. Since $|\partial_s W(p,s)|=p e^{L/s}L/s^2$, the loss is at most $(30/29)L^3/p$. The function $L^3e^{-L}$ decreases for $L\ge8$ and $e^8>2500$, so this is at most $(30/29)512/2500<1$. Consequently $-1<w_{j+1}-w_j<1$ for every $p_j\ge3275$. In particular $x_{j+1}>x_j$ and (2) hold.

The same calculation gives $w_{j+1}-w_j\to0$. For instance, Dusart’s stronger theorem supplies $g_j\ll p_j/(\log p_j)^3$ for all sufficiently large $j$. Together with $j\asymp p_j/\log p_j$, the positive change is $O(1/\log p_j)$ and the negative change is $O((\log p_j)^3/p_j)$. [Dusart, Proposition 5.4, Ramanujan Journal 45 (2018)](https://doi.org/10.1007/s11139-016-9839-4)

## Exact initial computation

The verifier sieves the primes up through $3299$, the first prime above $3275$. For every $j$ in this list it finds the largest integer $a_j$ such that

$$ (100p_j+a_j)^j\le 100^j p_j^{j+1}. $$

Hence $a_j/100\le w_j<(a_j+1)/100$. Comparing adjacent rational intervals proves $x_{j+1}>x_j$ for all 462 initial steps. Only $j=4,9,30$ fail the test for (2), and for all $j\ge31$ the test succeeds. The same calculation gives $x_{31}<200$. Direct integer comparisons $p_N^j <p_j^{j+1}\le p_{N+1}^j$ give witnesses for the five record primes in $2<p_N\le200$.

| $N$ | $p_N$ | $m$ |
|---:|---:|---:|
| 2 | 3 | 1 |
| 4 | 7 | 1 |
| 9 | 23 | 1 |
| 24 | 89 | 2 |
| 30 | 113 | 2 |

The program also checks $p_N^{N-1}<p_{N-1}^N$ for all five. This completes the proof at every record index $N\ge2$.

## A certificate for the published record table

For $q=p_{N-1}>2$, Rosser–Schoenfeld give $\pi(q)<1.25506q/\log q$. Thus

$$w_{N-1}>q\log q/\pi(q)>\tfrac34(\log q)^2
>\tfrac13\lfloor\log_2q\rfloor^2.$$

Here $1.25506<4/3$ and $\log2>2/3$. Consequently the elementary test $3(p_N-q)<\lfloor\log_2q\rfloor^2$ suffices. All 79 published record primes above 200 pass. For the 85th record $p_N=101412319996363309069$, the preceding prime is $101412319996363309033$, giving a preceding gap of 36. For all 84 noninitial records the verifier checks the primality of the preceding prime, the primality of the record prime and compositeness of every intervening integer. Primality uses Lucas certificates with complete certified factorizations of $q-1$. Compositeness uses a failing strong probable-prime test. The status of each listed start as a global record comes from the source table. [Rosser and Schoenfeld, Corollary 1, Illinois J. Math. 6 (1962)](https://doi.org/10.1215/ijm/1255631807) · [record table by Brian Kehrig and predecessors](https://oeis.org/A002386/b002386.txt)

## Values for records 76 through 85

For each record start $R=p_N$ use the complete chain of preceding primes $q=p_{N-m}$, and write $R'=p_{N+1}$. By (1), $m$ works exactly when $R-q<w(q)\le R'-q$, where $w(q)=q(e^{\log q/\pi(q)}-1)$. The exact value of $\pi(q)$ is unnecessary. For each tested $q>2953652287$ equation (6.7) of Dusart’s Theorem 6.9 traps $\pi(q)$ between

$$ {q\over L}\left(1+{1\over L}+{2\over L^2}\right),\qquad
{q\over L}\left(1+{1\over L}+{2.334\over L^2}\right),\qquad L=\log q. $$

If $l\le\log q\le h$ and $J_0\le\pi(q)\le J_1$, then $ql/J_1\le w(q)\le qh/(J_0-h)$ whenever $J_0>h$. This follows from $u\le e^u-1\le u/(1-u)$ for $0\le u<1$. We bound logarithms of $q=2^s t$, $1\le t<2$, by expanding $\log t=2\sum_{i\ge0}z^{2i+1}/(2i+1)$ with $z=(t-1)/(t+1)$. The 15-term remainder is bounded above by $2z^{31}/(31(1-z^2))$. All comparisons use rational arithmetic. Search toward smaller $q$ stops once $q+w(q)<R$, since all earlier endpoints are smaller. [Dusart (2010), Theorem 6.9, equation (6.7)](https://arxiv.org/abs/1002.0442)

| Record rank | A246794, least $m$ | A246795, greatest $m$ | A246796, number of witnesses |
|---:|---:|---:|---:|
| 75 | 6 | 44 | 39 |
| 76 | 15 | 51 | 37 |
| 77 | 6 | 36 | 31 |
| 78 | 7 | 45 | 39 |
| 79 | 12 | 40 | 29 |
| 80 | 11 | 51 | 41 |
| 81 | 8 | 46 | 39 |
| 82 | 12 | 45 | 34 |
| 83 | 8 | 48 | 41 |
| 84 | 6 | 37 | 32 |
| 85 | 4 | 45 | 42 |

The three OEIS entries list terms through record 75 in the versions reviewed on December 11, 2026. Its endpoints agree with the 2014 source comment. The new rows extend those published lists. [A246794 source](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A246/A246794.seq) · [A246795 source](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A246/A246795.seq) · [A246796 source](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A246/A246796.seq)

Run `python verify_record_gaps.py` and `python verify_record_values.py` in this directory with a standard Python 3 interpreter and assertions enabled. Both check shipped certificates. Passing `--generate` deterministically rebuilds the certificates from `record-starts.txt`.
