# Four sequences at maximal prime gaps 76 through 85

For a maximal prime gap with start $p=p_N$ and end $q=p_{N+1}$, the associated term of A246777 is $\lfloor p^{1+1/N}\rfloor-q$. This uses the gap starting at $p$, whereas the positivity criterion for A246795 in record-predecessor.md uses the gap immediately preceding $p$. The OEIS entry for A246777 lists 75 terms, ending with 228. [A246777 source](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A246/A246777.seq)

| Record rank | A246794 | A246795 | A246796 | A246777 |
|---:|---:|---:|---:|---:|
| 75 | 6 | 44 | 39 | 228 |
| 76 | 15 | 51 | 37 | 333 |
| 77 | 6 | 36 | 31 | 325 |
| 78 | 7 | 45 | 39 | 381 |
| 79 | 12 | 40 | 29 | 388 |
| 80 | 11 | 51 | 41 | 372 |
| 81 | 8 | 46 | 39 | 370 |
| 82 | 12 | 45 | 34 | 351 |
| 83 | 8 | 48 | 41 | 256 |
| 84 | 6 | 37 | 32 | 314 |
| 85 | 4 | 45 | 42 | 220 |

Two verifications establish the table. Both use the companion rational logarithm bounds and the supplied certificates of prime positions relative to each starting point.

1. Without using published prime indices, apply the estimates in Axler’s Propositions 3 and 5. Put $L=\log p$ and $J=\pi(p)$. For $p\ge19\,027\,490\,297$ those propositions put $J$ between $p\sum_{k=1}^8 c_k/L^k$, with lower and upper coefficient vectors

   $$c^-=(1,1,2,5.85,23.85,119.25,715.5,5008.5),$$
   $$c^+=(1,1,2,6.15,24.15,120.75,724.5,6601).$$

   Positive coefficients and rational enclosures for $L$ give lower and upper rational bounds $J_0,J_1$. With $\ell\le L\le h$, the inequalities for the exponential in the companion paper give $p\ell/J_1\le p^{1+1/J}-p\le ph/(J_0-h)$. Both endpoints have the same integer part in all eleven rows. Subtract the certified gap $q-p$ to obtain A246777. The small chain of preceding primes and Dusart’s estimate give the first three columns as in record-predecessor.md. [Axler, *New estimates for some functions defined over primes*, INTEGERS 18 (2018), A52, Propositions 3 and 5](https://math.colgate.edu/~integers/s52/s52.pdf)

2. Independently of these prime counting estimates, insert the prime indices from the Rising Gap table. For each tested prime $r=p_j$ and integer $t\ge r$, one has $r^{1+1/j}>t$ precisely when $\log r>j\log(1+(t-r)/r)$. Using $u-u^2/2\le\log(1+u)\le u$ for $u\ge0$ separates all comparisons in this calculation by strict inequalities. For $r=p$ test $t=q+v$ and $q+v+1$ to certify the fourth column. For $r=p_{N-m}$ test $t=p$ and $q$ to confirm every witness in the first three columns. All four columns agree. The prime indices used in this second method are tabulated inputs. [Record gap sizes, start primes and prime indices](https://www.pzktupel.de/RecordGaps/Risinggap.php)

Run the companion record-margins.py with Python 3.10 or later and assertions enabled. It rechecks the supplied primality and compositeness certificates, computes the two sets of comparisons and requires the results to agree.
