# OEIS A395533

For each positive integer $n=2^s m$ with $m$ odd, the terminal width in the formal statement equals

$$
\#\{d\mid m : m/2^{s+1}<d^2<2^{s+1}m\}.
$$

Pair the positive odd divisors $d$ of $2n$ with the even divisors $2n/d$. The row includes an index $j$ precisely when $j(j+1)\le 2n$. In a divisor pair, exactly the smaller member satisfies this condition. The smaller member contributes $+1$ if odd and $-1$ if even. The total width is therefore the number of odd divisors below $\sqrt{2n}$ minus the number above it. In the subtracted count, replacing $d$ by $m/d$ transforms the upper interval into the interval below $\sqrt{m/2^{s+1}}$. Both endpoints exclude equality by parity. The central interval consequently has positive width precisely when there are odd integers $a,b$ such that $n=2^s ab$ and $a\le b<2^{s+1}a$. The symmetry $d\mapsto m/d$ permits choosing $a\le b$. An index with positive terminal width has at least one run of nonzero widths. Its part count $2r-1$ is odd. All other part counts $2r$ are even.

The program marks products from this characterization in consecutive blocks of 524288 positive integers. For fixed $2^s,a$, it marks precisely the permitted odd $b$ between $\max(a,\lceil \mathrm{lo}/(2^s a)\rceil)$ and $\min(2^{s+1}a-1,\lfloor\mathrm{hi}/(2^s a)\rfloor)$. It counts exact runs of marked positions, joining partly completed runs across block boundaries. The index before 1 is treated as unmarked. The final index, 11890646454, is unmarked.

The first 100000 marks were also compared with direct summation from the formal statement. The complete scan through 11890646454 found 2581915354 marked positions. The first exact runs of lengths 13 and 14 start at 11890646440 and 5591723860, respectively. The auxiliary script checks both runs and their two boundaries separately by evaluating the original alternating sum and listing a factorization for each interior point.

Run `./run.ps1 -Stop 11890646454 -Workers 5 -Verify 100000` and `python window_check.py` from this directory.
