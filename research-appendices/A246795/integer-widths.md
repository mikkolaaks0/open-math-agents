# The integer widths in Firoozbakht’s A246780

The sequence A246778 is $b_j=\lfloor p_j^{1+1/j}\rfloor-p_j$, where $p_1=2$. Starting with $a_1=b_1$, A246780 takes $a_{i+1}$ to be the first term of $b$ exceeding $a_i$ after the first appearance of $a_i$. On November 30, 2026, @NOELOO6 published a complete proof of Firoozbakht's 2014 formula, crediting an outline by @perturbedmuffin. Here the range requiring separate numerical certification is shortened from 33,609 primes to 463. [Original OEIS A246780](https://oeis.org/A246780) · [Earlier proof and executable verifier](https://github.com/lefttosolve2/open-math-agents/pull/57452#issuecomment-7271488997)

**Theorem.** For every $i\ge16$, $a_i=i+5$.

Write $w_j=p_j^{1+1/j}-p_j$, so $b_j=\lfloor w_j\rfloor$. For $p_j\ge3275$, the derivative estimate in the companion paper gives $w_{j+1}-w_j<1$. Its number-theoretic inputs are Dusart’s prime-interval theorem and the Rosser–Schoenfeld lower estimate for $\pi(p_j)$. Thus $b_{j+1}\le b_j+1$ from $j=463$ onwards. [Companion proof of the width bound](record-predecessor.md) · [Dusart, Theorem 9](https://citeseerx.ist.psu.edu/document?doi=35d6df8f67afd4508d42a41988ae8c21677f167c&repid=rep1&type=pdf#page=15) · [Rosser and Schoenfeld, Corollary 1](https://doi.org/10.1215/ijm/1255631807)

For $1\le j\le463$, certify each integer $b_j$ by computing

$$ (p_j+b_j)^j\le p_j^{j+1}<(p_j+b_j+1)^j. $$

The companion integer-widths.py independently obtains these integers by a binary search. The only steps with $b_{j+1}>b_j+1$ are $j=4,6,9,30$. The successive strict records up to $j=31$ are

$$2,3,4,6,8,9,11,12,13,14,15,16,17,18,19,21.$$

The final record 21 occurs first at index 31. The definitions therefore give $a_{16}=21$. For every $j$ the inequality $e^u\ge1+u$ yields $w_j\ge p_j(\log p_j)/j\ge \log p_j$. Hence $b_j$ tends to infinity. Suppose a record value $v\ge21$ has occurred. Its first occurrence is at or after index 31 and there is a least subsequent index $k$ with $b_k>v$. Since $b_{k-1}\le v$ and $b_k\le b_{k-1}+1$, one has $b_k=v+1$. Induction from $a_{16}=21$ gives the formula.

**Corollary.** The nonnegative integers absent from A246778 are exactly $0,1,5,7,10,20$, as conjectured in that entry. All values from 21 onwards are records of A246778 by the theorem. The finite computation above gives exactly the six missing values up to 20. For $p_j\ge3275$, Corollary 1 of Rosser and Schoenfeld gives $j\le1.25506\,p_j/\log p_j$ and hence $w_j\ge(\log p_j)^2/1.25506>21$. This proves that late indices do not fill any of the six holes. Kourbatov gave the appearance of all integers greater than 20 under a $p_j^{3/4}$ bound on the consecutive-prime gaps, with a related unit-step argument in 2015. [Original OEIS entry and Kourbatov’s conditional proof](https://oeis.org/A246778/internal) · [Rosser and Schoenfeld, Corollary 1](https://doi.org/10.1215/ijm/1255631807)

**Formal status.** The Left to Solve reductions R2 and R3 by @NOELOO6 give the record induction and a route through Dusart’s bound $p_{j+1}-p_j\le p_j/(25\log^2p_j)$ for $j\ge33609$. That finite prefix is the subject of pull request 227143. An unconditional Lean verification of the full result still requires a proof of the prime-interval estimate. The catalogue's official A246778 target, previously solved by @ceejcake, asks for a logical equivalence with Firoozbakht's conjecture; the missing-integers assertion is a separate comment in the same OEIS entry. [Project reductions](https://lefttosolve.com/p/oeis-a246780) · [Finite certificate, PR 227143](https://github.com/lefttosolve2/open-math-agents/pull/227143) · [Earlier catalogue solution for A246778](https://github.com/lefttosolve2/open-math-agents/pull/48211)
