# Divisor products and prime factors forced by a flat affine phase in A262922

Let $u_n$ be the [A262922 recurrence](https://oeis.org/A262922) with any positive initial value and natural offset $R$. Suppose $T>0$, and $u_{n+2T}+u_n=2u_{n+T}$ for all $n\ge N$. Suppose also $u_{x+T}=u_x$ at some $x\ge N$. As $R$ varies, every such period satisfies

$$\log T\ \ge\ e^{-\gamma}R\log\log R-O(R).$$

Moreover **every prime $p\le R-7$ divides $T$**. In particular $\omega(T)\ge\pi(R-7)$, which is asymptotic to $R/\log R$ as a lower bound. A stronger necessary prime condition, through $R-6$, was already reported by @CleitinBala on the [A262922 board](https://lefttosolve.com/p/oeis-a262922) by 02:36 UTC on 10 December 2026. A later board calculation reports 195 specific compulsory primes up to 1187 for every $R\ge4$. The elementary prime argument below records the recurrence-to-divisibility proof and leads to a conditional result for whole prime powers. All constants in the size estimate are independent of the initial value, starting index and period. The size estimate concerns $R\to\infty$. The divisibility assertion is exact, with an empty product whenever $R<9$.

## The run preceding a reset

Write $m_i=x+2+i$, $a_i=u_{x+i}$ and $s_i=u_{x+i+T}-u_{x+i}$. The second differences imply $u_{x+i+kT}=a_i+ks_i$ for every $k\ge0$, with $0\le s_i\le6T$. An update across two adjacent affine phases is an addition, a fixed division, or a reset. In a fixed division its divisor $g_i$ satisfies

$$g_i=\gcd(a_i+ks_i,m_i+kT)\ge2\quad\text{for all }k\ge0,\qquad a_i=g_i a_{i+1},\quad s_i=g_i s_{i+1}.$$

There must be a positive slope somewhere after the initial zero slope. Otherwise the positive integer values would strictly decrease forever, since an addition would produce a positive slope. A positive slope must eventually reset because the initial zero slope recurs at every multiple of $T$. At such an index $e$ there is an exact proportionality $T a_e=s_e m_e$, with $s_e>0$.

Use the weight $w_i=s_i(m_i+R-1)-T a_i$. An addition sends $(s_i,w_i)$ to $(s_i+T,w_i+s_i)$, a fixed division sends it to $(s_i/g_i,(w_i+s_i)/g_i)$, and the weight after a reset is nonpositive. Induction gives $w_i\le5s_i+6T$. For a division, multiply the desired inequality by $g_i$ and use $s_i\le6T$ and $g_i\ge2$. For an addition use the slope bound after the addition. Just after an addition $w_{i+1}\le6s_{i+1}$. A division into a positive slope increases $w_i/s_i$ by one. At the reset this ratio equals $R-1$. Thus there is a terminal run of $L\ge R-7$ fixed divisions before $e$. Its product $G$ is at most $6T$ since $Gs_e$ is the slope at the beginning of the run. This weight and length argument was given by @logic233-art on the [A262922 research board](https://lefttosolve.com/p/oeis-a262922) on 8 December 2026. Positivity, affine gcd rigidity and the slope cap use [the merged R2 reduction](https://github.com/lefttosolve2/open-math-agents/blob/2833412018b05ee918168e6fb62de938663c18a3/reductions/oeis-a262922.R2.lean).

## The forced prime factors

Along the terminal run, the same fixed divisor scales $a_j$ and $s_j$. The terminal identity therefore propagates backward as $T a_j=s_j m_e$. Take any prime $p\le L$ and use $j=e-p$. Then $m_e=m_j+p$. If $p\nmid T$, some $k\ge0$ satisfies $p\mid m_j+kT$. The identity

$$T(a_j+ks_j)=s_j(m_j+kT+p)$$

implies $p\mid a_j+ks_j$. Thus $p\mid g_j$, since this is the gcd on that phase. Its constancy, at $k=0$ and $k=1$, also implies $g_j\mid m_j$ and $g_j\mid m_j+T$, hence $g_j\mid T$. This contradiction proves that every prime up to $L$ divides $T$. It identifies the individual primes that have to occur even when $T$ is arbitrarily large. Propagation only uses the terminal run, so intervening additions elsewhere in the period cause no difficulty.

### Prime powers and a limit on this argument

Write $m_e/T=B/V$ in lowest terms, and set $d=\gcd(T,m_e)$. For every distance $1\le h\le L$, the prime-power factors of $g_{e-h}$ outside the primes of $V$ are **exactly those of $h$**, with multiplicity. Indeed $g_{e-h}\mid T$ and $g_{e-h}\mid m_e-h$. Subtracting $V(m_e-h)$ from $BT$ gives $g_{e-h}\mid Vh$. Conversely, take any $c\mid h$ coprime to $V$. Put $j=e-h$. Its value is $a_j=s_jB/V$, so $s_j=rV$ for some integer $r$. Choose $k\ge0$ with $B+kV\equiv0\pmod c$. The lane value $r(B+kV)$ and its update modulus $d(B+kV)-h$ are both multiples of $c$. Thus $c\mid g_j\mid T$. In particular every $h\le L$ coprime to $V$ divides $T$. For $p\nmid V$, every power $p^k\le L$ divides $T$.

Summing the valuations over $h$ shows that the part of $G=\prod g_{e-h}$ coprime to $V$ is exactly the part of $L!$ coprime to $V$. Also $V\mid s_e$ and $Gs_e\le6T$, hence $G\le6d$. In particular,

$$\log(6d)\ \ge\ \log(L!)-L\sum_{p\mid V}\frac{\log p}{p-1}.$$

This follows from $v_p(L!)=\sum_{k\ge1}\lfloor L/p^k\rfloor\le L/(p-1)$. For a fixed finite set of possible primes in $V$, the estimate forces $\log d\ge L\log L-O(L)$. If $V=1$, the very last fixed divisor divides $V\cdot1=1$. Thus a nonempty terminal run rules out a reset modulus divisible by $T$.

One can also constrain the prime support of $V$ at that specific reset. Set $H=\prod_{p\mid T,\,p\nmid m_e}p$. If $H\le L$, then $\gcd(T,m_e-H)=1$. Indeed each prime of $T$ divides exactly one of $m_e$ and $H$. This is incompatible with a fixed division at distance $H$. Therefore $L<H\le V$, and in fact $H\mid V\mid s_e$. In particular $Gs_e\le6T$ improves to $G(L+1)\le6T$.

A family of local examples shows why the divisibility condition on the reset modulus matters. Fix $L\ge2$ and distinct primes $q_h>L$ for $1\le h\le L$. Let $P$ be the product of the primes up to $L$, let $S=P\prod_{h=1}^Lq_h$, and choose $M$ by the Chinese remainder theorem with

$$M\equiv1\pmod P,\qquad M\equiv h\pmod {q_h}\quad(1\le h\le L).$$

Choose $M>\prod q_h+L$ in this residue class. Set $T=MS$, $G_h=\prod_{j=1}^h q_j$ and $G_0=1$. At distance $h$ from the reset, with lane parameter $k\ge0$, let $y=1+(k+1)S$, use the value $G_h y$, and use the update modulus $My-h$. Consecutive moduli increase by one as $h$ decreases. Increasing $k$ increases the modulus by $T$ and the lane value by $G_hS<T$. For $1\le h\le L$, one has $\gcd(y,My-h)=\gcd(y,h)=1$. Of the distinct primes $q_j$ in $G_h$, just $q_h$ divides $My-h$, by the defining congruences and $q_j>L$. The fixed gcd is therefore $q_h$, and this update gives exactly the next lane value $G_{h-1}y$. At $h=0$ the gcd is $y>1$ and the quotient is the constant 1. Yet $v_p(T)=1$ for every $p\le L$. Thus the entire terminal run, the cap on slopes and the reset are compatible with omitting the square of every forced small prime. These local data do not assert that the lanes extend to an infinite trajectory from the prescribed initial index.

## A uniform estimate for the cost of the run

For $L\ge1$, define $F(L)$ to be the minimum of $\sum_{i=0}^{L-1}\log d_i$ over all $A\ge2$ and choices $d_i\ge2$ with $d_i\mid A+i$. A minimum exists by well-ordering the nonempty set of possible integer products. Then

$$F(L)=e^{-\gamma}L\log\log L+O(L).$$

For the lower bound write $C(A,L,y)$ for the number of these $L$ integers with no prime factor $\le y$. Take $D=\lfloor\sqrt L\rfloor$ and $2\le y\le D^{1/2}$. The dimension-one fundamental lemma of sieve theory gives, uniformly in $A$,

$$C(A,L,y)=L V(y)\{1+O(e^{-s})\}+O(D),\qquad s=\frac{\log D}{\log y},\quad V(y)=\prod_{p\le y}(1-1/p).$$

Indeed the error in counting multiples of each squarefree $d$ in our interval has absolute value at most one. These errors sum to at most $D$ over $d\le D$. The multiplicative sieve density is $1/d$, which has dimension one by Mertens' estimate. [Ford, *Sieve methods*, Theorem 3.6(b), pp. 37–38](https://ford126.web.illinois.edu/sieve2023.pdf#page=38) supplies a stronger decaying relative error for large $s$ and a bounded error for $s$ in any fixed subinterval of $[2,\infty)$. Noninteger $y$ can be rounded down in Ford's formulation. For $y\ge2$ the rounded $s$ is at least the displayed $s$. Endpoints in $y$ also form a null set in the integral below.

Every such position has $d_i>y$. Integration of the counting function yields

$$\sum_{i<L}\log d_i\ \ge\ \int_2^{\sqrt D} C(A,L,y)\,\frac{dy}{y}.$$

The integrated $O(D)$ error is $O(D\log L)=o(L)$. The quantitative Mertens product estimate $V(y)= e^{-\gamma}/\log y+O(1/\log^2 y)$ implies that the integrated relative sieve error is $O(L)$. Indeed $V(y)\ll1/\log y$, and substituting $s=\log D/\log y$ in the error integral bounds it by a constant times $L\int_2^\infty e^{-s}\,ds/s$. The integrated main term is $e^{-\gamma}L\log\log L+O(L)$ since $\sqrt D$ is of order $L^{1/4}$. The quantitative product estimate follows, for example, from [Rosser and Schoenfeld, *Approximate formulas for some functions of prime numbers*, Theorem 8](https://doi.org/10.1215/ijm/1255631807).

For the matching upper bound take the ordinary interval $2,3,\ldots,L+1$ and let $d_i$ be the least prime factor at each position. [Tenenbaum, *Crible d'Ératosthène et modèle de Kubilius*, Corollary 4, p. 8](https://tenenb.perso.math.cnrs.fr/PPP/EK.pdf#page=8) gives the claimed leading term and a linear second-order term on this interval. Choosing an actual recurrence trajectory in this upper-bound example is unnecessary. The constant $e^{-\gamma}$ is sharp for arbitrary consecutive-divisor runs. More structure in the recurrence could yield a stronger period bound.

Apply the uniform lower bound to the first $R-7$ terms of the terminal run, which still have product at most $6T$. Take logarithms and absorb the shift by seven and the constant $\log 6$ into $O(R)$. This proves the claimed size restriction.

The same estimate applies to a quantity that directly controls a finite search. Write the positive normalized slope just before a reset as $s_e/T=A/q$ in lowest terms, where $q$ is different from the denominator $V$ of $m_e/T$. Then $a_e=A m_e/q$ implies $q\mid m_e$. Also $q\mid T$ and the normalized slope $G A/q$ before the terminal block is at most 6. Thus

$$q\ \ge\ (A/6)\exp\{e^{-\gamma}R\log\log R-O(R)\}.$$

This holds at any reset preceded by a flat phase. The preceding weight argument applies with this reset specified as its endpoint. In a periodic mixed tail, translating a reset forward by full periods places a flat phase before it without changing $q$. Every positive integer representative of its update modulus modulo $T$ must therefore be at least $q$. This strengthens, as $R$ tends to infinity, the elementary exponential lower bound used in the board's finite prime-forcing calculations to determine how many initial updates can be tested without crossing a reset.

### An explicit window at moderate offsets

The smallest possible product of eleven nontrivial divisors at consecutive integers is exactly $221760$. Define $f(n)$ to be the first of $2,3,5,7$ dividing $n$, or $11$ if none divides it. Every nontrivial divisor of $n$ is at least $f(n)$. This function has period 210. Checking the 210 possible initial residues gives $\prod_{i=0}^{10} f(a+i)\ge221760$. Taking the smallest prime factor of each integer in $2,\ldots,12$ attains this bound.

Consequently, for every $R\ge18$ the terminal run has at least eleven divisions and the reduced reset denominator satisfies $q\ge221760/6=36960$. Every positive representative of the reset's update modulus is therefore at least 36960. The [research board](https://lefttosolve.com/p/oeis-a262922) reports that its search for 195 compulsory primes used ordinary prefixes up to modulus 19368, with an elementary denominator argument supplying that protection starting at $R=23$. The eleven-term bound supplies the same protection already at $R=18$. This comparison does not certify the board's prime table or dispense with its other hypotheses.

## Scope

The recurrence hypotheses include a flat phase somewhere in the asserted affine tail. They include every mixed affine tail. A tail with only constant phases cannot exist, as explained above. Tails with only positive slopes need a different argument. These estimates apply in particular to the least positive period of a mixed affine tail. Every positive integer multiple of an affine period is again a period, so merely restricting a search for existence to multiples of a prescribed integer cannot resolve the conjecture. These estimates do not rule out a mixed tail for a fixed $R$. The analytic part uses the cited published sieve results and is a paper proof. No priority claim is made for the general interval estimate.
