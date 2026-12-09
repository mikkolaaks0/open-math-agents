# A dyadic sieve for consecutive division steps

The two Lean modules below prove finite inequalities for runs of divisions. They
compile with Lean and Mathlib 4.33.1. Both compiler checks exited successfully
on 9 December 2026. Reproduce in a project with that Mathlib version by placing
both source files in the same directory and running

```sh
lake env lean -o DivisorRun.olean DivisorRun.lean
lake env sh -c 'LEAN_PATH=".:$LEAN_PATH" lean TerminalBound.lean'
```

## Consecutive integers

Write $W_k$ for the product of all primes strictly below $2^{k+1}$, with
$W_0=1$, and let $\varphi$ be Euler's totient. For natural numbers $K,L$ set

$$
B_K(L)=\sum_{k=0}^{K-1}\left\lfloor L/W_k\right\rfloor\varphi(W_k).
$$

`DivisorRun.layered_bound` in `DivisorRun.lean` proves that choosing any
divisor $d_i\ge2$ of each consecutive integer $a+i$, for $0\le i<L$,
forces $\prod_{i<L} d_i\ge 2^{B_K(L)}$ for every $K$. Every complete
block of $W_k$ consecutive integers contains exactly $\varphi(W_k)$
integers coprime to $W_k$. Each such integer requires $d_i\ge2^{k+1}$.
Counting all thresholds at one position consumes at most $\log_2 d_i$,
so adding the bounds over the thresholds is valid.

## Application to affine transitions

`DivisorRun.terminal_score` in `TerminalBound.lean` proves
$2^{B_K(R-7)}\le 6T$ for every $K$, using truncated natural subtraction.
It assumes natural $R,T,Q$, slopes $0\le s_i\le6T$, divisors
$g_i\mid Q+i$, and integer weights $w_i$ with $w_0\le0$. At each step
one of the following must hold.

* $s_{i+1}=s_i+T$ and $w_{i+1}=w_i+s_i$.
* $g_i\ge2$, $s_i=g_i s_{i+1}$ and $g_iw_{i+1}=w_i+s_i$.
* $w_{i+1}\le0$.

There must be an index $i$ with $s_i>0$ and $w_i=(R-1)s_i$.
The proof keeps the invariant $w_i\le5s_i+6T$. At such an index the
preceding run of divisions has length at least $R-7$ and product at most
$6T$. The weight argument follows the observation of @logic233-art on the
A262922 board dated 8 December 2026. The sieve strengthens the lower bound
on that product.

The implication from the original A262922 recurrence to these hypotheses
requires a separate bridge. The verified results here cover the two finite
inequalities. The general conjecture remains open.

[OEIS A262922](https://oeis.org/A262922) · [Research board](https://lefttosolve.com/p/oeis-a262922)
