# Strict consecutive increases through thirty-one vectors

The [integer box checker](longer-comparisons-check.py) extends the [outlier argument](outlier-comparisons.md) from fifteen to thirty-one vectors. For each row in the table it proves $p(n-2)<2q\le p(n)$. These are paper results with exhaustive, integer-arithmetic interval certificates.

| $n$ | $q$ | $r_{\rm test}$ | Passing boxes | Infeasible boxes | Subdivisions |
|---|---|---|---:|---:|---:|
| 17 | 267/278 | 1/17 | 3,004 | 1,809 | 4,812 |
| 19 | 82/85 | 5/96 | 4,692 | 2,537 | 7,228 |
| 21 | 91/94 | 5/107 | 6,908 | 3,308 | 10,215 |
| 23 | 333/343 | 9/212 | 9,783 | 3,989 | 13,771 |
| 25 | 254/261 | 8/205 | 17,528 | 5,778 | 23,305 |
| 27 | 353/362 | 9/250 | 29,163 | 7,824 | 36,986 |
| 29 | 253/259 | 1/30 | 69,811 | 14,180 | 83,990 |
| 31 | 406/415 | 1/32 | 767,793 | 59,095 | 826,887 |

We retain all notation, inequalities and rounding conventions of the preceding two notes. The following improvements to (8)–(10) suffice.

**Maximum individual perpendicular coordinate.** For a remaining vector $j$, $|y_j-m|\le\sqrt{(M-1)V/M}$. Indeed all $M$ deviations from $m$ sum to zero. Cauchy–Schwarz bounds the sum of their squares away from $j$ below by $(y_j-m)^2/(M-1)$. Hence
$$
 Y_{\max}=\min\{v,\sqrt{u},(v+w)/M+\sqrt{(M-1)V/M}\}
$$
is an upper bound for every $|y_j|$. For the exceptional-row inner product, an upper bound on its absolute value is then
$$
 A=(1-r)\sqrt{1-Y_{\max}^2}+vY_{\max}
$$
because $h(y)=(1-r)\sqrt{1-y^2}+vy$ increases for $0\le y\le v$. The interval implementation uses this refinement only when its upper bound on $Y_{\max}$ does not exceed its lower bound on $v$. In other boxes it bounds the square-root expression by one. It also retains the prior upper bound on $A$.

**Exceptional-row higher powers.** Set $c_3=2^{1-q}{q\choose3}$. For $|d|\le A$, the odd tail can be bounded below by
$-[c_3 A+(c-c_3)A^3] d^2$: separate degree three and bound each remaining odd power below by $-A^3d^2$. This improves (9) by
$$
                      2(c-c_3)(A-A^3)H .
$$
Any fixed valid $A\in[0,1]$ can be used in this formula and the matching (9). The checker uses its same upper endpoint for both. The next positive even-moment contribution $a_2d^4(1-d^2)$ in (6) improves the two exceptional rows by at least
$$
                  2a_2(1-A^2)H^2/M
$$
using Cauchy–Schwarz on the $M$ inner products squared. In each positive improvement the coefficient is rounded down.

**Remaining pairs.** Write $h=1-q$. The logarithm polynomial $\ell=\ell(U)$ of (10) is nonnegative, so $e^\ell-1\ge\ell+\ell^2/2=:\lambda$ improves the former correction for cross pairs. For all remaining pairs $G(d)=2(t^q-t)\ge2h t(1-t)=h(1-d^2)/2$, by the tangent bound for $t^{q-1}$. For a cross pair this elementary contribution is at most $2ht$ and its full contribution is at least $2\lambda t$. Put $R_0=\max(0,1+s^2-2\rho)\le2\sum_{\rm cross}t$. If $\lambda\ge h$, we may therefore use the larger of
$$
      \lambda R_0,\qquad
      h B_{\mathrm{rest}}/2+(\lambda-h)R_0 .
$$
The interval check first rounds $\lambda$ down, applies this comparison to the rounded value, and uses lower bounds for $B_{\mathrm{rest}}$ and $R_0$.

As before each competitor is checked by exact rational powers. The lower-bound certificate uses 30 even moments at $n=17$ and 40 at the remaining sizes. All boxes use units of $2^{-19}$. Combining the table with the preceding comparisons gives the strict chain $p(3)<p(5)<\cdots<p(31)$.
