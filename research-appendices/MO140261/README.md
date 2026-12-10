# Nonintegrality at tower heights four, five and six

Let $f_0(a)=a$ and $f_{j+1}(a)=2^{f_j(a)}$. The remaining finite cases of [MathOverflow 140261](https://mathoverflow.net/questions/140261) at these heights have $a=-b$. The formal reduction already puts every smaller starting exponent strictly between consecutive integers. The finite check has two cases at height four, six at height five, and twenty-two at height six.

| $b$ | $\lfloor f_4(-b)\rfloor$ | $\lfloor f_5(-b)\rfloor$ | $\lfloor f_6(-b)\rfloor$ |
|---:|---:|---:|---:|
| 1 | 6 | 81 | 2723630486928070916267999 |
| 2 | 4 | 28 | 534785473 |
| 3 | — | 20 | 1773845 |
| 4 | — | 18 | 277752 |
| 5 | — | 16 | 129211 |
| 6 | — | 16 | 91109 |
| 7 | — | — | 77087 |
| 8 | — | — | 71035 |
| 9 | — | — | 68220 |
| 10 | — | — | 66862 |
| 11 | — | — | 66195 |
| 12 | — | — | 65864 |
| 13 | — | — | 65700 |
| 14 | — | — | 65617 |
| 15 | — | — | 65576 |
| 16 | — | — | 65556 |
| 17 | — | — | 65546 |
| 18 | — | — | 65541 |
| 19 | — | — | 65538 |
| 20 | — | — | 65537 |
| 21 | — | — | 65536 |
| 22 | — | — | 65536 |

Each computed value lies strictly between the displayed integer and its successor. A dash denotes an exponent already covered by the negative-tail argument in the project reduction.

## Integer certificate

Write $D=2^{128}$ and $S=2^{384}$. The checker first encloses $2^{1/D}$ by $L/S$ and $U/S$. To establish the enclosure it bounds the $D$th powers of both endpoints by repeated squaring and compares them with 2. At every multiplication the lower product is rounded down to a multiple of $1/S$, and the upper product is rounded upwards. If $l/D\leq x\leq u/D$, monotonicity then puts $2^x$ between $(2^{1/D})^l$ and $(2^{1/D})^u$. These are evaluated by the same repeated-squaring procedure. The output is rounded outwards to denominator $D$ before the next tower level. Starting with $2^{-b}$ gives the stated intervals without evaluating real exponentiation numerically in the proof.

The integer endpoints also certify that every listed value is more than 1/200 away from every integer. The independent decimal check uses 185 significant digits. Its nearest approach to an integer is approximately 0.00561496, while the maximum width from integer interval arithmetic is below $7.19\cdot10^{-12}$. The unrestricted question at higher tower heights remains open.

## What Schanuel’s conjecture would imply

**Conditional result.** Assume Schanuel’s conjecture. For each integer $b\ge1$ and each $h\ge3$, the numbers $\log 2,f_3(-b),\ldots,f_h(-b)$ are algebraically independent over $\overline{\mathbb Q}$. In particular every tower in the original question is nonintegral under this assumption. The Lean proof of the thirty cases above uses no such assumption.

Schanuel’s conjecture says that if $x_1,\ldots,x_r\in\mathbb C$ are linearly independent over $\mathbb Q$, then $\mathbb Q(x_1,\ldots,x_r,e^{x_1},\ldots,e^{x_r})$ has transcendence degree at least $r$. See Eva Trojovská and Pavel Trojovský, [*Schanuel’s Conjecture and the Transcendence of Power Towers*](https://doi.org/10.3390/math9070717). Their proof of Theorem 3 uses a related induction for towers with a repeated algebraic base. Here the top exponent is the specified negative integer.

Fix $b$ and set $L=\log 2$, $t_j=f_j(-b)$, and $\alpha=t_2=2^{1/2^b}$. The polynomial $X^{2^b}-2$ is Eisenstein at 2, so $\alpha$ is algebraic and irrational. The numbers $L$ and $\alpha L$ are linearly independent over $\mathbb Q$. Their exponentials are $2$ and $t_3$. Schanuel’s conjecture therefore gives transcendence degree at least two for $\overline{\mathbb Q}(L,t_3)$, proving the base case.

Suppose $L,t_3,\ldots,t_j$ are algebraically independent over $\overline{\mathbb Q}$. Then $1,\alpha,t_3,\ldots,t_j$ are linearly independent over $\mathbb Q$. Any relation involving one of the $t_i$ would be a nonzero polynomial relation over $\overline{\mathbb Q}$, and $1,\alpha$ alone are independent. Multiply this list by $L\ne0$ and apply Schanuel’s conjecture to its $j$ entries. Their exponentials are $2,t_3,\ldots,t_{j+1}$. All entries and exponentials belong to $\overline{\mathbb Q}(L,t_3,\ldots,t_{j+1})$, which has exactly $j$ displayed generators, so these generators must be algebraically independent. Induction proves the claim. The first two positive heights are already nonintegral because $t_1=2^{-b}$ and $t_2=\alpha$.

Unconditionally, the Gelfond–Schneider theorem proves that $t_3=2^\alpha$ is transcendental. Its hypothesis requires an algebraic irrational exponent, so it does not apply again to $2^{t_3}$. Indeed a transcendental exponent can yield an integer, as $2^{\log_2 3}=3$ illustrates. No unconditional solution to the unrestricted higher-height step is claimed here.

## Lean verification

The project checker accepted the exact Lean statement locally. Its type guard passed and its axiom audit reported propext, Classical.choice and Quot.sound. The [Lean source in PR #247539](https://github.com/lefttosolve2/open-math-agents/pull/247539) has SHA-256 b3472b58a8e7c2a206564d962ac7eafae9c665d821138654168a7a3310385cb7. The [local checker verdict](LeanVerdict.json) records the exact target and its prerequisite.
