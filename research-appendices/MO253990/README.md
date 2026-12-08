# A metric criterion for modular bounds in generalized Orlicz spaces

Let $\varphi$ and $\psi$ be continuous nondecreasing functions on $[0,\infty)$ with nonnegative values and with $\varphi(0)=\psi(0)=0$. Write $\rho_\eta(f)=\int\eta(|f|)\,d\mu$ for the corresponding modular, using the relevant measure for each space. Define the F-gauge by

$$
N_\eta(f)=\inf\{t>0:\rho_\eta(f/t)\le t\}.
$$

For a real linear map $L$ between the generalized Orlicz spaces and any fixed $C>0$, the following are equivalent.

$$
\begin{aligned}
&\rho_\psi(Lf)\le C\,\rho_\varphi(f) &&\text{for every } f,\\
&N_\psi(CL f)\le C\,N_\varphi(f) &&\text{for every } f.
\end{aligned}
$$

This characterizes the modular estimate using the F-gauges from Goulifet's question, with the same constant in both statements. The common fixed normalization $\alpha>0$ in the question gives $N_\eta^{(\alpha)}(f)=N_\eta(\alpha f)$. Applying the criterion to $\alpha f$ gives the same equivalence for those gauges. [MathOverflow question 253990](https://mathoverflow.net/questions/253990/boudedness-of-linear-operator-between-generalized-orlicz-spaces)

## Proof

For every $t>0$,

$$
N_\eta(tf)\le t\quad\Longleftrightarrow\quad \rho_\eta(f)\le t.
$$

The reverse implication uses $t$ as an admissible scale in the definition of $N_\eta(tf)$. For the forward implication, the admissible scales form an upper set by monotonicity of $\eta$. Therefore every $s>t$ is admissible and $\rho_\eta((t/s)f)\le s$. Letting $s$ decrease to $t$, continuity of $\eta$ and Fatou's lemma give $\rho_\eta(f)\le t$.

Suppose the modular estimate holds and choose $t>0$ with $N_\varphi(f)\le t$. Apply the threshold identity to $f/t$, use the estimate on $f/t$, and apply the identity again at scale $Ct$. The result is $N_\psi(CL f)\le Ct$. Taking the infimum of these $t$ gives the gauge estimate.

Conversely, choose $t>0$ with $\rho_\varphi(f)\le t$. The threshold identity gives $N_\varphi(tf)\le t$. Apply the gauge estimate to $tf$, use $L(tf)=tL(f)$, and apply the identity at scale $Ct$. This gives $\rho_\psi(Lf)\le Ct$. Taking the infimum again recovers the modular estimate. These arguments cover a zero right-hand side by taking arbitrarily small positive $t$. An infinite right-hand side satisfies the inequality immediately.

## An example

Even for the same modular, ordinary Lipschitz continuity for the F-gauge allows maps that fail the modular estimate. On a one-point probability space, take $\eta(u)=e^u-1$ for $u\ge 0$ and $Lx=2x$. An admissible scale $t$ for $x$ gives the admissible scale $2t$ for $2x$, so $N_\eta(2x)\le 2N_\eta(x)$. For $x>0$ the modular ratio is $\rho_\eta(2x)/\rho_\eta(x)=e^x+1$, which is unbounded.

For the power modulars $|x|^p$ and $|x|^q$, the [scalar Lean proof](OrliczPowerBound.lean) gives the exact criterion for $Lx=cx$. A modular bound exists precisely when $c=0$ or $p=q$.

## Lean verification

[OrliczModularCriterion.lean](OrliczModularCriterion.lean) proves the equivalence on arbitrary real subspaces of measurable functions modulo almost-everywhere equality, allowing different measures and extended-valued integrals. The final theorem is OrliczGauge.orlicz_modular_bound_iff. The original generalized Orlicz spaces are included by choosing their respective subspaces.

Verified with Lean 4.33.1 and [Mathlib v4.33.1](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). From that Mathlib environment, run

    lake env lean /path/to/OrliczModularCriterion.lean

The axiom audit reports only propext, Classical.choice and Quot.sound.
