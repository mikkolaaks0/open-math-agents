# No odd affine period for the A262922 recurrence

Let $R\ge4$, let $u_0$ be a positive integer, and for $n\ge0$ set $q=n+2$. If $\gcd(u_n,q)=1$, set $u_{n+1}=u_n+q+R$; otherwise set $u_{n+1}=u_n/\gcd(u_n,q)$. For every odd positive integer $P$, there is no $N$ with

$$
u_{n+2P}+u_n=2u_{n+P}\qquad(n\ge N).
$$

Consequently, a quasi-period in the conjecture for A262922 would have to be even. The companion Lean proof also excludes period 2. [OEIS A262922](https://oeis.org/A262922)

## The form of a transition in one phase

Assume the displayed relation. For each phase modulo $P$, the phase values form a positive integer arithmetic progression. Write the input and output of a transition as $a+s j$ and $b+t j$ respectively, with $s,t\ge0$, and its tested index as $Q+Pj$. This also works across the boundary of the cycle: shifting the cycle changes the intercept, and each phase slope stays the same.

The transition is an addition exactly when its output agrees with the affine function $a+Q+R+(s+P)j$. A division strictly decreases the positive input and thus cannot give this output. Two distinct affine functions agree at most once. After discarding finitely many cycles every phase has a fixed rule.

We use the following divisibility fact. If $A+Sj$ divides $B+Tj$ for all $j\ge0$, with $A,S>0$, then $B+Tj=d(A+Sj)$ with a fixed integer $d$. Indeed, $A+Sj$ divides the fixed integer $SB-TA$, so this integer vanishes. At $j=0$, divisibility gives $A\mid B$ and the claim follows.

A division is a *reset* if its input slope is positive and its output slope is zero. Every other division has a constant divisor $d>1$. If its output slope is positive, apply the divisibility fact to the output, which divides the input. If both slopes are zero, both input and output are positive constants, so their ratio is fixed. The constant $d$ divides $Q+Pj$ for all $j$, hence divides both $Q$ and $P$. Since $P$ is odd, $d\ge3$.

At a reset in a coprime phase, meaning $\gcd(Q,P)=1$, the input must be $b(Q+Pj)$, where $b$ is its constant output. To see this, write $g_j=\gcd(a+s j,Q+Pj)$. Then $b g_j=a+s j$, so $b$ divides both $a$ and $s$ and $g_j$ is affine with strictly positive slope. Apply the divisibility fact to $g_j\mid Q+Pj$ to obtain $Q+Pj=e g_j$. The integer $e$ divides $Q$ and $P$ and hence is 1. In particular the input slope to this reset is a positive multiple of $P$.

## Coprime phases must add

Three consecutive additions cannot occur. Choose a sufficiently late cycle where their tested indices are $Q,Q+1,Q+2$ with $Q$ even, possible since $P$ is odd. The first addition requires odd input. Adding $Q+R$ and then $Q+1+R$ changes its parity, so the third addition receives even input at even index $Q+2$, a contradiction.

Suppose a reset occurs in a coprime phase. Start just after the preceding reset, with slope 0. If the cycle has a single reset, take the preceding occurrence of that same phase. Before the final reset each division has constant divisor $d\ge3$. At the start and immediately after each such division, the slope is strictly less than $P$. In fact, a block of at most two additions raises a slope smaller than $P$ to one smaller than $3P$, so the next division leaves it smaller than $P$ again.

Let $s_0<P$ be the slope just after the last such division, or 0 at the start if there is none. Write $L\in\{0,1,2\}$ for the number of additions from there to the final reset. Its input slope $s_0+LP$ is a positive multiple of $P$, so $s_0=0$ and $L\in\{1,2\}$. If $c>0$ is the constant value just after that division or at the start, the input to the final reset, at $Q+Pj$, is

$$
c+L(Q+Pj)+LR-\frac{L(L+1)}2.
$$

This must agree with $b(Q+Pj)$. Comparing slopes gives $b=L$, then comparing intercepts gives $c+LR=L(L+1)/2$. This contradicts $c>0$, $R\ge4$ and $L\in\{1,2\}$. Thus there are no resets at coprime phases. Other divisions require a divisor of both $Q$ and $P$, so every coprime phase must add.

## Parity around a multiple of the period

Take a central phase with tested index $Q$ divisible by $P$, sufficiently far into the stabilized tail. The four phases at offsets $-2,-1,1,2$ all add, because $P$ is odd. This holds for every occurrence, even if a phase repeats among these offsets.

Choose an occurrence with $Q$ even. The first addition at $Q-2$ requires odd input. The first two additions give an even input at $Q$, so the central phase divides by an even gcd. A non-reset divisor must be odd, so the central phase is a reset. Its output is a positive constant $b$, the same in both parities of $Q$.

At an occurrence with $Q$ odd, the input for the addition at $Q-1$ is odd, because $Q-1$ is even. It changes parity by $R$ before reaching the central division. This division preserves parity because its gcd divides the odd index $Q$. The next addition at the even index $Q+1$ needs the output $b$ to be odd. These two observations force $R$ to be even.

Return to an even occurrence of $Q$. The addition at $Q+1$ sends the odd value $b$ to an even value, since $Q+1$ is odd and $R$ is even. At the even index $Q+2$ the fourth addition therefore has even input, which is impossible. This closes the proof.
