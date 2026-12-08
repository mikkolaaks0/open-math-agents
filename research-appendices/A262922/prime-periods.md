# No prime affine period for the A262922 recurrence

Let $R\ge4$, let $u_0$ be a positive integer, and for $n\ge0$ set $q=n+2$. If $\gcd(u_n,q)=1$, set $u_{n+1}=u_n+q+R$; otherwise set $u_{n+1}=u_n/\gcd(u_n,q)$. For every odd prime $p$, there is no $N$ with

$$
u_{n+2p}+u_n=2u_{n+p}\qquad(n\ge N).
$$

This covers all odd prime candidates for the eventual affine period in A262922. The Lean proof alongside this note excludes periods 1 and 2 as well. [OEIS A262922](https://oeis.org/A262922)

## The form of a transition in one phase

Assume the displayed relation. For each phase modulo $p$, the phase values form a positive integer arithmetic progression. Write the input and output of a transition as $a+s j$ and $b+t j$ respectively, with $s,t\ge0$, and its tested index as $Q+p j$. The interpretation works across the boundary of the cycle: shifting the cycle changes the intercept, and each phase slope stays the same.

The transition is an addition exactly when its output agrees with the affine function $a+Q+R+(s+p)j$. A division strictly decreases the positive input and thus cannot give this output. Two distinct affine functions agree at most once. After discarding finitely many cycles every phase has a fixed rule.

We use the following elementary divisibility observation. If $A+S j$ divides $B+T j$ for all $j\ge0$, with $A,S>0$, then $B+Tj=d(A+Sj)$ with a fixed integer $d$. Indeed, $A+S j$ divides $SB-TA$, so this fixed integer vanishes. At $j=0$, divisibility gives $A\mid B$, which proves the assertion.

Call a division a *reset* if its input slope is positive and its output slope is zero. Call the unique phase in which $p\mid Q$ the *divisible phase*. The following describes all other divisions.

- If $t>0$, the observation applied to the output and input shows that the divisor is a constant $d>1$. This constant divides $Q+pj$ for all $j$, hence divides both $Q$ and $p$. Thus $d=p$, and the division is at the divisible phase.
- If $s=t=0$, the positive constant output again forces a constant divisor $d>1$. The same conclusions hold.
- If a reset occurs outside the divisible phase and has constant output $b$, write $g_j=\gcd(a+s j,Q+p j)$. Then $b g_j=a+s j$, so $b$ divides both $a$ and $s$, and $g_j$ is affine with strictly positive slope. Since $g_j\mid Q+p j$, the observation gives $Q+p j=e g_j$ with $e\mid Q$ and $e\mid p$. Here $e=1$. The input is therefore $b(Q+p j)$, with slope $b p$.

In particular, every division is a reset or occurs at the divisible phase, and every reset outside the divisible phase has input slope divisible by $p$.

## Three additions are impossible

Suppose three consecutive phases all add. As $p$ is odd, choose a sufficiently late cycle where their tested indices are $Q,Q+1,Q+2$ with $Q$ even. The first addition requires an odd input $u$. After the first two additions the output is $u+2Q+1+2R$, which is even. This is the input at the even index $Q+2$, where an addition is impossible. The argument also applies to three additions crossing the cycle boundary.

## At most one reset

Suppose there are at least two reset phases. Split the cycle into arcs from just after one reset through the next reset, including the latter endpoint. At most one arc contains the divisible phase. In any other arc, all transitions before its final reset are additions because no other reset occurs there. Let $L$ be their count. The starting slope is zero and the input to the final reset has positive slope, so $L\ge1$. The previous argument gives $L\le2$.

Let $c>0$ be the constant value just after the earlier reset. If $Q+pj$ is the index of the final reset, its input is

$$
c+L(Q+p j)+LR-\frac{L(L+1)}2.
$$

The final reset is outside the divisible phase, so its input is also $b(Q+p j)$ with $b$ the constant output. Comparing slopes gives $b=L$; comparing intercepts gives $c+LR=L(L+1)/2$. This is impossible for $c>0$, $R\ge4$ and $L\in\{1,2\}$.

## Closing the cycle

For $p\ge7$, the cycle has at most two divisions. If there are none, it contains three consecutive additions. With one or two divisions, each block of additions has length at most two, and the total length is at most six. Both cases are impossible.

For $p=5$, there must be exactly two divisions. One is a reset outside the divisible phase, and the other is a non-reset division by 5 at the divisible phase. Start just after the reset, with slope zero. If $L$ additions precede the division by 5, the remaining $3-L$ additions precede the reset. Both block lengths are at most two, so $L\in\{1,2\}$. The division turns the slope $5L$ into $L$. The slope entering the reset is therefore $L+5(3-L)$, which is not divisible by 5. This contradicts the reset formula.

For $p=3$, if the cycle has no reset and fewer than one division, it has three consecutive additions. If it has no reset and one division, rotate it to two additions and then a division. The slope $s$ just after the division satisfies $3s=s+6$, so $s=3$. If the first addition tests $Q+3j$ and its input is $a+3j$, comparison of intercepts across the cycle gives $3(a+3)=a+2Q+1+2R$, hence $a=Q+R-4$. The first output $a+Q+R+6j$ is even. At a cycle in which the second tested index is even, the second addition is impossible.

If the period-three cycle has only one division and that division is a reset, start just after it. The two additions produce input slope 6. The reset lies at some phase and has input $b(Q+3j)/e$ with $e$ a divisor of 3, by the same divisibility observation used above. Comparing slopes gives $b/e=2$. The two additions from the constant starting value $b$ produce input $b+2(Q+3j)+2R-3$, contradicting that proportionality. If there are two divisions, one is a reset outside the divisible phase, and the other is division by 3. If the single addition follows the division by 3, that division acts on a constant and the only addition before the reset contradicts the no-special-phase intercept calculation, with the positive starting constant taken just after the division by 3. If the single addition precedes the division by 3, it turns slope zero into 3, the division turns it into 1, and the reset outside the divisible phase would act on a slope not divisible by 3. Finally, a cycle made entirely of divisions would produce $u_{n+3}<u_n$, whereas the phase slope is nonnegative. This completes the proof.

## Further exclusions for odd composite periods

For an arbitrary odd stride $P$, call a phase *non-coprime* when $\gcd(Q,P)>1$. The three-addition argument is unchanged. Every non-reset division lies at a non-coprime phase, because its constant divisor divides both $Q$ and $P$. At a coprime reset the divisor of the two affine functions still gives $e=1$, so its input is a constant multiple of $Q+Pj$.

There are $S=P-\varphi(P)$ non-coprime phases. If there is a reset, divide the cycle into arcs just after one reset through the next reset, including the latter. With exactly one reset, its arc is the entire cycle. Every arc contains a non-coprime phase, by the same intercept contradiction as above. The number of resets is at most $S$, and the number of non-reset divisions is at most $S$. Every division is followed by at most two additions. Thus $P\le6S$. This excludes every odd period with $\varphi(P)>5P/6$, including all powers of any prime at least 7.

All powers of 5 are also excluded. For $P=5^h$ with $h\ge1$, there are four consecutive coprime phases between each pair of successive non-coprime phases. At least one of the four is a reset, since four additions are impossible and other divisions require a non-coprime index. At most one is a reset by the intercept contradiction for two resets with only additions between. Thus there is exactly one reset in each such block, and every non-coprime phase lies strictly between two successive reset phases.

An arc between successive resets must contain a division besides the final reset. Otherwise the earlier intercept contradiction applies, because the final reset is coprime and its input follows only additions from a positive constant. The unique non-coprime phase of that arc must therefore divide by some $d>1$ dividing $P$. Write $L$ for the number of additions before this division and $M$ for the number after it. Both lie in $\{0,1,2\}$. The slope entering the final reset is $LP/d+MP$. Since that reset is coprime, the slope must be a multiple of $P$. Thus $d\mid L$ and, as $d\ge5$, $L=0$. Every arc then has length at most four, but there are $P/5$ arcs and their lengths sum to $P$. This is a contradiction.
