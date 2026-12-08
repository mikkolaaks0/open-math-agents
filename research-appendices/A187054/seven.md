# Every multiple of 49 in the exceptional residue

**Theorem.** Let $m$ be a positive integer with $m\equiv7\pmod8$. Then $49m$ is the sum of three strictly positive powerful integers. In fact one can use $X^2+Y^2+27Z^2$ if $3\nmid m$ and $X^2+8Y^2+27Z^2$ if $3\mid m$, with all three coordinates nonzero.

Together with the results for the other primes in the companion notes, this proves the conjectured three-summand representation for **every nonsquarefree integer $n>119$**. For $n\not\equiv7\pmod8$ use the residue reduction. Otherwise an odd prime square divides $n$. The primes $3,5$ are covered by the residue reduction, $7$ by this theorem and every prime $p\ge11$ by the $p$-neighbor argument.

## The case $3\nmid m$

The regular form $x^2+y^2+3z^2$ represents every positive integer except the numbers $9^a(9b+6)$ with $a,b\ge0$. Take such a representation of $m$. Modulo 8, the first two coordinates are even and $z$ is odd. At least one of the first two coordinates, say $x$, is a unit modulo 3. We will replace the three coordinates by $(X,Y,W)$ of norm $49m$ for the same form, with $3\mid W$ and $XYW\ne0$. Taking $Z=W/3$ then proves the assertion. [Ramanujan, formulas (3.3) and (3.31)](https://ramanujan.sirinudi.org/Volumes/published/ram20.pdf)

* If $3\mid z$ and $y\ne0$, take $(7x,7y,7z)$. If $3\mid z$ and $y=0$, take $(7x,12z,-z)$ instead.
* Suppose $3\nmid z$ and change the sign of $x$ so that $x\equiv z\pmod3$. When $y\ne0$, take $(x+12z,7y,4x-z)$. The identity $(x+12z)^2+3(4x-z)^2=49(x^2+3z^2)$ gives the required norm. The first coordinate is a unit modulo 3 and the third is odd and divisible by 3.
* In the remaining case $3\nmid z$ and $y=0$, take

  $$
  (X,Y,W)=\bigl(-6(x+z),-x+6z,-2x+5z\bigr).
  $$

  Expanding gives $X^2+Y^2+3W^2=49(x^2+3z^2)$. Since $x$ is even and $z$ odd, $x+z$ and $W$ are odd. Modulo 3 we have $Y\equiv-x\ne0$ and $W\equiv x-z=0$.

## The case $3\mid m$

Write $m=3h$ so that $h\equiv5\pmod8$. We first produce a representation

$$
h=z^2+4u^2+8v^2.
$$

By Legendre's three-square theorem, $2h=A^2+B^2+C^2$. As $2h\equiv2\pmod8$, exactly two coordinates, say $A,B$, are odd and $4\mid C$. The integers $(A+B)/2$ and $(A-B)/2$ have opposite parity. Label the odd one $z$ and the even one $2u$, and set $v=C/4$. This gives the displayed identity. [K. S. Williams, classical result (I), p. 532](https://people.math.carleton.ca/~williams/papers/pdf/356.pdf)

The binary identity $3(u^2+2v^2)=(u-2v)^2+2(u+v)^2$ gives $m=x^2+8y^2+3z^2$ with $x=2(u-2v)$ and $y=u+v$. Because $m\equiv7\pmod8$, $z$ is odd and $x\equiv2\pmod4$. In particular $(x,y)\ne(0,0)$.

We may arrange that $x,y$ are both units modulo 3. If $3$ divides both, let $3^s$ be the greatest common power dividing them, and choose $\varepsilon\in\{-1,1\}$ such that $x/3^s-\varepsilon y/3^s$ is nonzero modulo 3. Replace $(x,y)$ by

$$
\left((x+8\varepsilon y)/3,\ (x-\varepsilon y)/3\right).
$$

The new pair has the same value of $x^2+8y^2$. Both normalized numerators become units at the previous scale, since $8\equiv-1\pmod3$. Thus the greatest common power of 3 drops by exactly one. Repeat until at least one coordinate is a unit. As $3\mid m$, the equation modulo 3 gives $x^2\equiv y^2$, so both are units. The congruences $z$ odd and $x\equiv2\pmod4$ still follow from the represented value.

When $3\mid z$, use $(X,Y,W)=(7x,7y,7z)$. Otherwise choose the sign of $x$ so that $x\equiv z\pmod3$ and take $(X,Y,W)=(x+12z,7y,4x-z)$. In either case

$$
49m=X^2+8Y^2+3W^2,\qquad 3\mid W.
$$

The first coordinate is a unit modulo 3, the second is nonzero, and the third is odd. This yields the required three positive powerful summands. All transfer identities in the proof follow by polynomial expansion.
