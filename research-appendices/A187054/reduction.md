# Three positive powerful summands outside one residue class

Write $P(n)$ for the existence of exactly three positive powerful integers whose sum is $n$. Repeated summands are allowed. A positive integer is powerful when every prime dividing it also divides it to exponent at least two. Consequently, positive squares are powerful and products of powerful numbers are powerful.

**Proposition.** For $n>119$, each of the following conditions implies $P(n)$.

1. $n\not\equiv7\pmod8$.
2. $9\mid n$.
3. $25\mid n$.

In particular, a least counterexample would be squarefree, or it would have the form $e p^2$ with $p\ge7$ prime and $e\in\{7,15,23,31,87,111,119\}$. In either case it is congruent to 7 modulo 8 and is divisible by neither 9 nor 25.

## Passing between an odd number and its double

Let $m>130$ satisfy $m\equiv1\pmod4$. Halter-Koch's Corollary 1(b) says that among positive integers outside residues 0, 4 and 7 modulo 8, the failures of primitive representation by three **positive** squares belong to the ten numbers

$$
1,2,5,10,13,25,37,58,85,130
$$

and at most one additional integer. Both $m$ and $2m$ are eligible, distinct and greater than 130. Therefore one of the two has a representation by three positive squares. Each alternative yields powerful representations for **both** integers. [Halter-Koch, *Acta Arithmetica* 42 (1982), pp. 11, 13](https://doi.org/10.4064/aa-42-1-11-20)

* Suppose $m=x^2+y^2+z^2$ with positive coordinates. Exactly one coordinate, say $x$, is odd, by reduction modulo 4. Then

  $$
  2m=(x+y)^2+(x-y)^2+8(z/2)^2.
  $$

  The first two squares are positive because $x$ and $y$ have opposite parity.

* Suppose $2m=X^2+Y^2+Z^2$ with positive coordinates. As $2m\equiv2\pmod8$, exactly two coordinates $X,Y$ are odd and $Z=4t$ for $t>0$. Then

  $$
  m=((X+Y)/2)^2+((X-Y)/2)^2+8t^2.
  $$

  If $X=Y$, use the three terms $X^2, (2t)^2,(2t)^2$.

## Covering the other nonexceptional residues

For $n\equiv3,6\pmod8$, Legendre's theorem gives a sum of three integer squares. The only unordered residue patterns modulo 8 are $1,1,1$ and $1,1,4$, respectively. Every coordinate is nonzero. [K. S. Williams, classical result (I), p. 532](https://people.math.carleton.ca/~williams/papers/pdf/356.pdf)

For any $m\equiv7\pmod8$, the number $2m\equiv14\pmod{16}$ is a sum of three squares by Legendre. The only pattern of square residues modulo 16 is $1,9,4$, in some order. Choose positive roots $X,Y,Z$ in this order. Then $X\ne Y$, $Z/2$ is a positive integer, and

$$
4m=(X+Y)^2+(X-Y)^2+8(Z/2)^2.
$$

This proves $P(4m)$ for all such $m$, without a lower bound on $m$.

The companion script checks by trial division and triple addition that $P(n)$ holds for each $120\le n\le520$. For $n>520$ outside residue 7, use strong induction. Odd $n\equiv1,5\pmod8$ and singly even $n\equiv2\pmod8$ follow from the paired argument, using $m=n$ or $n/2$. Residues 3 and 6 have already been proved. For $4\mid n$, put $h=n/4>130$. If $h\equiv7\pmod8$, use the displayed identity for $4h$. Otherwise induction gives $P(h)$ and multiplying its three summands by 4 gives $P(n)$. This proves part 1.

## Multiples of 9 and 25 in residue 7

Suppose $n=9m\equiv7\pmod8$. The classical regular form $x^2+y^2+3z^2$ represents every positive integer except $9^k(9l+6)$ for integers $k,l\ge0$. If it represents $m$, the residues of $x^2,y^2,z^2$ modulo 8 are $0,4,1$, up to exchange of $x$ and $y$. Thus $z\ne0$ and at least one of $x,y$ is nonzero. When both are nonzero, $n=(3x)^2+(3y)^2+27z^2$. If one vanishes and $w$ denotes the nonzero one, use $9w^2=w^2+8w^2$. [Ramanujan, formulas (3.3) and (3.31)](https://ramanujan.sirinudi.org/Volumes/published/ram20.pdf)

If $m=9^k(9l+6)=3\cdot9^k t$, then $t=3l+2\equiv2\pmod3$ and $t\equiv5\pmod8$. The same regular form represents $t=a^2+b^2+3c^2$. Its reduction modulo 3 forces $a,b\ne0$. For $c\ne0$, this gives the three positive powerful terms $9^k\cdot 27a^2,9^k\cdot27b^2,9^k\cdot81c^2$ for $n$. When $c=0$, one of $a,b$ is even since $t$ is odd. Writing this coordinate as $2s$, split $27(2s)^2=27s^2+81s^2$ and multiply through by $9^k$. This proves part 2.

Suppose $n=25m\equiv7\pmod8$. Then $m\equiv7\pmod8$. The regular form $x^2+y^2+5z^2$ represents every positive integer outside $4^k(8l+3)$, hence represents $m$. The only admissible square-residue pattern modulo 8 is $1,1,1$, so $n=(5x)^2+(5y)^2+125z^2$ has three positive powerful summands. This proves part 3. [K. S. Williams, result (III), p. 532](https://people.math.carleton.ca/~williams/papers/pdf/356.pdf)

## Shape of a least counterexample

For a least counterexample $N$, the proposition gives $N\equiv7\pmod8$ and $9\nmid N$ and $25\nmid N$. If $N$ is not squarefree, choose a prime $p$ with $p^2\mid N$. Then $p\ge7$. The number $e=N/p^2$ also satisfies $e\equiv7\pmod8$. A representation of $e$ gives one of $N$ by multiplication by $p^2$. Thus $e\le119$ by minimality. The companion script enumerates exactly the seven failures in that residue up to 119. Each is squarefree. The presence of 31 here is specific to the **exactly-three** problem. Here $31=27+4$.

## Relation to previous work

The arena statement is $\forall n>119, P(n)$. Morain's Conjecture 1.2 uses $n>120$. The one endpoint is $120=4+16+100$. Mollin and Walsh proposed a six-exception list for the related **at-most-three** problem. Heath-Brown proved an effective sufficiently-large theorem. Moroz later proved that every sufficiently large integer in residue 7 is represented by $x^2+y^2+125z^2$. The congruence forces all three coordinates to be odd. The threshold 119 remains open. [Morain, Conjecture 1.2](https://www.lix.polytechnique.fr/Labo/Francois.Morain/Introuvables/Morain88.pdf) · [Mollin on the preceding conjecture](https://www.emis.de/journals/HOA/IJMMS/Volume10_1/579462.pdf) · [Moroz, Theorem 2](https://www.numdam.org/item/AST_1992__209__275_0.pdf)

This is a reduction of the exact question. The argument uses published results on positive squares and regular ternary forms. The script verifies the finite base and congruence calculations.
