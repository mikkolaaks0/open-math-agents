# Large square factors in the exceptional residue

Let $Q_d(x,y,z)=x^2+y^2+d z^2$. For every prime $p\ge11$ and every positive integer $m\equiv7\pmod8$, the integer $p^2m$ is represented by $Q_{125}$. All three coordinates of any such representation are odd, so it gives three positive powerful summands.

Combined with the residue reduction, this proves that **a least counterexample to A187054 must be squarefree and congruent to 7 modulo 8**. The small-prime calculation below uses integral matrices and the seven remaining numerical witnesses are at most 5831.

## The genus and its measure

Use the integral bilinear lattice $M=(\mathbb Z^3,\operatorname{diag}(1,1,5))$ and its index-five sublattice $L$ given by $z\equiv0\pmod5$. In a basis of $L$ its quadratic form is $Q_{125}$.

First, $M$ has class number one. For any $M'$ in its genus, equip its dual lattice $(M')^\#$ with five times the bilinear form. The resulting $K$ is locally isometric to $\langle5,5,1\rangle$ and has determinant 25. Its discriminant group is $(\mathbb Z/5)^2$ with bilinear form $(u v+u' v')/5\bmod\mathbb Z$ in suitable coordinates. An isotropic line exists because $1^2+2^2=5$. Its inverse image in $K^\#$ is an integral unimodular overlattice $E$ of index five over $K$. Any positive definite integral unimodular lattice of rank three is $\mathbb Z^3$ with the usual dot product. Indeed Minkowski's convex body theorem applied to a ball of radius just under $\sqrt2$ gives a norm-one vector. Its orthogonal complement is integral and unimodular, and the disk of radius just under $\sqrt2$ gives the same conclusion in rank two.

The index-five lattice $K$ corresponds to the plane $K/5E\subset E/5E$. The restriction of the dot product to this plane has rank one because $K$ has local Gram matrix $\operatorname{diag}(5,5,1)$. The plane is therefore the perpendicular plane of an isotropic line. Every isotropic line for the ordinary dot product over $\mathbb F_5$ is a signed permutation of the line spanned by $(0,1,2)$, as the possible squares are $0,1,-1$. These signed permutations are integral isometries of $E$. Hence all $K$ are isometric, and undoing the dualization and rescaling shows the same for all $M'$.

The genus of $L$ is described by the 25 sublattices

$$
L_{a,b}=\{(x,y,z)\in M:z\equiv ax+by\pmod5\},\qquad (a,b)\in\mathbb F_5^2.
$$

To see completeness, any $L'$ in the genus has a canonical overlattice

$$
M'=L'+\tfrac15\{v\in L':B(v,L')\subseteq5\mathbb Z\}.
$$

On the diagonal model this replaces a basis vector of norm 125 by a vector of norm 5, preserving the other two. The construction commutes with localization, so $M'$ is in the genus of $M$, hence isometric to $M$. Its reduction modulo 5 has radical the $z$-axis. Since the bilinear form on $L'$ has rank two modulo 5, its plane in $M'/5M'$ is transverse to that radical and has the asserted equation. Conversely each listed plane yields a lattice in the genus. Away from 5 it equals $M$ locally. At 5 its first two basis vectors $(1,0,a),(0,1,b)$ have Gram matrix congruent to the identity modulo 5. This unit binary summand is isometric to $\langle1,1\rangle$ over $\mathbb Z_5$ by orthogonalization and Hensel's lemma. Its orthogonal complement has norm $125$ times a square unit by the determinant.

Every isometry between these sublattices extends to the canonical overlattice. The automorphisms of $M$ are signed permutations of $x,y$, together with an independent sign change of $z$. This follows by examining the four vectors of norm one. Consequently, isometry classes correspond exactly to the signed-permutation orbits of $(a,b)$. If an orbit has size $s$, its automorphism group has order $16/s$. The normalized mass measure $\pi$, proportional to the reciprocal of the automorphism group order, therefore assigns probability $s/25$ to that class. In particular $\pi(L)=1/25$.

## The neighbor bound

At every odd prime $\ell$, $x^2+y^2$ represents every $\ell$-adic unit. This follows from the finite-field norm map, or the intersection of two subsets of cardinality $(\ell+1)/2$, followed by Hensel lifting. Reflection in a vector of unit norm preserves the local lattice. Composing with the reflection in the first coordinate gives a rotation whose spinor norm is the required unit square class. At 2 the same reflection construction with norm-one first coordinate and the vectors $(0,0,1)$ and $(1,1,1)$ of norms $125$ and $127$ supplies the unit square classes $5$ and $7$ modulo 8. They generate all $2$-adic unit square classes. These statements use the spinor norm of a reflection product, so the factor of 2 in the convention for the quadratic form cancels.

There are no nontrivial spinor characters for this genus. Indeed its local stabilizers include determinant-reversing isometries everywhere and their rotation subgroups have all unit square classes as spinor norms. In the finite ideles any remaining valuations are represented by a positive rational number. These are precisely the hypotheses of Chenevier, Corollary 3.7, with its exceptional set $T$ empty. The quotient is described in (3.2)–(3.4). For an odd prime $p\ne5$, the self-adjoint neighbor operator $T_p$ has constant eigenvalue $p+1$ and operator norm at most $2\sqrt p$ on the orthogonal complement of constants in $L^2(\pi)$. Chenevier's rank-three proof treats each prime outside the bad set and explicitly gives the bound for $p^{-1/2}T_p$. [Chenevier, *Statistics for Kneser p-neighbors*, Corollary 3.7 and §6.6, rank-three Jacquet–Langlands proof, p. 29 of the preprint](https://arxiv.org/pdf/2104.06846) · [Voight, *Kneser's method of neighbors*, §4](https://jvoight.github.io/articles/kneser-033024.pdf)

Consider a union $S$ of classes carrying a vector of norm $m$. Put $\alpha=\pi(L)=1/25$, $\beta=\pi(S)$. Apply Cauchy–Schwarz and the spectral bound to the centered indicator functions of $\{L\}$ and $S$. This gives

$$
\left|\alpha T_p1_S(L)-(p+1)\alpha\beta\right|
\le 2\sqrt p\,\sqrt{\alpha(1-\alpha)\beta(1-\beta)}.
$$

When $\beta=1$, every neighbor belongs to $S$ and $T_p1_S(L)=p+1$. If $16/25\le\beta<1$ and $p\ge53$, then $(p+1)^2>54p=4p(24)(9/16)$. Hence $T_p1_S(L)>0$. There is a $p$-neighbor $J$ of $L$ in a class of $S$. Since $J/(L\cap J)$ has order $p$, every vector $v\in J$ of norm $m$ gives $pv\in L$ of norm $p^2m$.

## At least 16 of the 25 planes

Fix $m\equiv7\pmod8$. The classical regularity of $Q_5$ provides a representation with all coordinates odd. If $25\mid m$, apply the same result to $m/25$ and multiply the equation by 25. This already gives a $Q_{125}$ representation of $m$, and scaling its coordinates works for every $p$. [K. S. Williams, formula (III), p. 532](https://people.math.carleton.ca/~williams/papers/pdf/356.pdf)

For $5\nmid m$, a $Q_5$ representation automatically has $(x,y)\not\equiv(0,0)\pmod5$. For $5\parallel m$, write $m=5h$, so $h\equiv3\pmod8$ and $5\nmid h$. Represent $h=A^2+B^2+C^2$ by Legendre, permuting to make some member of $(A,B)$ a unit modulo 5. Put $x=A+2B$, $y=2A-B$, $z=C$. Then $Q_5(x,y,z)=m$. Changing the sign of $B$ if necessary makes $(x,y)$ nonzero modulo 5. If both sign choices annihilated both coordinates, $A,B$ would both vanish modulo 5.

If $5\mid z$, the vector is in $L$ already. Otherwise put $u=x/z$, $v=y/z$ in $\mathbb F_5$. The vector belongs to each $L_{a,b}$ with $au+bv=1$. Applying all signed permutations of $(a,b)$ gives isometric classes still representing $m$. For every nonzero $(u,v)$ the union of these orbits has size 16 or 24. This is a calculation with 24 nonzero normals and 25 points in $\mathbb F_5^2$, reproduced in the companion script. Thus $\beta\ge16/25$ and the preceding estimate applies.

## The primes from 11 through 47

This range requires no spectral estimate. For each such prime the companion script enumerates integral similarity matrices $A$ with $A^t D A=p^2D$, where $D=\operatorname{diag}(1,1,5)$. Writing the first two columns as $s,t$, one can generate a third column as $(5/p)D^{-1}(s\times t)$ when this is integral. The program checks the whole matrix identity, so completeness of this enumeration is unnecessary. For each nonzero normal $(u,v)$ in $\mathbb F_5^2$ it exhibits a matrix whose third row annihilates $(u,v,1)$ modulo 5. The resulting vector $A(x,y,z)$ has $Q_5$-norm $p^2m$ and belongs to $L$. The respective numbers of available distinct planes for $p=11,13,17,19,23,29,31,37,41,43,47$ are

$$
9,\ 13,\ 13,\ 13,\ 13,\ 21,\ 17,\ 21,\ 25,\ 21,\ 17.
$$

This finishes the representation theorem. Reduction of $Q_{125}$ modulo 8 shows that all its coordinates are odd whenever its value is 7 modulo 8.

## Removing all seven small-cofactor families

The residue reduction isolates the nonsquarefree possibilities for a **least** counterexample as $e p^2$, where $p\ge7$ is prime and $e$ is one of the seven values below. All cases with $p\ge11$ follow from the theorem. The remaining $p=7$ cases have explicit witnesses.

| $e$ | Three positive powerful summands of $49e$ |
|---:|---|
| 7 | $27+27+289$ |
| 15 | $8+243+484$ |
| 23 | $1+1+1125$ |
| 31 | $25+125+1369$ |
| 87 | $4+27+4232$ |
| 111 | $4+27+5408$ |
| 119 | $8+1323+4500$ |

Thus proving the conjecture for all squarefree $n>119$ with $n\equiv7\pmod8$ suffices for the full problem. Moroz proved the sufficiently-large $Q_{125}$ representation theorem on the entire residue class. The argument here gives a prime-square-divisor criterion with the explicit cutoff 11 and no lower bound on the cofactor $m$. We found no explicit complete exception list in Moroz's paper. [Moroz, Theorem 2](https://www.numdam.org/item/AST_1992__209__275_0.pdf)
