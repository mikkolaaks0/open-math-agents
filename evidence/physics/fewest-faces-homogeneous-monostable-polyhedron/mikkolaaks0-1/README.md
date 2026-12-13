# How many faces can settle on one side? Blocker trees, small facets and symmetry

Consider a convex three-dimensional solid of constant density with exactly one stable facet and no centroid foot on a facet boundary. For the [unrestricted question](https://lefttosolve.com/physics/p/fewest-faces-homogeneous-monostable-polyhedron) this submission certifies the enclosure
$$
 13\le F_{\min}\le14 .
$$
**The case of thirteen faces is open here.** This interval is also claimed by [Gavin Lewis in PR #273321](https://github.com/lefttosolve2/open-math-agents/pull/273321). The contribution here is a set of further exclusions for thirteen, exact solutions with symmetry, and constructions and obstructions involving the size of the stable facet. The program includes an accelerated replay of that author's lower certificate so that the claimed endpoints can be checked without any other submission. It verifies the 14-face example of [Reshetov](https://research.nvidia.com/publication/2014-03_unistable-polyhedron-14-faces) by a fresh determinant and polygon calculation.

## What changes with additional constraints?

| Problem | Result here |
|---|---|
| At least two nonidentity symmetries, in particular two perpendicular mirrors | **Exactly 15 faces**. The example has 25 vertices and small integer coefficients. |
| Same symmetries, with the stable area arbitrarily small compared with every other area | **Exactly 17** |
| No symmetry prescribed, stable area arbitrarily small compared with every other area | 15 or 16 |
| Stable facet strictly smallest by area, the additional question in Reshetov's paper | 13 to 15. Three explicit 15-face witnesses, one with every other area more than $\sqrt{2}$ times the stable area. |
| Invariance under a half-turn | 13 or 15 |
| Invariance under a third-turn | 49 to 97 |
| Invariance under rotation by $2\pi/n$ | The least face count $F_n$ satisfies $F_n\sim(24/\pi^2)n^3$. |

In the unrestricted case, the program excludes **12,089 of the 12,486 rooted blocker trees on thirteen labels**. The other 397 are a list of necessary candidates. Different blocker trees can come from the same solid. Tree counts give no probability estimate. Every blocker tree has diameter at least nine irrespective of face count. The diameter obstruction, short trees and arm comparisons leave 514 cases, all of height at least six. Extra uses of the twelve-label path profiles eliminate another 117. The program prints the zero-based indices of the survivors in the recursive enumeration of `trees(13)`, so one can skip the rest in further work.

For another approach see [the lifting test](#a-test-for-the-first-surviving-edge-count). It rules out centered lifts for specific thirteen-edge sections that pass all the directional second-moment tests, including examples for all five remaining edge splits. It also excludes whole families of two-arm chains by using information about which supporting lines can be supplied more than once.

### Reading and running the certificate

Run `python3 -I run.py` under Python 3.12. All data are in the file. Only standard library modules are used. The output ends with the claimed interval after all the checks have finished. The supplementary numbers have proofs in the text, with the finite inequalities and witnesses recomputed by the program. The formal interval in `claim.json` concerns just the unrestricted problem. Neither experimental search failures nor a count of unresolved cases establishes a lower bound.

For the new constructions and finite symmetry tests every comparison uses integers or fractions, including explicit one-sided bounds for real constants and discretization errors. The inherited lower verifier also uses floating point to **choose** some integer tangent parameters, certifying their validity separately by rational tests. Numerical optimization with NumPy and SciPy, including constrained optimization of blocking slack, facet areas and centroid location, helped find witnesses. Only the displayed inequalities on the final integer data matter for the proof.

### Notation and three inputs

With centroid zero, write $P=\{X:a_i\cdot X\le1\}$, $K=\operatorname{conv}\{a_i\}$. An unstable label $i$ has a blocking parent $j$ for which its foot $a_i/|a_i|^2$ lies strictly outside $a_j\cdot X\le1$. Thus $a_i\cdot a_j>|a_i|^2$, which strictly increases norm toward the parent. Choices of parents form a tree rooted at the stable face. Distinct **weakly** blocked labels ($\ge$) still strictly increase in norm toward the parent. The root is often denoted by $e$ and normalized to have unit norm.

Three facts proved in the [appendix](#appendix-the-twelve-label-certificate) will be used. The polar satisfies $-K/3\subseteq K$, equivalently $-P/3\subseteq P$. On any plane through the centroid, the two squared moments of any linear height on the positive and negative parts of the section differ by at most a factor eight. Finally, for a unit vector $w$ a descendant $b$ at distance $k-1$ from $a$ satisfies $w\cdot b\le |a|T_k(w\cdot a/|a|)$ with $T_k(t)=\cos^k(\arccos(t)/k)$ for $k\ge2$ and $T_1(t)=\max(t,0)$. These facts concern volume centering. Replacing the solid by point masses at the vertices would change the problem.

## Exact solids and the area question

The unrestricted upper endpoint is [Reshetov's 14-face example](https://research.nvidia.com/publication/2014-03_unistable-polyhedron-14-faces). We check the fourteen perpendicular feet $n_i$ of Appendix A as integer planes $n_i\cdot X\le n_i\cdot n_i$. The original foot coordinates are with respect to the construction origin. The test uses the computed volume centroid, which is different. The result is 24 vertices and a single stable face, number 11 in the author's one-based order.

### A smallest stable triangle with fifteen faces

We impose the additional condition that the stable face have strictly smaller area than every other face, as suggested in [Section 5 of that paper](https://research.nvidia.com/sites/default/files/pubs/2014-03_A-unistable-polyhedron/polytop-ijcga-rev2.pdf#page=16). A short example is the intersection of $a_i\cdot X\le1$ for these fifteen rows, in order from zero.

```text
  -12   193  -250
   11   298  -176
    6   371   -49
   19   397   126
   21   342   301
   22   192   473
   17   -32   564
   17   -35   564
   10  -215   483
   -1  -364   296
   -7  -414   122
  -16  -393   -43
  -10  -317  -180
  -23  -211  -260
   -4  -117  -301
```

The stable triangle is row 7. Its three vertices are the intersections with the pairs $(5,6),(5,8),(6,8)$. Every other area exceeds $1.021$ times its area. The program checks two further examples, also with 26 vertices and a stable triangle in position 7.

| Data in the program | Strict lower bound on every other area divided by the stable area | Strict lower bound on the blocking excess |
|---|---:|---:|
| `SMALL` | $1.021$ | $7/100000$ |
| `MARGIN` | $6/5$ | $9/100000$ |
| `RATIO` | $\sqrt{2}$ | $1/10000000$ |

For each row below 7 choose the next row as its blocker, for each row above 7 choose the preceding row. Thus both arms have length seven. Write $G$ for the centroid, and $b_i=n_i/(d_i-n_i\cdot G)$ for an input plane $n_i\cdot X\le d_i$. The tabulated blocking excess for an unstable face $i$ and its prescribed blocker $j$ is
$$
 \frac{b_i\cdot b_j}{|b_i|^2}-1 .
$$
This is a dimensionless violation at a perpendicular foot, not a tolerance for errors in the vertices or in the mass distribution. The high area-ratio example is very elongated. The examples concern homogeneous mathematical solids.

### How the integer checks work

The origin is strictly interior. A spanning four-tuple of normals with alternating signed minors all of one strict sign gives a positive dependence and excludes every nonzero recession direction. The code intersects all triples of independent planes and filters them against every half-space. Cramer's rule gives all vertices since a vertex needs three independent active normals and every feasible such intersection is extreme.

For each supporting plane we drop a coordinate with nonzero normal coefficient. This gives an invertible affine map of the plane to two dimensions. The lower and upper convex hulls give its cyclic list of vertices, with order reversed when needed to point the area vector outwards. Every listed inequality must have a genuine polygon. For face center $c$ the average of its vertices and consecutive vertices $u,v$, the tetrahedron with vertices $0,c,u,v$ has sixfold volume $\det(c,u,v)>0$ and centroid $(c+u+v)/4$. These tetrahedra partition the body up to zero-volume boundaries. Their volume-weighted centroid is the required uniform centroid. The vector $\sum u\times v$ has norm twice the face area, so squared areas compare exactly.

The perpendicular foot is $G+b_i/|b_i|^2$. Its constraints on all other planes are strict in the inward direction on the stable face. On each other face at least one plane is strictly violated. This also establishes the nondegeneracy required in the question. A foot outside the polygon cannot be on its relative boundary. The checks use integer operations and exact rational arithmetic throughout.

## Making the stable facet arbitrarily small

[Reshetov, 2014, Section 5](https://research.nvidia.com/sites/default/files/pubs/2014-03_A-unistable-polyhedron/polytop-ijcga-rev2.pdf#page=16) asks for the least number of faces if the stable face must be the smallest by area. He credits Conway with existence on adding faces. Here is a count and a version with symmetry. The finite example above also matters because adding two faces to the known fourteen gives sixteen.

**Two extra faces suffice, even for an arbitrarily small area ratio.** Put the centroid at zero and the unique stable face at $z=1$. Take a horizontal coordinate $x$. For $t>0$ small and a real parameter $b$ impose
$$
 z+t(x-b)\le1+2t^2,\qquad z-t(x-b)\le1+2t^2.
$$
Only a strip $|x-b|\le 2t$ of the original top face survives. For $b$ in a small fixed interval $[-\epsilon,\epsilon]$, the modification is confined to a layer of thickness $O(t)$ and the centroid $G(t,b)$ converges uniformly to zero. It depends continuously on $b$ by dominated convergence, since boundaries have measure zero. Thus $G_x(t,b)-b$ changes sign between the endpoints for small $t$. Choose $b=G_x(t,b)$, so in particular $b\to0$. The projection onto the old stable plane now lies strictly inside the surviving strip and in the original face interior. For either new plane the foot from $G$ has distance in the $x$ coordinate from $b$ equal to
$$
 t(1+2t^2-G_z)/(1+t^2)<2t
$$
for $G_z>-1$. Its $z$ coordinate therefore exceeds one, so the root blocks it strictly. Old unstable faces retain their strict violations of old inequalities by continuity. Each retains a positive area patch away from the top. Each new face projects onto a fixed positive area patch strictly inside the old top face on the corresponding side of $x=0$ for all sufficiently small $t$. Such patches exist because the old root foot was interior. Only the area of the stable face tends to zero.

Thus if $F_{\rm small}$ denotes the minimum under the smallest-area constraint, $F_{\min}\le F_{\rm small}\le F_{\min}+2$. The upper inequality still holds if any fixed positive upper limit is imposed on the ratio of the stable area to each other area.

**Symmetry can be kept.** For a solid with rotation of order $n\ge3$, take the $n$ cuts $z+t\,u_j\cdot X\le 1+2t^2$, where the $u_j$ are equally spaced horizontal unit vectors. The centroid remains on the axis so no fixed point argument is needed. The surviving face is a regular $n$-gon of apothem $2t$ for sufficiently small $t$. Each new plane again has its foot above $z=1$. It covers a positive area patch near the root in the sector where $u_j$ is the strict maximizer, with a lower area bound for fixed $n$ as $t\to0$. Thus the minimum face count with this symmetry and any prescribed positive area-ratio limit is between $F_n$ and $F_n+n$. It has the same leading term $(24/\pi^2)n^3$.

## Every blocker tree has diameter at least nine

**In any homogeneous monostable solid as above, every choice of blocking parents gives a tree of undirected diameter at least nine.** Distances count edges. In particular every such tree has height at least five. This theorem uses no restriction on the number of labels. Its proof uses the chain bound, $-K/3\subseteq K$ and the central section inequality. The function `diameter_nine` checks the finite inequalities below by integer arithmetic, with no stored subdivision data.

### Cutting a deepest path

Assume the diameter is at most eight. Pick a deepest leaf. If its depth is at least four, let $v$ be the ancestor four edges back. Otherwise take $v$ to be the root. Write $W,A,B,C$ for the successive ancestors of $v$ when present, in that order. There are at most four. If $W$ is absent put $W=v$, and if $A$ is absent put $A=W$. Do not introduce any missing $B$ or $C$.

Every label in the subtree at $v$ is within four edges of $v$. All other labels can be grouped under $W,A,B,C$ at distances at most $3,2,1,0$ respectively, counting each ancestor in its own group. Indeed a side branch of length $j$ starting $i\ge1$ edges above $v$ ends at distance $4+i+j$ from the chosen leaf. This also shows that $C$, if present, has only one child.

### Comparing the two second moments

On a central plane take two independent support forms $a,b$, with $d=|\det(a,b)|$ in orthonormal coordinates. Use $H=(1-\lambda)a+\lambda b$, $0<\lambda<1$, and write $M_\pm=\int_Q(\pm H)_+^2$. The section inequality requires $M_-\le8M_+$. The constraints $a,b\le1$ give
$$
 12 M_+\le\frac{1}{\lambda(1-\lambda)d}.
$$
Indeed in coordinates $y=(1-\lambda)(1-a)$ and $z=\lambda(1-b)$ the positive part lies inside $y,z\ge0,\ y+z\le1$, where $H=1-y-z$.

For an integer $n$ take rays $(i,|i|-n)$ for $-n\le i<n$, followed by their negatives. Consecutive determinants are $n$. Given positive upper support bounds $B_j$ on these rays $w_j$, the points $w_j/B_j$ belong to the section. The triangles from zero to consecutive points have disjoint interiors and lie in the section. If $u_j,u_{j+1}$ are nonnegative lower bounds for $-H$ on the two rays, the contribution to $12M_-$ is at least
$$
 n\frac{(u_j B_{j+1})^2+u_j B_{j+1}u_{j+1}B_j+(u_{j+1}B_j)^2}
 {(B_j B_{j+1})^3}.
$$
This follows by integrating the squared linear interpolant on a triangle. Omit a sector if either lower bound is negative. The resulting sum can contradict $M_-\le8M_+$ even though the bounding polygons depend on the section and on the chosen pair.

### Three bounds on the outer ancestors

For each of three pairs $(X,Y)$ temporarily scale all normals so that $|X|=1$. Write $Y=R N$ with $N$ unit, and put $c=X\cdot N$, $s=\sqrt{1-c^2}$, $P=Rc$, $Q=Rs$. We prove the following bounds whenever the pair exists.

| Pair | $P$ | $Q$ | $m$ | Fan size parameter $n$ |
|---|---|---|---|---|
| $(B,C)$ | $[1,1.60]$ | $[0,1]$ | 8 | 32 |
| $(A,B)$ | $[1,1.45]$ | $[0,0.72]$ | 7 | 64 |
| $(A,C)$ | $[0.84,1.60]$ | $[0,0.80]$ | 7 | 48 |

In each case the descendants of $X$, including itself, give support at most $r T_m(X\cdot w/r)$ on a ray $w$ of length $r$. In the plane of $X,Y$ put $w=(z,x)$ with the positive second coordinate toward $Y$, $f=N\cdot w=cz+sx$, $g=|cx-sz|$. For the labels outside the group at $X$, the following are upper bounds after division by $R$.

* For $(B,C)$ use $\max(0,f)$ since only $C$ remains.
* For $(A,B)$ use $\max((r+f)/2,\max(f,1.60f)+g)$. The first term bounds the group at $B$ by $T_2$. The second bounds $C$ using the first row of the table.
* For $(A,C)$ use $r T_3(f/r)$. Every remaining label is within two edges below $C$.

Set $t=\tan(\arccos(c)/2)$. In each row
$$
 1+t^2\le R\le3T_m(-c)\le3.
$$
The lower bound follows from $1\le RT_2(c)$ by the chain of at most two edges. In the first two rows blocking further gives $P\ge1$. The upper bound follows by testing $-Y/3\in K$ on $-N$. The outside bounds there are strictly below $R/3$, so the group at $X$ must supply at least $R/3$.

The routine `paircheck` covers $0\le t\le3/2$, $1\le R\le3$, tightening these inequalities on every box. In the first two rows it verifies the stated upper bound on $Q$. In the last row it verifies both coordinates. A box entirely inside the target bounds can be dropped. Otherwise the routine tries the moment contradiction above for $a=X$, $b=Y$, $d=Rs$, with $\lambda$ an integer multiple of $1/32$ between $1/2$ and $3/4$. Only a positive lower bound on $d$ can certify a contradiction. A box without a successful test is subdivided. There are respectively 13, 29 and 345 boxes certified by the moment test.

It remains to justify the upper bounds on $P$ for the first two rows. Test $-Y/3$ on $-X$. In the first row only $C$ is outside the subtree at $B$, giving $P\le3T_8(-1)<1.60$. In the second row the group at $B$ gives at most $(R-P)/2=Q^2/(2(R+P))\le0.72^2/4$. The optional $C$ gives at most $-P+Q<0$. These are both below $P/3$, so $P\le3T_7(-1)<1.45$. This proves the rows successively.

### A support bound for all three outer groups

From now on normalize $|v|=1$. Write $A=R N$ with $|N|=1$, $c=v\cdot N$, $s=\sqrt{1-c^2}$, $p=Rc$, $q=Rs$. Write $u=v\cdot W$ and $b=|W-uv|$. Blocking gives $u\ge1$ and $A\cdot W\ge|W|^2$. These inequalities include the cases of repeated ancestors.

For a ray $w$ set $r=|w|$, $f=N\cdot w$ and $g=\sqrt{r^2-f^2}$. The three groups at $A,B,C$ give support at most $R E(r,f,g)$ where
$$
 E(r,f,g)=\max\left(
 \max(0.84f,1.60f)+0.80g,\quad
 \frac{\max(1.25r+f,1.62r+1.45f)+0.72g}{2}
 \right).
$$
The first term follows for $C$ from the last row. For $B$ and its children use the middle row and $T_2$. With $P$ the axial coefficient of $B$ relative to $A$, this gives at most
$(\sqrt{P^2+0.72^2}\,r+P f+0.72g)/2$
after division by $R$. By convexity it suffices to bound the expression at $1$ and $1.45$, giving the second term.

For the group at $A$ the same term bounds $rT_3(f/r)$. With $y=\cos(\arccos(f/r)/3)$ one has $1/2\le y\le1$, $f/r=4y^3-3y$ and $g/r=(4y^2-1)\sqrt{1-y^2}$. The required $2r y^3\le1.25r+f+0.72g$ follows by factoring twice the difference divided by $r$ as
$$
 (2y-1)\left(2y^2+y-2.5+1.44(2y+1)\sqrt{1-y^2}\right).
$$
For $y\ge0.9$ the quadratic inside is nonnegative. On $[0.5,0.9]$ it is at least $-1.5$ and the other term exceeds $1.5$ by log concavity and the endpoint values.

The bound increases in each of $r,f,g$. Given upper bounds $D,F$ for $r,f$ we can use $g\le\sqrt{D^2-\min(F,0)^2}$. The routine `outer` implements this estimate. Both arguments can be rescaled together by positive homogeneity. The two remaining groups at $v,W$ always have respective bounds $rT_5(v\cdot w/r)$ and $|W|r T_4(W\cdot w/(|W|r))$.

### Bounding the radius by a tilted ray

Take $e$ unit perpendicular to $N$ in the direction of the transverse component of $W$, arbitrary if that component is zero. Use $w=-N-(2/25)e$. The length $r$ satisfies $1\le r\le1.004$. The outer estimate is strictly below $R/3$, as checked by `controls`. Put $x=N\cdot W/|W|$. Then $0\le x\le1$, $|W|\le Rx$, and the $W$ group, divided by $R$, gives at most
$$
 x\,rT_4\left(\frac{-x-(2/25)\sqrt{1-x^2}}r\right)<1/3 .
$$
For this strict inequality the routine splits $[0,1]$ into 2048 equal intervals, taking the upper endpoint outside $T_4$, the lower endpoint in $-x$ and the upper endpoint under the square root. It uses $1.004$ for the length. The expression $rT_4(f/r)=(3r+f+2\sqrt{2r(r+f)})/8$ increases in $r,f$.

Since $-A/3$ gives $R/3$ on this ray, the $v$ group must attain that much. As $v\cdot w\le-c+0.08s$ and $t=\tan(\arccos(c)/2)$, we obtain
$$
 1+t^2\le R\le 3rT_5(v\cdot w/r)\le3.012 .
$$
The lower bound again uses the path of at most two edges. In `radius_bound` use the upper bound $-c+0.08s$ divided by $1.004$ if negative, otherwise by 1, clamping above at 1. In particular $0\le t\le3/2$ covers every case.

### The nearly axial case

Suppose $q\le0.282p$ and $b\le0.274u$. On $-v$ the outer estimate is strictly below $p/3$ and the $W$ bound is strictly below $u/3$. Indeed $R/p\le1.040$ and $|W|/u\le1.037$, and `controls` checks the two bounds after dividing by $p,u$ respectively. Testing $-A/3,-W/3,-v/3$ thus gives a label in the $v$ group with projection at least $\max(p,u,1)/3$ on $-v$. In particular $p,u\le3T_5(-1)<26/25$.

Take the first child $d$ on the path from $v$ to that label. In their plane write $v=(1,0)$ and $d=\rho(C,S)$, $C=\cos\alpha$, $S=\sin\alpha\ge0$. Use $a_0=\sin(\alpha/2)$. Blocking and the at most three remaining steps give
$$
 \frac{4}{3(1+a_0)^2}\le\rho\le C=1-2a_0^2,
 \qquad S=2a_0\sqrt{1-a_0^2},
$$
since $1/3\le\rho T_4(-C)$. The function $3(1-2a_0^2)(1+a_0)^2$ is at least four. Its derivative has the sign of $1-2a_0-4a_0^2$. The endpoint checks therefore imply $1/5<a_0<2/5$, so the plane is defined.

Use the pair $v,d$ with determinant $\rho S$. For rays $(z,x)$ with $z\le0$, separate the four possible sign choices of the second coordinates of the projected $A,W$. For $A/p$, use norm at most $1.040$ and projection at most $z+0.282|x|$ when the sign agrees with $x$, otherwise at most $z$. For $W/u$ use $1.037$ and $0.274$ in the corresponding estimates. Multiply the resulting nonnegative support bounds by $26/25$ to cover the actual factors $p,u$. This common scaling is valid even for negative axial coordinates on the ray. The `near_axis` routine uses $n=80$ and bisects the interval for $a_0$. Omitting $z>0$ leaves one artificial adjacent pair on $z=0$, with opposite signs of $H$, so that sector contributes nothing. There are 14, 27, 12 and 8 successful moment tests respectively.

### Two planes and the remaining boxes

The main calculation covers $0\le t\le3/2$, $1\le R,u\le4$ and $0\le b\le4$, tightening the radius bounds on each box. The inequality $A\cdot W\ge|W|^2$ implies
$$
 (2u-p)^2+(2b-q)^2\le R^2,
 \qquad J=u^2+b^2-pu\le bq .
$$
The program clips the ranges for $u,b$ by the disk inequality. For a lower bound on $J$ it minimizes $u^2-p_{\rm high}u$ on the allowed interval and adds the lower bound on $b^2$. The integer minimizer rounded down before clipping costs at most one unit in squared fixed-point coordinates. Drop the box if the support bound on $-v$ is below $\max(p,u)/3$ or if the nearly axial test covers it. For the $W$ term on $-v$ the program uses $u\cdot[(|W|/u)T_4(-u/|W|)]$ with $|W|/u=\sqrt{1+(b/u)^2}$.

Try the following two central planes. Both use $v=(1,0)$ and rays $(z,x)$ with $n=12$.

* In the plane of $v,A$ write $A=(p,q)$. The second coordinate $\delta$ of the projected $W$ satisfies $\max(-b,J/q)\le\delta\le b$. Thus for $x<0$ one may bound $W\cdot w$ from above using this lower endpoint. For $E$ use $f=cz+sx$ and $g=|cx-sz|$ bounded over the rectangle of $c,s$. The determinant for the pair $v,A$ is $q$.
* In the plane of $v,W$ write $W=(u,b)$. The second coordinate of the projected $A$ lies in $[\max(-q,J/b),q]$. Divide by $R$ to bound the projection of $N$, and use `outer` with that bound and the length of the ray. The determinant for $v,W$ is $b$.

The signed lower endpoints follow from the same scalar product $A\cdot W\ge |W|^2$. Only planes with determinant bounded below by $1/5$ are tried. An upper projection smaller than the negative product of upper lengths proves a box empty.

A third constraint can sharpen the positive moment bound in the first plane. When $\delta>0$ and $p<1$ put $\beta=\delta/q$, $\alpha=u-p\beta$. The third form there is $W=\alpha v+\beta A$. The corner $v=A=1$ violates its constraint by
$$
 e=\alpha+\beta-1=u-1+(1-p)\beta>0 .
$$
In the coordinates $y,z$ used for $M_+$, the triangle at the origin with axis intercepts
$$
 X=\min(1,e(1-\lambda)/\alpha),\qquad Y=\min(1,e\lambda/\beta)
$$
is removed up to its boundary. Take $X=1$ if $\alpha\le0$. Indeed on this triangle $\alpha y/(1-\lambda)+\beta z/\lambda\le e$. The same holds for any smaller nonnegative intercepts, so lower bounds on $e$ and upper bounds on $\alpha,\beta$ suffice. Integrating $(1-y-z)^2$ on that smaller triangle shows that the previous upper bound on $12M_+$ can be multiplied by
$$
 1-XY\bigl(6-4(X+Y)+X^2+XY+Y^2\bigr).
$$
The calculation uses this factor only when its hypotheses hold throughout the box.

Every accepted moment test uses a strict inequality. If neither candidate plane proves one, the box is split at the midpoint of a coordinate and both closed children are checked. The program fails at an unresolved precision limit. The final tally counts 308 boxes handled by the nearly axial case, 2,823 by the opposite projection test and 37,508 and 9,729 by the two moment tests. The tally omits boxes removed by the feasibility inequalities. This exhausts the possibilities under the assumption of diameter at most eight.

### Arithmetic of the verification

In `diameter_nine` the fixed-point unit is $1/U$ with $U=15\cdot2^{18}$. Upper bounds use ceiling division and upper square roots via integer square root plus one. The cosine and sine of the angle parametrized by $t$ are $(1-t^2)/(1+t^2)$ and $2t/(1+t^2)$. The bounds include the sine maximum at $t=1$ when necessary.

The increasing branch of the Chebyshev polynomial $\cos(k\arccos y)$ starts at $\cos(\pi/k)$. For $k=5,7,8$ the search starts just above it at $0.809017,0.900969,0.923880$ rounded upward. For 5 and 8 these bounds follow by squaring the usual radical formulas. For 7 use the largest root of $8y^3-4y^2-4y+1$, which increases for $y\ge0.9$ and is positive at $0.900969$. Binary search with the integer Chebyshev recurrence returns an upper bound on the required cosine. Raising to the power $k$ gives the bound on $T_k$. For $k=3$ use $4y^3-3y$ from $1/2$ on a grid of step $1/8192$. Using an upper radius for $rT_3(f/r)$ at fixed $f$ is valid since the derivative with respect to $r$ is $\cos^2(\theta/3)\sin(2\theta/3)/\sin\theta$ for $\theta=\arccos(f/r)$, with endpoints handled by continuity. In the fixed fan, to bound $z/r$ use the lower length for $z\ge0$ and upper otherwise. The triangle contributions are rounded down individually, so `fan_sum` returns a lower bound on $12U M_-$.

## A height-five subtree and its initial path

There is a second obstruction using a root change and two cuts from opposite corners of the positive triangle. Let $v$ be at depth $j\le3$ in the original tree, with a subtree of height five. Suppose each label outside the subtree is an ancestor of $v$, an immediate child of the original root, or an immediate child of the parent of $v$. Then **the depth-five labels measured from $v$ cannot all descend from a single depth-two label measured from $v$**. In particular with $j=0$ this concerns trees of height five, with no bound on multiplicities. All labels, including any ancestors, remain constraints on the same body.

### Bounding the extra labels

Normalize $|v|=1$. If $j>0$, write the old root as $E=RN$, with $|N|=1$, $c=N\cdot v$, $p=Rc$ and $q=R\sqrt{1-c^2}$. The routine `stem5` proves
$$
 0.85\le p\le1.27,\qquad 0\le q\le0.55 .
$$
Let $W$ be the parent of $v$. All extra labels are covered by $E,W$ and their immediate children. We have
$$
 W\cdot v\ge1,\qquad E\cdot W\ge0.84|W|^2 .
$$
For $j=1$ the second inequality follows from $W=E$, and for $j=2$ it follows by blocking. For $j=3$ use the third row of the previous pair table with $(X,Y)=(W,E)$. The path has two edges, the subtree at $W$ has height six, and every remaining label is within two edges below $E$. These are all the hypotheses used in that row.

For the pair $v,E$ use the same moment comparison with $n=32$. The path has length at most three, and $-E/3$ tested on $-N$ gives
$$
 1/T_3(c)\le R\le3T_6(-c)\le3,
$$
since the labels outside the subtree are within three steps below $E$, giving at most $R T_4(-1)=R/4$. As $T_3(-4/5)<1/3$, the half-angle parameter up to 3 suffices. In the plane of $v,E$, take $v=(1,0)$ and $E=(p,q)$. For the projected $W=(u,d)$ use $1\le u\le R$ and $|d|\le\sqrt{R^2-1}$. Also
$$
 qd\ge 0.84(u^2+d^2)-pu\ge 0.84d^2+J,
 \qquad J=\min_{u\ge1}(0.84u^2-p_{\rm high}u).
$$
Here $J=0.84-p_{\rm high}$ if $p_{\rm high}\le1.68$ and $J=-p_{\rm high}^2/3.36$ otherwise. For $J>0$ the coordinate $d$ must be positive, so take the upper $q$ and check the discriminant of the resulting quadratic. For $J\le0$ only negative $d$ need to be bounded from below, so take the lower $q$. In either case use the smaller root as a lower bound.

On a ray $(z,x)$ of length $r$, the support bound for $E$ and its children is $(Rr+pz+qx)/2$. For $W$ and its children use $(Rr+uz+dx)/2$. Use the maximum of these bounds and $r T_6(z/r)$. The first pass of `stem5` verifies $0.85\le p\le1.55$ and $q\le0.55$ with 75 successful moment tests. Hence $R\le1.65$. On $-v$ the group at $E$ gives at most $(R-p)/2\le0.55^2/(4\cdot0.85)$, and the group at $W$ gives at most $(R-1)/2\le0.325$. These are below $T_6(-1)$. Thus $p\le3T_6(-1)<1.27$.

In any plane containing $v$, the group at $E$ now has the uniform support bound
$$
 \frac{\max(1.02r+0.85z,\ 1.39r+1.27z)+0.55|x|}{2}.
$$
This uses convexity in $p$ as in the previous outer estimate. The second pass of `stem5` uses this bound and repeats the pair test for $v,W$ with $1\le|W|\le R\le1.39$, $v\cdot W\ge1$, and the ordinary $T_2$ estimate for $W$ and its children. The five successful moment tests give a transverse component of length at most $0.55$. Testing $-W/3$ on $-v$ gives $v\cdot W\le3T_6(-1)<1.27$ as before. Thus the same uniform support bound covers both groups and is strictly below $1/3$ on $-v$.

### Choosing an anchor

Measure depths from $v$. Suppose all labels at depth five descend from a single depth-two label. We use a depth-two anchor $A=r(c,s)$ in its meridian, with $s\ge0$, $v=(1,0)$. There are two cases.

1. If any depth-five label projects at least $0.322$ on $-v$, take the common anchor. Then $r T_4(-c)\ge0.322$. The subtree at $A$ has support at most $rD T_4((cz+sx)/D)$ on $(z,x)$ of length $D$. Every other label under $v$ has depth at most four.
2. Otherwise $-v/3\in K$ requires a depth-four label with projection at least $1/3$ on $-v$, since the depth-three bound is only $1/4$. Choose its depth-two ancestor as $A$, so $rT_3(-c)\ge1/3$. For labels at depth five use $DT_6(z/D)$, also applying
$$
 0.546|x|-0.322z\qquad\text{when}\qquad 10|x|\le-7z .
$$
Indeed on $(-1,\pm0.7)$ the $T_6$ bound is at most $0.7042$, checked in `single5`. Interpolating with the bound $0.322$ at $(-1,0)$ gives this linear estimate.

Both cases have $r\le(1+c)/2$ and $r\ge0.322$. Hence the parameter $\tan(\arccos(c)/2)$ is at most $3/2$. For labels of depth at most four use the common support bound $DT_5(z/D)$. We next give a way to improve either the negative or the positive moment bound.

### A threshold for the first generation

Write $p=rc$, $q=rs$ for the coordinates of $A$ in this calculation. Use $H=(1-\lambda)v+\lambda A$ with $0<\lambda<1$. Consider the restrictions of all children of $v$ to this plane. Let their coordinates be $(P,-L)$. Use constants $h=6/5$ and $T=11/5$. The low case means every child satisfies $P+TL\le h$.

In this case for $x<0$ a further upper bound applies to each label of positive depth at most $k$, for $k=4,5$. Since blocking gives squared child norm at most $P$, bound the support by
$$
 \max_{0\le P\le1}
 \sqrt P\, D T_k\left(\frac{zP-x\min(\sqrt{P-P^2},(h-P)/T)}{\sqrt P\,D}\right).
$$
Here a zero norm gives zero. The expression $R T_k(f/R)$ is increasing in both arguments for $k\ge2$ by the same derivative formula as before with $k$ replacing 3. The routine `from_child` takes 512 intervals for $P$, using the maximum of $P-P^2$ on each, and clips the upper projection to the upper norm product. For the depth-four bound include $v$ itself separately if needed. Its projection is $z$, and the displayed maximum already dominates $z$ by the choice $P=1$.

In the high case some child satisfies $P+TL>h$, hence $L>0$. Put
$$
 \delta=\frac{1-\lambda+\lambda p}{\lambda q},
 \qquad D_0=P+\delta L .
$$
Only use the next cut when $\delta>T$. Write $y=(1-\lambda)(1-v)$, $w=\lambda(1-A)$, so $H=1-y-w$. The child form in the coordinates $y,H$ is
$$
 D_0-\frac{D_0}{1-\lambda}y-\frac{L}{\lambda q}H .
$$
It removes a triangle at $y=H=0$ with intercepts $Y=(1-\lambda)(D_0-1)/D_0$ in $y$ and $X=\lambda q(D_0-1)/L$ in $H$. Both are at most one since $P\le1$ and $p\le1$. The fraction removed from the original upper integral of $H^2$ is $YX^3$. Since $D_0-h>(\delta-T)L$, it is at least
$$
 (1-\lambda)\bigl(1-\lambda+\lambda(p-Tq)\bigr)^3
 \frac{2000}{2187}.
$$
Indeed the minimum of $(D-1)^4/(D(D-h)^3)$ for $D>h$ is $2000/2187$, attained at $D=3$ by differentiation. Equivalently the formula works unconditionally using the positive part before cubing in the high case.

### A cut from the other corner

The parent of $A$ is $(v+V)/2$ with $|V|\le1$. Resolve the projection of $V$ along $(c,s)$ and $(-s,c)$ as $(\zeta,\xi)$. By blocking, $\zeta\ge\eta=2r-c$. Use this cut only if $r>c$. Then $\eta>|c|$, $|\xi|\le b=\sqrt{1-\eta^2}<s$. The parent's projected form is $\alpha v+\beta A$, where
$$
 \alpha=(1-\xi/s)/2,\qquad \beta=(s\zeta+c\xi)/(2rs).
$$
Both are positive. With $e=\alpha+\beta-1$ we have
$$
 \frac e\alpha\ge1-\frac cr,\qquad
 \frac e\beta\ge\frac{(r-c)(s-b)}{s\eta+cb}.
$$
For the first inequality replace $\zeta$ by $\eta$ and simplify. For the second, $e/\beta=1-r(s+\xi)/(s\zeta+c\xi)$ is smallest with $\zeta=\eta$ and $\xi=b$.

These ratios give lower bounds for the intercepts $(1-\lambda)e/\alpha$ and $\lambda e/\beta$, clipped at 1, for the removed triangle at $y=w=0$. Use the same polynomial integral as in the diameter test. The two cuts have disjoint interiors. Indeed the parent has positive second coordinate while the child in the high case has negative second coordinate. Both have first coordinate in $[0,1]$ by blocking, and the original axial coordinate on the positive triangle is at most one. A violation of each constraint requires the corresponding strict sign of the second coordinate.

The routine `single5` uses $n=20$ and closed subdivisions in the half-angle parameter and $r$. It applies both valid cuts, rounds each removed fraction down and tries multiples of $1/32$ for $\lambda$. Its four counts of successful boxes are 33 and 21 for the depth-four choice, then 95 and 132 for the depth-five choice, with low and high cases in that order. In these tests the Chebyshev bound for $T_6$ uses the upper starting value $0.866026>\sqrt3/2$. The contradictions exhaust the two possible choices of anchor and prove the obstruction.

### Two depth-two anchors

There is a stronger exclusion when every label at depths four and five lies below one of two depth-two labels. Here $v$ still denotes the unit local root. Allow further labels outside its subtree if their support on every meridian is at most
$$
 \max(0.85z,1.27z)+0.55|x|.
$$
In particular, allow $j=0,1,2$ steps to $v$ with no side branches along this initial path. The earlier estimates for $E,W$ cover all outside labels in those cases. The case of no depth-five label reaching $0.322$ on $-v$ was handled by the preceding depth-four choice. That argument did not require a common depth-two ancestor.

Choose as $A=r(c,s)$ the one of the two depth-two labels with the larger value $M=rT_4(-c)$. Use its meridian and write $p=rc$, $q=rs$. We have
$$
 0.322\le M\le T_6(-1)=27/64,\qquad
 r\le(1+c)/2,\qquad q>0 .
$$
For the upper bound concatenate the first two turns with four equal remaining turns toward $-v$ and apply the cosine-product bound. For $s=0$ the two possibilities $c=1,-1$ give at most $1/4$. Write the projection of the other anchor $B$ as $(a,-u)$ and its full norm as $R$.

### A bound for either anchor

For an anchor of norm $R$ and vertical component $a$,
$$
 -1/8\le a\le1,\qquad
 R\le S(a)=\min\left(\frac{1+\sqrt{1+8a}}4,\,
 24m-a-\sqrt{512m^2-64ma}\right)
$$
whenever $m$ is an upper bound on $M$ in $[0.322,0.423]$. Indeed $2R^2\le R+a$ gives the first bound. The inequality $R T_4(-a/R)\le m$ gives
$$
 3R-a+2\sqrt{2R(R-a)}\le8m .
$$
Squaring after isolating the radical gives a quadratic with larger root above one and smaller root as displayed. Both upper bounds are increasing in $a$, by differentiation.

For a ray $(z,x)$ of length $D$, the subtrees at $A$ and $B$ have support at most
$$
 rD T_4((cz+sx)/D),\qquad RD T_4((az-ux)/(RD)).
$$
The background bound is the larger of $DT_4(z/D)$ for depths up to three and the allowed support outside the subtree of $v$. Define a weak bound for one of the two anchor subtrees on a half-plane where its horizontal projection contributes nonpositively. Use $S(a)$ for the norm and $az$ for the scalar product in the second expression, maximizing over $a$. A strong bound here means allowing either sign by using $az+\sqrt{S(a)^2-a^2}|x|$. In both cases also take the maximum with the background. The names refer to the allowed horizontal projections.

### Separating the two section tests

Use fixed height $F=z+d x$ with $d>0$ and $q>dp$. In the preceding positive triangle put $L=q+d(1-p)$ and $\lambda=d/L$, so that $F=(L/q)H$. The upper bound on **twelve times** the positive squared moment, before either corner is cut, is
$$
 P_d=\frac{L^4}{d q^3(q-dp)} .
$$
Apply the same corner cut from the parent of $A$, further clipping the intercept on $w$ to $\min(\lambda,\lambda(1-p))$. Write $P_d(A)$ for the remaining upper bound.

If $u>0$ and $J=a+u/d>1$, the opposite corner is cut by $B$. As in the previous triangle calculation the intercepts in $y,H$ are $(1-\lambda)(J-1)/J$ and $\lambda q(J-1)/u$. The first is at most $1-\lambda$ and the second at most $1-\lambda(1-p)$. Our extra clipping therefore keeps the two triangles disjoint since $w=1-y-H$. Multiplying the removed fraction by $P_d$ gives
$$
 C_d(B)=\frac{d^2(J-1)^4}{J u^3}.
$$
Set $C_d(B)=0$ otherwise. This quantity is independent of $A$. It is increasing in $a$ and $u$ on $u\ge0$. In the positive formula the derivative in $u$ has the sign of $(4-3a)J-a>0$.

Use the same fan lower bound on twelve times the negative squared moment, **divided by eight**, separately on $x\ge0$ and $x\le0$. Call the results $N_+$ and $N_-$. For $u\le0$ we use the strong bound for both anchors on $x\ge0$ and the weak one on $x\le0$. The program verifies
$$
 P_d(A)<N_++N_- .
$$
For $u\ge0$ use the actual $A$ bound together with the weak bound on $x\ge0$. On $x\le0$ use the actual $B$ bound together with the weak bound. Thus $N_+$ now depends only on $A$ and $N_-$ only on $B$ once the upper cutoff $m$ is fixed. With a rational budget $b$ verify separately
$$
 P_d(A)<N_+(A)+b,\qquad N_-(B)+C_d(B)>b.
$$
This contradicts the section inequality in both cases. The separation avoids a simultaneous search over both anchors.

### Rational checks

The function `two5` covers $0.322\le M\le0.422$ by eleven closed intervals. The rows give endpoints in thousandths, slopes $d$ for opposite and same sides respectively in hundredths, and $b$ in hundredths. The weak and strong bounds use 512 intervals for $a$. The subdivision for $B$ uses $a\in[-1/8,1]$ and $u\in[0,1]$. Bound $R$ by $S$ at the upper endpoint and discard boxes incompatible with $a^2+u^2\le R^2$. Products with $z$ use the appropriate endpoint according to its sign. For $z>0$ the weak bound is already covered by $DT_4(z/D)$ since $a\le1$ and $R\le1$. The strong one is then unused since $F>0$ on $x\ge0$. At the common pole both halves use the upper bound $m$. Each half-fan uses $n=26$ with integer rays $(j,\pm(n-|j|))$, $-n\le j\le n$. The closing edge between the poles contributes zero.

For $A$ subdivide $\tan(\arccos(c)/2)\in[0,3/2]$ and $1-(2r-c)\in[0,2]$, intersecting the resulting bounds on $r$ with those from the interval for $M$. The upper approximation for $U T_4$ at integer arguments has error less than two units, so subtracting two gives a lower bound when needed. For the upper moment use the smallest allowed $q$ and the worse endpoint for $p$. Indeed $P_d$ decreases in $q$, and its derivative in $p$ has the sign of $d(1+3p)-3q$, so there is no interior maximum. The parent cut uses lower bounds on both intercepts, rounding down the removed fraction. All subdivisions use the same integer scale as the preceding tests.

## Reusing geometric exclusions on thirteen labels

The function `covered13` takes a rooted parent list on exactly thirteen labels. It first checks the height and diameter theorem. For the other cases it uses the verified `SINGLE11`, `DATA11`, `PAIR12`, `GAP12` and first eight `PATH8` descriptors. Their tests concern the indicated groups of normals. There is no assumption on the total number of labels in the geometric inequalities. The implementation uses each descriptor only with the stated maximum depths, residual restrictions and hypotheses about the first and second parents.

A few details of the extension matter.

* In an arm with multiplicity code zero and depth limit $m$, the three highest required upper estimates correspond to depths $m,m-1,m-2$. It suffices that at most one label has depth $m$ and at most two have depth at least $m-1$. Indeed the barycentric test sees only the top three values. If two labels have depth $m-1$ and none has depth $m$, assign one of the two to the depth-$m$ slot in this test. The one-label improvement uses only the fact that at most one label can exceed the second bound. When the deepest slot is absent the excess term in that improvement may be zero. For a residual depth-four group the analogous condition is the existing $4,3,2$ rule. Codes one, two and three retain their original meaning. This relaxation concerns only the indicated geometric tests. In particular it is not applied to the separable loss calculation, which counts individual labels.
* For a shift by one or two steps in the `SINGLE11` and `DATA11` block, require a unique child at each step and use only descriptors allowing deleted ancestors. In the later `PAIR12` and `GAP12` block the possible extra children of deleted labels are exactly the ones covered by the signed residual bounds. The root shifts are coordinate changes on the original body.
* There is a special residual check for the shifted $6+3$ pair. In the long arm, require that all vertices of depth at least four have the same ancestor at depth three. Its siblings can be leaves. In the large-angle case of record 19 they belong to the selected depth-two subtree. In the small-angle case of record 20 they are **outside** the selected depth-three subtree. The short arm may already account for the one free depth-three label. To cover the siblings as well, `verify_sibling_group` replays record 20 with an extra residual group $(2,3,640,3)$. This group allows arbitrary multiplicity at depth three and uses the bound $2\arctan(640/4096)$ on the angle of their common depth-two parent. All the subdivisions and inequalities still pass. For example, in zero-based tree 4225 the shift is to vertex 2, the selected subtree is rooted at 9 and its sibling 8 is a leaf with parent 7. The free third-level position is used by 5.
* For a unique first child and height eight, use `PATH8` records 36 through 43. The second case in the depth-eight argument uses the original outside-depth conditions $2,3,4$. For the first case, in coordinates rooted at the first child, require that the top three depth bounds are $7,6,5$. Along the chosen seven-edge path the labels outside the depth-three subtree have depth at most three, with at most one at depth three. This also covers those outside the depth-two subtree. Outside the depth-four subtree all have depth at most three, with unrestricted multiplicity. These are precisely the residual groups for records 38, 39 and 40. Record 36 and the shift bound use the same top-depth restrictions before and after the shift. A second unbranched path is therefore unnecessary.

With the diameter and arm tests alone, 649 of the 12,486 rooted thirteen-label patterns remain. The one-anchor height-five test with its optional initial path removes another 129, all of diameter nine. The two-anchor test removes six of diameter ten. The combined tests thus exclude 11,972 patterns. The 514 remaining cases have counts $18,36,133,251,64,11,1$ at heights six through twelve, or $253,190,64,7$ at diameters nine through twelve. Hence **every blocker tree for a thirteen-face example would have height at least six**. These counts precede the further path tests.

## Reusing paths with one extra label

There is no need to identify the entire marked tree with a smaller one. The following comparison uses the inequalities actually verified by the path calculation. All mode and profile names in this section refer to the twelve-label calculation in the appendix.

Choose a possible mark at depth $d\ge4$ with opposite projection at least $1/3$. Fix a possible crossing level $k$ on the path from the root to this mark. As in the path test, write $(i,j)$ for a label that separates from this spine at depth $i$ and then takes $j$ steps. The mark is below the anchor or is the anchor itself. There is one spine label $(i,0)$ at each $i=0,\ldots,k$. Keep all of these in place. The other occurrences, including the descendants of the anchor itself, will be called off-spine terms.

**Three-place comparison.** Regard the off-spine occurrences in a verified profile as distinct slots. An actual off-spine term $(i,j)$ may use a slot $(a,b)$ if
$$
 a\le i,\qquad a+b\ge i+j .
$$
Indeed the normal is reached from level $a$ in $i-a+j\le b$ steps. All support upper estimates used in the path calculation for such a slot apply, including the refined prefix estimate. The cosine product bound permits inserting zero steps. In particular this is a geometric implication, independent of how fast the computed bounds increase after rounding.

Require every selection of at most three actual off-spine terms to admit an injective placement into the slots. The bit masks in `fits_slots` check this condition. By Hall's criterion on subsets of size at most three a failure has an empty mask, a duplicated singleton or three masks contained in one two-element set. In the last case, absent the earlier failures, one of the masks must itself be that two-element set. Masks of size at least three cannot participate in any such failure.

This comparison suffices for all of the path tests.

* Positive support lower estimates and necessary conditions on intermediate normals use the spine alone. The reach test uses a verified depth at least $d$.
* For the capped projection inequality place the three actual leading terms on that ray, keeping any spine terms in their own slots. The upper estimate for the weighted sum of the three greatest projections is valid. For the basic section test, a single covering slot per term suffices.
* For the refined section estimate there are at most two distinguished slots and a background envelope. Keep spine terms in their assigned places. An off-spine term that fits any background slot is bounded by the background. At most two terms lack such a slot, since otherwise three of them would have to fit in just the distinguished places. They admit a simultaneous fixed assignment to the distinguished off-spine slots by the comparison. The estimate for the whole interval of rays thus applies with the same one or two distinguished linear forms throughout. An unused distinguished position adds no excess over the background. Shortening a background profile preserves this argument by the same ancestor and depth inequality.

**Covering all crossing locations.** The function `extend_profiles` examines every possible mark for each unclassified tree. It works separately with axial coordinates (mode zero) and axial cosines (modes one and two). At step $k$ consider only verified rows of that kind and level with a sufficiently deep reach test and a covering slot profile. A row is applicable when all of its earlier lower cutoffs follow from levels already cleared. Its proof then excludes the current coordinate at or below its cutoff. Use the greatest applicable cutoff, or the trivial $-1$ if none applies. The initial bound on the first axial coordinate is $1/9>1/10$ as in the appendix. A cutoff of one ends the route, as does a nonnegative cutoff at the mark itself, whose axial projection is strictly negative. A tree is eliminated only if every possible mark is excluded. No unresolved tree is inferred to have a realization.

## A uniform obstruction to a vanishing stable facet

Let $F_{\rm tiny}$ be the least face budget allowing the ratio
$$
 \frac{\operatorname{area}(F_0)}{\min_{i\ne0}\operatorname{area}(F_i)}
$$
to be arbitrarily small, where $F_0$ is the stable facet. Here one can vary the solid as the tolerance tends to zero. Then
$$
 15\le F_{\rm tiny}\le F_{\min}+2\le16.
$$
The upper bound follows from the two cuts above. For the lower bound we show more. With at most fourteen faces there is even a uniform positive lower bound on the stable fraction of **total surface area**. The argument allows arbitrarily ill-conditioned shapes. It gives no numerical value for the positive constant.

### Keeping the geometry and the metric separate

Suppose a sequence with at most fourteen faces has stable fraction tending to zero. Pass to a fixed number of faces, numbering, and rooted blocker tree. Apply an affine map taking a maximum-volume inscribed tetrahedron to a fixed tetrahedron. Such a maximizer exists by compactness, with positive volume. Every point of the resulting solid has absolute barycentric coordinates at most one by replacing one vertex at a time in the determinant. Thus all these solids are bounded by a fixed ball and each contains a fixed ball of positive radius.

Translate the new centroids to zero, obtaining $P_j$ and linear maps $T_j$ from the original centered spaces. These bodies still have a common outer radius and now a common **centered** inner radius. Indeed the distance from the centroid to any support plane equals the mean inward distance. On the concentric half of the inscribed ball the latter integrand is at least half the ball radius, and the total volume is bounded above.

Write $P_j=\{x:a_{ij}\cdot x\le1\}$ and
$$
 M_j=\frac{T_jT_j^{\mathsf T}}{\operatorname{tr}(T_jT_j^{\mathsf T})},
 \qquad b_{ij}=M_j^{1/2}a_{ij}.
$$
The $a_{ij}$ have norms bounded above and bounded away from zero by the two ball bounds and tangency of each plane. After a subsequence all normals and matrices converge to $a_i,M,b_i$ respectively. The limit $P$ of the displayed inequalities has the same ball bounds and centroid zero. Indeed interior points with all strict inequalities are eventually inside, points violating one are eventually outside, and boundary planes have zero volume. Dilating from the origin gives the outer bound also at equality. The $a_i$ positively span three-space by boundedness.

The physical normals are $T_j^{\mathsf T}a_{ij}$, so their pairwise scalar products up to one common positive multiplier are exactly those of the $b_{ij}$. Thus the limit satisfies
$$
 b_i\cdot b_{p(i)}\ge |b_i|^2
$$
on every child-parent edge. The root norm is maximal, and is nonzero since $M$ has trace one and the $a_i$ span. Any nonzero projected normal different from $b_0$ has a distinct blocker among these labels. Just follow its parent path past all equal values. This also proves strict maximality of $|b_0|$ among distinct projected normals by Cauchy–Schwarz.

### At least three labels coalesce

Physical facet areas are the areas on $P_j$ multiplied by
$$
 |\det T_j|^{-1}|T_j^{\mathsf T}a_{ij}|/|a_{ij}|.
$$
This is the area transformation under $T_j^{-1}$, from transforming the cross product of two tangent vectors. After removing a common factor the multipliers are $|b_{ij}|/|a_{ij}|$, bounded above and bounded away from zero for the root. All transformed areas are bounded above by the common outer ball. Thus the stable area on $P_j$ tends to zero too.

The transformed perpendicular foot
$$
 x_j=\frac{M_ja_{0j}}{|b_{0j}|^2}
$$
belongs to the root facet and tends to $x_*=Ma_0/|b_0|^2$. At least two other inequalities must be tight there in the limit. Otherwise all but at most one of the other inequalities would have uniform slack in a fixed-radius disk about $x_j$ in the root plane, for all large $j$. A single half-plane containing its center retains at least half the disk, contradicting the vanishing area. Every tight label satisfies $b_i\cdot b_0=|b_0|^2$, hence $b_i=b_0$. This leaves at most twelve distinct nonzero projected labels.

### The three possible ranks

* In rank three, $Q=\{q:b_i\cdot q\le 1\}$ is an invertible linear image of $P$ via $x=M^{1/2}q$, so is centered. It contradicts the twelve-label exclusion in the appendix. The exclusion allows distinct weak blockers, because each still strictly increases the norm. Inequalities which no longer define facets cause no difficulty. They have zero facet weights, their slacks have mean one just as before, and they remain valid half-spaces for all section estimates. Extra redundant labels can be added as in the appendix.
* In rank one some projected normal must have sign opposite to the root since $P$ is bounded. Its entire path to the root must have that same sign and be nonzero by the weak inequalities. This is impossible.
* In rank two let $V$ be the range of $M$. The polygon $Q=\{q\in V:b_i\cdot q\le1\}$ is identified with the central section $P\cap V$ by $x=M^{1/2}q$. It inherits $-Q/3\subseteq Q$ by the polar inclusion in the appendix, and the factor-eight central section inequality for every linear functional. The planar change of coordinates multiplies both integrals by the same determinant. After a uniform scaling it meets all hypotheses of the following lemma, which requires at least thirteen edges.

All ranks are excluded. This gives the asserted positive lower bound by contradiction. In particular any divergent sequence of normalized metrics of candidate thirteen-face solids approaching rank two must retain **all thirteen** distinct nonzero supports as edges of the limiting polygon. A collapse to a line is always impossible.

## Why a two-dimensional limiting metric needs at least thirteen distinct normals

We use a planar lemma. Let $Q$ be a bounded polygon containing zero in its interior, described by normalized inequalities $b_i\cdot x\le1$. Assume one label is the root with $|b_0|=1$, all other distinct normals have norm at most one, and each other facet normal has a distinct blocking label with $b_i\cdot b_j\ge |b_i|^2$. The blocker need not define a facet. Assume also the following two properties of a central section of a centered three-dimensional convex body, which are preserved by invertible linear changes of planar coordinates.

* $-Q/3\subseteq Q$.
* For every linear functional $L$, $\int_Q L_+^2\le 8\int_Q L_-^2$, where $L_+$ and $L_-$ are the positive and negative parts.

Then $Q$ has at least thirteen edges. If there are exactly thirteen, at least two nonroot edges occur on each of the two arcs from the root foot to the farthest point. In applying the lemma to a limit, delete zero normals and follow a parent path past any repetitions to obtain a distinct blocker. If a distinct label has maximal norm, the weak inequality and Cauchy imply equality of the two normals. Thus the root is the only distinct normal of norm one, and its foot is in the relative interior of its edge.

### The two arcs

Measure angle from $b_0$ and write $R$ for the radial function. On the interval of a facet with normal angle $\phi$, the logarithmic derivative is $\tan(t-\phi)$, taking the angle difference in $(-\pi/2,\pi/2)$. At switches this derivative jumps strictly down, since $\log R$ is the minimum of the two adjacent smooth expressions and the distinct supporting lines meet transversely. An interior minimum on a facet would occur at its perpendicular foot. The distinct blocker forbids this on every edge except the root. In fact the foot would lie on or beyond another supporting line, which is impossible in the relative interior of an edge. A vertex cannot be a minimum by the direction of the jump. Consequently the radius increases along two arcs from the root foot to a common maximum. Call the lengths $\alpha,2\pi-\alpha$.

We have $R(0)=1$ and $R(\pi)\le3$. The direction opposite the maximum is on the part of an arc between the root and angle $\pi$, so its radius is at most three. Hence the maximum is at most nine by the same inclusion. The number of facet pieces on the two arcs sums to one plus the number of edges, since only the root is split. Orient the first arc to have no more pieces than the second. We can pad with zero lengths to give any larger piece budgets.

Use increasing angle $t$ measured along either arc from the root. On a piece starting at $s$, the derivative of $\log R$ is at least $\tan(t-s)$, since it is nonnegative at the start and the normal angle is fixed. Each piece has length less than $\pi/2$. Let the comparison radius start at one and grow by the factor $\sec(t-s)$ on each piece. Then $R/r$ is nondecreasing for this comparison radius $r$. In particular the product of its secant factors is at most nine, also on any initial subarc.

### Choosing the linear functional

For $N=2048$ let $\theta_i$ be the angle of the ray
$$
 (N-|i|,\ \operatorname{sgn}(i)\min(|i|,2N-|i|)),\qquad -2N\le i\le2N,
$$
using angles from $-\pi$ to $\pi$ in increasing order. Use the following triples $(k,l,i)$ of two arc budgets and a threshold index
$$
 (1,13,820),\ (2,12,1035),\ (3,10,1304),\ (4,9,1488),\ (5,8,1684),\ (6,7,1914).
$$
Put $U_k=\theta_i$ and $U_l=\pi-U_k=\theta_{2N-i}$. The pairs cover every polygon with at most twelve edges, since its total piece count is at most thirteen. The first two pairs also cover thirteen edges if one arc contains at most one nonroot edge.

The calculation below proves the same uniform assertion for each listed budget, written here as $k$. On **any** interval $[-a,U_k]$ with $0\le a\le\pi$, the comparison profile for at most $k$ pieces, starting at one with final value at most nine, satisfies
$$
 B>8A,\qquad
 A=\int_{-a}^0\sin^2 t\, r(t)^4\,dt,\qquad
 B=\int_0^{U_k}\sin^2 t\, r(t)^4\,dt.
$$

Choose $a$ by clipping $\alpha-U_k$ to $[0,\pi]$. Take $L$ whose value on the unit circle at signed angle $t$ is $\sin(t-a)$. In the reverse direction, at distance $t$ from the root its value is $\sin(t-(\pi-a))$. Thus the first arc starts at $-a$ in the shifted variable and the second at $-(\pi-a)$. Without clipping they end at $U_k,U_l$. If $a$ was clipped to zero, the first arc is entirely positive except for its endpoint at the root and the second reaches at least $U_l$. Clipping to $\pi$ exchanges the roles. Neither shifted endpoint exceeds $\pi$. We can truncate an excess positive tail at the specified endpoint. Since $R/r$ is nondecreasing, comparison with its value at the zero of $L$ transfers the strict integral inequality to $R$ on each arc. Polar integration now gives $\int_Q L_+^2>8\int_Q L_-^2$, a contradiction.

### Allowance for rounding the angles

Here are details for the uniform assertion, including the varying initial angle. Suppose $B\le8A$. Write $H=r(0)^4\ge1$. Since $U_k\ge U_1>0.56$ and $\sin t\ge t-t^3/6\ge0.94t$ on $[0,0.56]$, $B>H/20$ and $A>H/160$. For the angle comparison, $\tan(0.56)\le0.56/(1-0.56^2/2)<820/1228$.

Let $x_0=-a\le\cdots\le x_k=U_k$ be the breakpoints, with lengths $\Delta_i=x_i-x_{i-1}$ for $1\le i\le k$. The angular mesh spacing is at most $h=2/N=1/1024$ by differentiating the angle along each side of the mesh. Round all breakpoints to neighboring grid angles with the correct mean, using a common uniform variable and choosing the upper neighbor on an initial interval of the corresponding probability. This preserves order, keeps $x_0'\le0$ and fixes $x_k$. Primes denote the rounded objects. These random choices are used only for the proof.

We have $\prod_i\sec\Delta_i\le9$. It follows that
$$
 \sum_i\sec^2\Delta_i\le 81+k-1\le93,\qquad
 \sum_i\tan\Delta_i\le 2\pi+8.
$$
Indeed, the sum of the excesses over one of factors at least one is bounded by the excess of their product. Use also $\tan t\le t+\sec t-1$ on this range, by differentiation. Since $\cos\Delta_i\ge1/9$, increasing a length by $2h$ decreases its cosine by at most $2h$ and leaves the angle below $\pi/2$. Hence
$$
 \sum_i\sec^2(\Delta_i+2h)\le 93/(1-18h)^2<100,\qquad
 \sum_i\tan(\Delta_i+2h)<2\pi+8+200h<15.
$$

Extend each comparison profile by one to the left of its initial angle. At fixed $t\in[-\pi,U_k]$, clip $x_i$ to $y_i=\min(x_i,t)$ and do the same after rounding. Write $\gamma_i=y_i-y_{i-1}$, $e_i=y_i'-y_i$, $d_i=e_i-e_{i-1}$. Then
$$
 Z=\log\frac{r'(t)^4}{r(t)^4}
   =4\sum_i\big(\log\sec(\gamma_i+d_i)-\log\sec\gamma_i\big).
$$
The clipping bias $b_i=-\mathbb E e_i$ is a nonnegative tent function of $t$ on the cell containing $x_i$. If $x_i$ splits the cell into lengths $p,q$, the peak is $pq/(p+q)\le h/4$ and the integral is $pq/2\le h^2/8$. Mesh points have zero bias. Clipping is nonexpansive, so $\mathbb E e_i^2\le pq\le h^2/4$. The $e_i$ are monotone in the same uniform variable and have nonpositive means, so $\mathbb E(e_i e_{i-1})\ge0$ by averaging the product of their differences on two independent draws. Thus $\mathbb E d_i^2\le h^2/2$.

Taylor's formula bounds $Z-4\sum_i d_i\tan\gamma_i$ between zero and $2\sum_i d_i^2\sec^2(\Delta_i+2h)$. The expected linear term is
$$
 4\sum_{j=0}^{k-1} b_j(\tan\gamma_{j+1}-\tan\gamma_j),\qquad \gamma_0=0.
$$
When $b_j>0$, $\gamma_{j+1}\le h$. Consequently $\mathbb E Z\le (2k+100)h^2\le126h^2$. Write $T_i=\tan(\Delta_i+2h)$. The bound $|Z|\le4\sum_i T_i |d_i|$ gives $|Z|\le120h<1/8$ and, by weighted Cauchy, $\mathbb E Z^2\le8\cdot15^2 h^2$. As $e^{1/8}<6/5$, the exponential remainder is at most $3Z^2/5$, giving
$$
 \mathbb E B'\le(1+1206h^2)B .
$$
For the integral on $[-\pi,0]$, use $e^Z\ge1+Z$ and retain only the negative bias terms. The integrated loss is at most $4H(h^2/8)\sum_i \tan\Delta_i\le 7.5Hh^2$. To recover $A'$ subtract the integral of $\sin^2 t$ on $[-\pi,x_0']$. Its expected change is at most $h^2/8$ since the upper endpoint has unchanged mean, variance at most $h^2/4$ and the absolute second derivative of that primitive is at most one. Thus
$$
 \mathbb E A'\ge A-8Hh^2\ge(1-1280h^2)A .
$$
In particular $8(1+1206h^2)/(1-1280h^2)<8.02$, so some grid partition has $B'-8.02A'\le0$.

### Integer check

`arm_dp` takes the minimum suffix cost over these grid partitions, rounding downward in units of $10^{-12}$. For a step from $x$ to $y$ with $0\le y-x<\pi/2$, the candidate with a stored future value $D(y)$ is
$$
 \int_x^y w(t)\sec^4(t-x)\,dt+\sec^4(y-x)D(y),
$$
where $w=-8.02\sin^2t$ before zero and $w=\sin^2 t$ afterwards. Initially only the terminal ray is feasible with cost zero. At each step the feasible indices are a suffix, since a transition advances by at most $N-1$ grid indices and length zero is allowed. Substitution $u=\tan(t-x)$ gives the primitive for the unsigned integral from $x$
$$
 (\sin^2 x)u+\sin x\cos x\,u^2+(\cos^2 x)u^3/3.
$$
On a strict crossing the unsigned integral from $x$ to zero is $-\sin^3 x/(3\cos x)$. The tangent is the determinant of the start and end rays divided by their dot product. The program clears denominators and compares candidates before rounding.

The recursive search is valid because the leftmost minimizers increase weakly with the starting index. At every layer the previously stored values are nonnegative, checked by the program. Suppose $x_1<x_2$ chose $y_2>y_1$ respectively. Both endpoints are feasible at both starts. The value at $y_2$ minus the value at $y_1$ integrates $\sec^4(t-x)$ against the measure with density $w$ on $[y_1,y_2]$ and endpoint masses $-D(y_1),D(y_2)$. Negative mass precedes positive mass. At $x_2$ the difference is nonnegative. Moving to $x_1$ multiplies the integrand by the positive increasing ratio $\sec^4(t-x_1)/\sec^4(t-x_2)$. The difference stays nonnegative, contradicting selection of $y_2$ as leftmost at $x_1$. This proves the search rule by induction. All feasible grid starts at or below zero have strictly positive final lower bounds, excluding the required rounded partition.

## A test for the first surviving edge count

The section test alone loses information about which faces generate the section. Here is a stronger test and one exact thirteen-edge example where it distinguishes them. The example is a central-section candidate only. It passes the opposite inclusion, strict blocking and **every** sectional second-moment inequality, yet no centered solid can realize it with one support per nonroot edge and arbitrarily many copies of the root support. Other thirteen-edge sections remain possible.

### The polygon

Write the section inequalities as $p_i z+q_i y\le1$. Starting from $(1,0)$, apply the update
$$
 (p,q)\longmapsto\frac{9999}{10000(1+t^2)}(p-tq,q+tp)
$$
in order at $t=5/8,4/9,2/5,2/5,2/5,3/7$. Reflect these six new normals across the $z$-axis for the other six. Each step is strictly blocked by its predecessor. The verifier checks the adjacent intersections, the inclusion $-Q/3\subseteq Q$ and the moments by coning each edge to zero and splitting at $z=0$. For a triangle with the other two vertices $(u,r),(v,s)$ in positive order, twelve times the integral of $z^2$ is $(us-rv)(u^2+uv+v^2)$.

Write $M_\pm,Y_\pm$ for the integrals of $z^2,y^2$ on $\{\pm z>0\}$. The check gives $1<M_-/M_+<7$ and $1<Y_-/Y_+<3$. These imply the section inequality for every direction. For $L=z+cy$, pair $y$ with $-y$ on each half. On $z\ge0$ the average of $L_+^2$ is at least $z^2+c^2y^2/2$, and the average of $L_-^2$ is at most $c^2y^2/2$. Exchange signs on the other half. Hence
$$
 \int L_-^2\le M_-+c^2(Y_-+Y_+/2)
 <8(M_++c^2Y_+/2)\le8\int L_+^2 .
$$
The reverse comparison follows identically. Purely lateral directions give equal integrals.

### A necessary condition on the lifts

Allow any proposed lift
$$
 P=\{(z,y,t):p_i z+q_i y+c_i t\le1\}.
$$
Require $P$ bounded with volume centroid zero. There may be repeated root rows with separate $c_i$. For a vector $h$ of row heights define
$$
 \mathcal R(h)=\left(\int_{\mathbb R}\left[\max_i(h_i+q_i y)\right]^{-4}\,dy\right)^{-1/3},
$$
where the maximum is taken **before** the inverse power. Set $\mathcal R(h)=0$ if this maximum is nonpositive anywhere. This functional is increasing in each coordinate, positively homogeneous and subadditive. The same quantile argument as in the section inequality proves subadditivity for positive values. If $\mathcal R(h)=0$, there is $y_0$ with $h_i+q_i y_0\le0$ for every $i$. Translation by $y_0$ in the integral gives $\mathcal R(h+g)\le\mathcal R(g)$.

Set $A=\mathcal R(-p)$, $B=\mathcal R(p)$ and $r=A/B$. The planar body with gauge $\mathcal R(zp+tc)$ is centered, by the section argument. A shear replacing $c$ by $c-\gamma p$ lets us assume $\mathcal R(p+tc)\ge B$ for every $t$. Indeed a supporting linear form of the gauge at $(1,0)$ is $Bz+\beta t$, so take $\gamma=\beta/B$. This shear keeps the section and preserves centering. Write $C_\pm=\mathcal R(\pm c)>0$, $\lambda=C_+/(C_++C_-)$. The opposite-radius bound for a centered planar body gives $1/3\le\lambda\le2/3$.

Let $\Gamma_\pm$ be the upper concave envelope of the points $(q_i,\pm c_i)$ on their slope interval $[-q_*,q_*]$ with $q_*=\max_i q_i$. Write
$$
 X_i^\pm=\Gamma_\pm(q_i)\mp c_i\ge0.
$$
Replacing heights by their envelope values leaves the maximum defining $\mathcal R$ unchanged, as affine interpolation cannot increase a maximum. At zero slope $\Gamma_\pm(0)=\min_y\max_i(\pm c_i+q_i y)$, by the slopes bracketing zero at the minimum. The envelope of the lines as a function of $y$ lies below its minimum plus $q_*$ times the distance from a minimizer. Integrating gives $\Gamma_\pm(0)\ge C_\pm(2/(3q_*))^{1/3}$. Since $\Gamma_++\Gamma_-$ is nonnegative at the endpoints and concave,
$$
 X_i^++X_i^-\ \ge\ (C_++C_-)\left(\frac{2}{3q_*}\right)^{1/3}(1-|q_i|/q_*).
$$

For either sign write $C=C_\pm$, $X=X^\pm$ and $d(s)=1-\mathcal R(-p-sAX/C)/A$ for $s\ge0$. This function is nonnegative, nondecreasing and concave. For $u\ge0$, split the row heights into the envelope and the remainder. Subadditivity gives
$$
 \mathcal R(-p\pm uc)\le uC+\mathcal R(-p-uX)=uC+A(1-d(uC/A)).
$$
For the opposite sign of $p$, restrict to the indices with $X_i=0$. They give the same envelope for $\pm c$ and include both extreme slopes, so subadditivity in that restricted set gives
$$
 \mathcal R(p\pm uc)\ge \max\{B,uC-A(1-d(v))\}\quad\text{for every }v\ge0.
$$
Indeed the restricted functional at $-p$ is bounded above by the full functional at $-p-vAX/C$, since the retained heights are unchanged.

Put $N_\pm=\int_0^\infty\mathcal R(-p\pm uc)^{-3}\,du$ and $P_\pm=\int_0^\infty\mathcal R(p\pm uc)^{-3}\,du$. The centroid condition reads $N_++N_-=P_++P_-$. For instance on $z>0$ substitute $(z,y,t)=(z,zv,\pm zu)$ and integrate first in $z$ to get the corresponding first moment $P_\pm/4$. The last two bounds imply
$$
 A^2 C N_\pm\ge\frac12+3\int_0^\infty\frac{d(s)}{(1+s)^4}\,ds,\qquad
 A^2 C P_\pm\le\frac32 r^2+r^3(1-d(v)).
$$
For the first, substitute $s=uC/A$ and take the tangent lower bound of $(1+s-d)^{-3}$ at $d=0$. The second follows by integrating the inverse cube of the displayed maximum.

### Finite certificate

Take just the six indices with $p_i<0$ and $|q_i|<q_*$. Round $A(2/(3q_*))^{1/3}$ downward to seven decimals. Multiply this number by $1-|q_i|/q_*$ on the six rows to get $w_i$, and set all other $w_i=0$. The two nonnegative vectors $AX^\pm/(C_++C_-)$ have sum at least $w$ coordinatewise. We may decrease them until their sum is exactly $w$, weakening the lower bounds on $d$. For a choice $f$ of the first vector after this decrease put
$$
 D_f(x)=1-\mathcal R(-p-xf)/A,\qquad
 G(f,\mu)=r^3D_f(4)+3\int_0^\infty\frac{D_f(s/\mu)}{(1+s)^4}\,ds.
$$
Use $v=4\lambda$ and $v=4(1-\lambda)$ on the two sides. Weight the differences for $+$ and $-$ by $1-\lambda$ and $\lambda$ respectively, so their unscaled moment coefficients agree. A necessary condition is
$$
 0\ \ge\ \frac12-\frac32r^2-r^3+
 (1-\lambda)G(f,\lambda)+\lambda G(w-f,1-\lambda).
$$
The right hand side is concave in $f$ on $0\le f\le w$. Its minimum is attained at a corner, so there are only $64$ cases. This step uses the uniqueness of the six selected labels. If supports were duplicated at those slopes, separate lifts could give zero loss on both sides.

The verifier uses the nonnegative, decreasing dependence of $G$ on $\mu$ and symmetry between the signs. For $\lambda\in[l,h]\subseteq[1/3,1/2]$, lower bound the last two terms by $(1-h)G(f,h)+lG(w-f,1-l)$. The ten intervals have length $1/60$. Compute $D_f$ at the knots
$$
 (0,1,2,3,4,6,8,12,16,24,32,48,64)/16
$$
and interpolate their downward bounds linearly, keeping the final value constant thereafter. This gives a lower bound by concavity and monotonicity of the true function. Integration by parts gives each increment from $x$ to $y$ the weight
$$
 \frac{(1+\mu x)^{-2}-(1+\mu y)^{-2}}{2\mu(y-x)} .
$$
The integrals defining $\mathcal R$ use the upper envelope of affine lines, with exact breakpoints. For slope $q\ne0$ an antiderivative is $-(h+qy)^{-3}/(3q)$. With $J=A^{-3},K=B^{-3}$ the verifier checks $J=4M_-$, $K=4M_+$ and uses the exact $r^3=K/J$. Cube roots needed for $r^2$ and the subtractions in $D_f$ are rounded up using integer comparisons. Every resulting lower bound exceeds $49/10000$, contradicting the necessary condition.

### An asymmetric test using single-row deletions

Here is a version that uses only the list of lines seen on a section, including multiplicities. It does not require the two sides to be symmetric. Let $q_-=\min_i q_i<0<q_+=\max_i q_i$. For either sign, center the maximum of the lines $\pm c_i+q_i y$ at a minimizing $y$. Its increase on the two rays is bounded by the slopes $-q_-,q_+$, respectively. Integration of the two reciprocal fourth powers and concavity as above give lower widths
$$
 w_i=A\left(\frac{1/q_+-1/q_-}{3}\right)^{1/3}
 \begin{cases}
 1-q_i/q_+ & q_i\ge0,\\
 1-q_i/q_- & q_i<0 .
 \end{cases}
$$
In the box test one can decrease these widths further or drop rows by setting their widths to zero.

One can also avoid enumerating all corners. Fix $x\ge0$, let $J=\mathcal R(-p)^{-3}$, and write
$$
 \delta_i(x)=\frac{\mathcal R(-p-xw_i e_i)^{-3}}{J}-1,\qquad
 L(x)=1-\left(1+\sum_i\delta_i(x)\right)^{-1/3},
$$
where $e_i$ denotes a coordinate vector. Infinite values from a vanishing gauge are interpreted by limits. A finite list of rows can equivalently be tested with arbitrarily large finite truncations of the $\delta_i$.

For any $0\le f\le w$,
$$
 D_f(x)+D_{w-f}(x)\ \ge\ L(x).
$$
Indeed the left side is concave in $f$, so check the corners. For a subset $I$ lowering all its rows simultaneously increases the integral by at least the sum of their individual gains. Pointwise only a unique maximizer can have positive individual gain. Lowering its competitors cannot reduce that gain. If the simultaneous gauge vanishes the integral is already infinite. Thus for that subset the loss is at least $1-(1+\sum_{i\in I}\delta_i)^{-1/3}$. Apply the same to the complement and use subadditivity of the increasing concave function $t\mapsto1-(1+t)^{-1/3}$, which vanishes at zero.

For example, writing $m=\min(\lambda,1-\lambda)$, the necessary inequality above implies
$$
 0\ \ge\ \frac12-\frac32r^2-r^3+
 m\left(r^3L(v)+3\int_0^\infty \frac{L(s/(1-m))}{(1+s)^4}\,ds\right)
$$
for every $v\ge0$, by monotonicity and choosing $v$ in place of 4. In particular $m=1/3$ may be substituted on the right to get a weaker necessary condition involving no unknown lift parameters. For finite quadrature one may linearly interpolate lower bounds from $L$ at selected knots because the **sum of losses** is concave in $x$, whether or not its lower bound $L$ is. The only modified integral at each label needs its strongest competing line. If the lines arise from the distinct vertices of a polar polygon, that second line is one of the two neighbors of the maximizing vertex by monotonicity along the two boundary chains for a linear objective.

### Thirteen edges are the sharp limit of the bare section tests

In fact every remaining split of the twelve nonroot edges is possible at the level of strict planar blocking, the opposite inclusion and **all** the factor-eight tests. Each row of the next table is one such rational polygon, for which the extra lift condition then **excludes** a centered realization. In this last statement each nonroot line occurs once and there can be arbitrarily many lifts of the root. The result is about these examples, without excluding every polygon of any indicated split.

Use the same update with factor $9999/10000$, starting afresh from the root on each side, reflecting the second list as before. Entries in the two lists are $100t$. The last columns refer to the height $z-(d/100)y$. They give the indicated moment ratio and lower bound in millionths rounded down.

| Split | First list | Second list | $d$ | $10^6J/K$ | $10^6$ times certified contradiction gap |
|---|---|---|---:|---:|---:|
| 2 and 10 | 88 74 | 61 41 34 32 31 31 31 32 34 38 | 40 | 7650945 | 12972 |
| 3 and 9 | 76 59 59 | 60 41 35 32 32 32 33 34 38 | 29 | 7307305 | 2355 |
| 4 and 8 | 69 51 49 51 | 59 41 36 34 34 34 35 39 | 18 | 7092253 | 11243 |
| 5 and 7 | 65 47 44 44 46 | 60 42 37 36 36 37 40 | 9 | 6976699 | 7588 |
| 6 and 6 | 62 44 40 39 40 42 | 62 44 40 39 40 42 | 0 | 6937075 | 5659 |

The rational lists came from minimizing a sampled worst moment ratio over the two sets of angular steps, then rounding the tangents and making each predecessor violation strict. The verification is independent of the search. It checks all adjacent vertices and inequalities, including $-Q/3\subseteq Q$. All thirteen edges have positive length, since at each adjacent intersection only the two indicated planes are tight. The strict blocking by the preceding line along each arc puts the foot of the next line before its interval. Thus each radius increases along its prescribed arc until the common final vertex.

To check every direction, by homogeneity and sign it is enough to use $z+ty$ and $tz+y$, $|t|\le1$. For either family let $S(t)$ be twelve times the full squared moment and $A(t)$ twelve times the positive one. For each triangle of determinant $D>0$ with ordered height values $a\ge b$ at the nonzero vertices, its contribution to $S$ is $D(a^2+ab+b^2)$. It contributes all of that to $A$ if $b\ge0$, none if $a\le0$, and $Da^3/(a-b)$ when $a>0>b$, by cutting along the zero-height segment.

Both $A$ and $S-A$ are convex in $t$, and $S$ is quadratic with leading coefficient $T$ equal to twelve times the squared moment of the varying coordinate. On a mesh of width $1/16$, the chord of $S$ exceeds it by at most $T/(4\cdot16^2)$. At all mesh nodes the verifier checks
$$
 8S-9\max(A,S-A)>2T/16^2 .
$$
Linear interpolation then gives both required comparisons everywhere.

For the lift shear use $z'=z-(d/100)y$, so the slopes in the test become $q_i+(d/100)p_i$. The determinant of the change is one. Keep the lower widths only on indices with $p_i<0$, which includes no copy of the root. Use the same knots as in the first example. The first two rows use the single-row bound with $m=1/3$. The last three use the corner calculation with ten intervals for $\lambda$. When a modified maximum is nonpositive somewhere, its gauge is zero exactly. This is decided by intersecting the linear inequalities in one variable. The gap in each row is strictly larger than $2/1000$.

## Excluding mirror chains with five equal turns after an arbitrary first turn

Consider a thirteen-edge section with root row $(1,0)$ and two arms
$(p_i^\pm,\pm q_i^\pm)$, $1\le i\le6$. On each arm assume positive $q_i$, strictly increasing angles from the root in that arm's orientation, and weak blocking by each predecessor. Allow repeated root rows with separate lifts, with just one lifting row at each other edge. **If the arms are mirror images and the five changes of normal angle between the six nonroot rows on each arm are equal, there is no centered lift.** The lengths of consecutive normals may decrease by arbitrary amounts consistent with blocking.

The program checks two families. In the first family all six turns have a common nominal value and we allow perturbations. Write $v_i(t)=(1-\mathrm i t)^{-i}$ using the imaginary unit inside the parentheses and the integer index $i$ as exponent index. For some $0\le t\le1/\sqrt3$ suppose, separately on each arm,
$$
 p_i+\mathrm i q_i = u_i (v_i(t)+e_i),\qquad
 1\ge u_1\ge\cdots\ge u_6>0,\qquad
 |\Re e_i|,|\Im e_i|\le1/400.
$$
Assume the maximum $q_i$ on each arm occurs at a common index $m$, with the same $u_m$ on the two arms. There is no centered lift under these hypotheses either. In the second family use the same hypotheses with $e_i=0$ and replace $v_i$ by
$$
 v_i(u,t)=(1-\mathrm i u)^{-1}(1-\mathrm i t)^{1-i},\qquad 0\le u\le4,\quad0\le t\le1 .
$$
This covers the stated mirror case. Indeed take $u$ the tangent of the first turn and $t$ that of each subsequent turn. The first turn is acute by blocking and its cosine is at least $1/3$. Otherwise all nonroot rows would have length below $1/3$ by blocking, contradicting the opposite inclusion at $(-3,0)$. Thus $u\le\sqrt8$. Since five subsequent angles sum to less than $\pi$, $t<1$. Blocking gives the required monotonicity of $u_i$ since each nominal length is the preceding one multiplied by the cosine of the turn.

### Controlling the lateral imbalance

Use the preceding lift notation. Put $J=A^{-3}$, $K=B^{-3}$ and $X=(J/K)^{1/3}=1/r$. We know $X\le2$. The computation will restrict us to $X\ge19/10$. In this range the sheared planar body with gauge $\mathcal R(zp+tc)$ satisfies
$$
 0.464\le\lambda\le0.536.
$$
To see this, write $a=1/A$, $b=1/B$, and let $P\ge Q$ denote its two lateral radii $1/C_\pm$, reversing $t$ if necessary to put $P$ on top. The line $z=b$ supports the body by the shear. Compare the body with the triangle with apex $(-a,0)$ and vertical base at $z=b$, whose section at $z=0$ is $[-Q,P]$. On $[-a,0]$ the body contains the triangle, and on $[0,b]$ the triangle contains the body by convexity. Both contain the axis segment. Denote the signed coordinate first moments of the triangle by $M_z,M_t$.

We have $M_t\le P(3/(2b)+1/a)M_z$. Indeed, take the difference between triangle and body, whose centroid is zero. At positive $z$ the missing top width is convex and vanishes at zero, so its mean $z$ is at least $2b/3$ because the width divided by $z$ is nondecreasing. Its points satisfy $t\le P(1+z/a)$, giving a ratio at most $P(3/(2b)+1/a)$. At $-a\le z\le0$ the extra bottom width is nonnegative concave, with mean $-z$ at least $a/3$. This last bound follows because the width as a function of $x=-z$ divided by $a-x$ is nondecreasing. All bottom points satisfy $-t\le Q(1-z/b)$ by connecting them to $(b,0)$. The extra bottom interval starts at $-t=Q(1+z/a)$, so the mean of $-t$ at that $z$ is at most $Q(1-z(1/b-1/a)/2)$. This gives a ratio at most $Q(5/(2a)+1/(2b))$. For $z<-a$ use $Q(1/a+1/b)$ directly. The other portions of the differences only lower the lateral moment and increase the axial one. Each ratio is at most $P(3/(2b)+1/a)$.

The centroid of the triangle now gives
$$
 (P-Q)(1+b/a)\le P(3/(2b)+1/a)(2b-a),\qquad
 1-Q/P\le (1+3X/2)(2-X)/(1+X)\le77/580.
$$
This implies the claimed interval for $\lambda$.

### Using the second highest line

Set $\mu=0.536$, $\beta=1-\mu$. Let $w_i$ be lower bounds on
$A(X_i^++X_i^-)/(C_++C_-)$, zero at the root and at both maximal-slope labels. At parameter $x\ge0$, let $J^*(x)$ denote the integral of the inverse fourth power of the maximum of

* the second highest of the lines $-p_i+q_i y$ with signed slopes,
* all the lowered lines $-p_i+q_i y-x w_i$.

Use infinity if this envelope is nonpositive anywhere. For the weighted loss $d=(1-\lambda)d_++\lambda d_-$,
$$
 d(\mu x)\ge\beta\left(1-(J/J^*(x))^{1/3}\right).
$$
Indeed decrease the two vectors of assigned losses to sum to $w$, using $\mu\ge\lambda,1-\lambda$ and both weights at least $\beta$. By concavity of the sum of the two losses it suffices to assign each entire $w_i$ to one side. At each $y$, only a unique highest line can cause a change when lowered individually. Lowering its assigned group gives at least that change, since the runner-up may also decrease. The increases of the two integrals thus sum to at least $J^*(x)-J$. Apply subadditivity of the increasing concave function $t\mapsto1-(1+t/J)^{-1/3}$ on $t\ge0$. This proof includes ties, which give zero single-line loss.

Use knots $x=(0,1,2,3,4,6,8,12,16,24,32,48,64)/16$. If $U$ bounds $K$ from above and $L_x$ bounds $J^*(x)$ from below, set $X_0=(L_0/U)^{1/3}$. At $s=\mu x$ put
$$
 D_X(s)=\beta\max\{0,1-X(U/L_x)^{1/3}\}.
$$
Interpolate linearly and extend constantly after the final knot $s_*$ to obtain a lower bound for $d$, by concavity and monotonicity. Convexity of the inverse cube, used on the two signs together, and the lift inequalities at $v=s_*$ now require
$$
 X^2\int_0^\infty(1+s-D_X(s))^{-3}\,ds
 \le 3/2+(1-D_X(s_*))/X .
$$
It suffices to disprove this at $X=X_0\le X$. In fact, for $Y=1+s-D_X(s)$ we have $0\le X\partial_XY\le\beta-D_X(s)$ on each differentiability piece. Hence $2Y-3X\partial_XY>0$ and the left side increases, while the right side decreases.

### Bounding all radial factors at once

Scale all rows by $1/u_m$, which preserves centering by a change of scale. On each arm $p_i\ge p_m$ for $i<m$. When $p_m\ge0$ this follows from decreasing lengths and increasing angles. When $p_m<0$ it follows by $q_i\le q_m$ and decreasing cotangent. In fact $p_m\ge0$ since otherwise the predecessor would have strictly larger $p$ and no larger $q$, contradicting blocking. Thus the rows before $m$ are dominated by the unlowered row $m$ for the negative axial envelope and can be dropped, including when evaluating the second-line rule. For the positive axial envelope use only the root and rows up to $m$ on the corresponding arm. Their radial factors are at least one, so wherever a line is positive we may replace that factor by one to get a lower bound.

Use coordinate boxes $[a_i,b_i]\times[c_i,d_i]$ for $v_i+e_i$ on both arms. Write $c=c_m$, $d=d_m$, with $c>0$ in accepted boxes. A lower bound for the positive axial envelope at either sign of $y$ is the maximum of $1$ and $a_i+c_i|y|$ for $i\le m$. Integrating gives $U$. For $i\ge m$, the scaled radial factor is at most
$$
 r_i=d/\max(d,c_m,\ldots,c_i)
$$
by the choice of maximum slope and monotonicity of the factors. Set $h_i=-r_i a_i$, $q_i'=r_i d_i$, $n_i=-r_i\max(0,c_i)$. Upper bounds on the negative axial lines, wherever positive, are $h_i+q_i'|y|$ on the corresponding side and $h_i+n_i|y|$ on the opposite one. Rounding these coefficients upward is valid. These bounds suffice for the second-line rule because the resulting tested envelopes are positive, and the rule is increasing in every line. For $i>m$ use
$$
 w_i=(12Ud)^{-1/3}\max(0,1-q_i'/c).
$$
Indeed $J\le8K\le8U$, both extreme slope magnitudes are between $c$ and $d$, and the envelope argument for $X_i^++X_i^-$ applies with slope bound $d$ and chord endpoints at the respective actual extreme slopes.

For the upper lines the second-line integral equals their original integral plus the sum of increases from lowering one line at a time. On either half-line only the corresponding arm can have a unique highest line. When lowering its row $i$, only the opposite copy of $i$ needs to be restored since the other opposite rows are dominated. Thus the computation needs only envelopes on a half-line and is the same on both halves. This uses symmetric **bounds** and allows independent perturbations on the two arms.

### Integer verification

For the first family the verifier bisects $[0,1]$ in $t$, retaining intervals intersecting the required range. For midpoint $j/n$ and radius $1/n$ it uses the exact midpoint and first derivative of $v_i$ and a second derivative bound $i(i+1)$. For the second family it subdivides $[0,4]\times[0,1]$ into boxes by bisection. With $j=i-1$, bounds for the absolute second derivatives in $uu,ut,tt$ are respectively $2,j,j(j+1)$ by differentiating $v_i(u,t)$. Apply Taylor's bound at the box midpoint in each coordinate, adding the two absolute first derivatives times the corresponding radii, together with the Hessian remainder. All midpoint values and derivatives are rational. Each endpoint allows extra grid units for rounding the separate terms.

The program discards impossible boxes if all nominal first coordinates exceed $-1/3$, since before rescaling this would put $(-3,0)$ strictly inside the section, violating opposite inclusion. It also checks the necessary sign and maximum conditions for each possible $m$. The same opposite-inclusion rejection applies if all $h_i<1/3$ after bounding the radial factors. Indeed the earlier rows have nonnegative first coordinate and the original rows have the additional factor $u_m\le1$.

Coordinates and integral bounds use units of $10^{-8}$. The upper hull of the lines is formed in increasing slope order, using rational intersections. Each piece integral is rounded down, adding a unit per piece for upper bounds. The single-line increases use the lower perturbed integral minus the upper original one, clipped at zero. Cube roots are rounded by integer Newton iteration. At $X_0$ the lower values for $D_{X_0}$ need only the ratio $L_0/L_x$. The code integrates twice the inverse cube of a positive linear segment of length $\delta$ and endpoint values $Y,Z$ as $\delta(Y+Z)/(YZ)^2$, followed by a tail $1/Z^2$. The final comparison divides the necessary inequality by $X_0^2$ and rounds its right side upward. All retained boxes are excluded.

## The sharp cost of rotational symmetry

Write $F_n$ for the least number of faces under the extra requirement that rotation through $2\pi/n$ about some axis preserves the solid. Larger symmetry groups are allowed. Use the same nondegeneracy and uniform volume density as in the question. I obtain

$$
\lim_{n\to\infty}\frac{F_n}{n^3}=\frac{24}{\pi^2}.
$$

[Lángi](https://arxiv.org/abs/2008.02090) gives existence with arbitrarily good approximation to a ball for each $n\ge3$. Here the aim is the asymptotic minimum cost in faces. The proof of both directions is analytic and independent of the large numerical exclusion in the unrestricted problem.

### Reducing to a meridian

Translate the volume centroid to the origin. It lies on the rotation axis. The unique stable face must be invariant, so orient its outward normal along the positive $z$-axis and put its plane at $z=1$. Any axial facet would be stable by averaging the orbit of a relative interior point within it. Thus the remaining faces occur in free orbits of size $n$. Write $F=1+nm$.

Write each facet as $a\cdot X\le1$. In orbit $i$ let $p_i$ be the axial component of $a$ and $q_i$ the length of its horizontal component. Include $(p_0,q_0)=(1,0)$. Replace each orbit by all its rotations, taking the intersection of the resulting half-spaces. The new inner body of revolution $K$ has meridian radius, measured from the origin at colatitude $\theta$,

$$
R(\theta)=\frac{1}{\max_i (p_i\cos\theta+q_i\sin\theta)},\qquad 0\le\theta\le\pi .
$$

Indeed $K$ contains a ball about the origin and is bounded since it lies in the original polyhedron. Their ranges of heights coincide because every nonempty horizontal section of the original contains its axial center by symmetry. At fixed height the section of $K$ is the inscribed concentric disk. The original lies inside the regular circumscribed $n$-gon furnished by any orbit attaining the minimum apothem. Hence for $n\ge3$ the original section area lies between that of the disk and $C_n=n\tan(\pi/n)/\pi$ times that area. The assertion holds also at the endpoints by limits or directly.

The denominator of $R$ has at most $m+1$ active intervals. Dividing by $\sin\theta$ in the interior turns its terms into affine functions of $\cot\theta$, so each is active on an interval, merging identical terms. Write a term as $|a|\cos(\theta-\alpha)$, $0\le\alpha\le\pi$. For a nonroot face its perpendicular foot $a/|a|^2$ strictly violates some other inequality, by nondegeneracy and instability. The term is therefore strictly beaten at $\alpha$, even before completing all rotations. It cannot supply an interior local maximum of the envelope. At such a maximum, each term attaining it would itself have a local maximum. The root term has none in the interior either. Near $\pi$ the envelope is strictly decreasing since all terms active there have $q_i>0$. Thus the envelope is decreasing everywhere. In particular on an active interval $[l,r]$ one has $\alpha\le l$ and
$$
(\log R)'=\tan(\theta-\alpha)\ \ge\ \tan(\theta-l)\ \ge\ \theta-l
$$
in its interior, with $r-l<\pi/2$ by positivity of the support. The same bound holds after subdividing an interval, with the new left endpoint.

Normalize $R(\pi/2)=1$ by rescaling for the rest of the lower proof. In polar coordinates the positive and absolute negative axial moments of $K$ are $\pi A/4$ and $\pi B/4$, with
$$
 A=\int_0^{\pi/2} R^4\sin(2\theta)\,d\theta,\qquad
 B=\int_{\pi/2}^\pi R^4(-\sin(2\theta))\,d\theta .
$$
For example the radial integral of $\rho^3$ is $R^4/4$ and the azimuth integral gives $2\pi$. Axial centering of the original solid implies $B\le C_n A$. By integration by parts and $A\le 1$,
$$
 D=\int_0^\pi \sin^2\theta\,d(R^4)=B-A\le (C_n-1)A\le C_n-1 .
$$

### Asymptotic lower bound

Fix $0<\delta<\pi/2$. On $[\delta,\pi]$ the normalized $R^4$ is at least $1-(C_n-1)/\sin^2\delta$, by applying the last inequality between $\delta$ and $\pi/2$ and using monotonicity. Subdivide by the active intervals and by any fixed partition of $[\delta,\pi]$ into $J$ intervals. Write $h_i$ for the resulting lengths and $s_i$ for the minimum of $\sin\theta$ on each such interval. There are at most $m+1+J$ intervals. For all sufficiently large $n$, the derivative bound and Cauchy–Schwarz give
$$
 C_n-1\ge D\ge
 2\left(1-\frac{C_n-1}{\sin^2\delta}\right)
 \sum_i s_i^2 h_i^2
 \ge 2\left(1-\frac{C_n-1}{\sin^2\delta}\right)
 \frac{(\sum_i s_i h_i)^2}{m+1+J}.
$$
The sum in the numerator is at least the lower sum on the fixed partition. As $n^2(C_n-1)\to \pi^2/3$, first let $n\to\infty$, then refine the fixed partition, and then let $\delta\downarrow0$. The integral of $\sin\theta$ is 2. Thus $\liminf m/n^2\ge 24/\pi^2$.

### Matching upper bound

Fix $c>24/\pi^2$ and let $M=\lceil cn^2\rceil$. Use a smooth, strictly positive probability density $f$ on $[0,\pi]$ with
$$
 L_f=2\int_0^\pi \frac{\sin^2\theta}{f(\theta)}\,d\theta<c\pi^2/3 .
$$
For instance take $(\sin\theta+\eta)/(2+\pi\eta)$ for sufficiently small fixed $\eta>0$. Then $L_f\to8$ as $\eta\downarrow0$, by domination by a constant times $\sin\theta$. Throughout this construction the implicit constants may depend on $f,c$, which stay fixed as $n$ tends to infinity.

**Primary planes.** Take consecutive quantiles $0=\theta_0<\cdots<\theta_M=\pi$ with $f$-mass $1/M$ in each interval. All steps $h_i=\theta_{i+1}-\theta_i$ are $O(1/M)$. Use $\theta_M$ only to end the last interval. At $\theta_0$ install the root plane $z=1$. At each $\theta_i$ for $1\le i<M$, install $n$ planes with outward unit normals at colatitude $\theta_i$ and azimuths $2\pi j/n$, $0\le j<n$, at perpendicular distance $d_i$ from zero. Distances are given by
$$
 d_0=1,\qquad d_{i+1}=d_i\sec h_i\,(1+n^{-5}),\qquad i+1<M .
$$
Planes always mean inward half-spaces containing zero. At the perpendicular foot of each new plane, its predecessor along the same meridian has scalar product with the point strictly larger than its own distance. This is the strict blocking condition about zero. The primary planes enclose a bounded solid. For large $n$ every unit direction is within $O(1/n)$ of a primary normal and $1\le d_i\le1+O(n^{-2})$ by summing $\log\sec h_i=O(h_i^2)$. In particular the solid contains the unit ball and is contained in the ball of radius $1+O(n^{-2})$.

**The loss in a meridian.** Temporarily omit $1+n^{-5}$, use all meridians, and call the resulting radial function $R_0$. With these ideal distances $d_i^0$, consecutive support terms exchange dominance exactly at $\theta_{i+1}$. In fact their difference has the sign of $\sin(\theta_{i+1}-\theta)$, so the adjacent comparisons give the whole envelope. Consequently
$$
 R_0(\theta)=d_i^0\sec(\theta-\theta_i)\quad
 (\theta_i\le\theta\le\theta_{i+1}) .
$$
Inserting the strict factors changes any primary distance by a relative $O(M n^{-5})=O(n^{-3})$, hence changes the rotational core radius by at most that order. Write $A_0,B_0$ for the moment integrals of $R_0$ without equatorial normalization. Both are $1+O(n^{-2})$. Integration by parts gives
$$
 B_0-A_0
 =\sum_i\int_{\theta_i}^{\theta_{i+1}}
   4\sin^2\theta\,R_0^4\tan(\theta-\theta_i)\,d\theta
 = 2\sum_i \sin^2\theta_i\,h_i^2+O(M^{-2})
 = \frac{L_f+o(1)}{M}.
$$
The middle estimate uses the uniform $O(h_i^3)$ error on each interval, since $R_0^4=1+O(1/M)$ and $h_i$ is also bounded below by a positive constant times $1/M$. The last step is the Riemann sum with $M h_i=1/f(\xi_i)$ for some $\xi_i$ in that interval.

Before adding more planes the horizontal sections are regular $n$-gons with exactly the apothems of the strict rotational core, since all primary orbits use the same azimuths. Thus, in units of $\pi/4$, the positive and absolute negative axial moments are $C_n A_0+O(n^{-3})$ and $C_n B_0+O(n^{-3})$. The net moment is strictly negative for all sufficiently large $n$.

**Filling the gaps only on the negative side.** Choose $O(n^{5/4})$ of the primary colatitudes in $[\pi/2,\pi)$ to make a net of that hemisphere in colatitude with mesh $O(n^{-5/4})$. This is possible by rounding a uniform grid to nearest eligible primary levels. For each of those levels and each of its $n$ primary normals, add a chain of $J=\lceil n^{1/4}\rceil$ further planes, all at the same colatitude. The azimuth advances at each step by $s\,2\pi/(nJ)$ with $s\in[0,1]$ a common deformation parameter. If the true angle between the unit normals of successive planes is $\gamma$ (including the first step from the primary), multiply the preceding distance by $\sec\gamma\,(1+n^{-5})$ to get the next one. This strictly blocks every added foot, also at $s=0$ when all added constraints are redundant. Here $\gamma\le 2\pi/(nJ)$ and the total relative distance increase along a chain is $O(J/(nJ)^2+Jn^{-5})=O(n^{-9/4})$.

At $s=1$, in every direction of the negative hemisphere, the radial function of the actual polyhedron is between $R_0$ and $R_0+O(n^{-9/4})$. The lower bound holds because all the new planes at a primary colatitude have distance at least the ideal distance there. For the upper bound, a new or primary plane lies within angular distance $O(n^{-5/4})$ of the given direction. Its distance is within $O(n^{-9/4})$ of $R_0$ evaluated at that plane's colatitude, and $R_0$ has Lipschitz constant $O(n^{-2})$ by its piecewise formula. The extra secant factor from the angular error is $1+O(n^{-5/2})$. These estimates give the stated uniform bound. The absolute negative moment in the same units is now $B_0+o(n^{-2})$.

On the positive hemisphere all added constraints are inactive if $\theta<\pi/2-K/n$ for a sufficiently large fixed $K$. Their normals are at least $K/n$ away and their distances are at least one, whereas the primary solid is contained in the ball of radius $1+O(n^{-2})$. In the residual strip the radii can change by only $O(n^{-2})$ and the integral of $|\sin(2\theta)|$ there is $O(n^{-2})$. Thus the positive moment remains $C_n A_0+o(n^{-2})$. The net moment at $s=1$ equals, in the chosen units,
$$
 (C_n-1)A_0-(B_0-A_0)+o(n^{-2})
 = \frac{1}{n^2}\left(\frac{\pi^2}{3}-\frac{L_f}{c}+o(1)\right)>0
$$
for sufficiently large $n$.

**Centering.** The radial function depends continuously on $s$, being the reciprocal of a finite maximum of continuous support terms bounded away from zero by the primary planes. Hence some $s$ gives zero axial moment. The transverse moments vanish by rotational symmetry. At that parameter the origin is the volume centroid. The root foot lies strictly inside all other half-spaces because all other distances exceed one. Every actual nonroot facet has its foot strictly beyond its predecessor plane, even if the predecessor is redundant. The resulting solid is nondegenerate and monostable. It has at most $1+n(M-1)+O(n^{5/2})$ faces. Taking the upper limit and then letting $c\downarrow24/\pi^2$ completes the proof.

## Finite exclusions under rotational symmetry

Write $F_n$ for the least face count with a rotation of order $n$ about an axis. The result below concerns symmetry of the homogeneous solid, with no restriction on the shape or number of vertices of any face. The order $n$ need not be maximal.

| Rotation order $n$ | Lower bound on $F_n$ | Piece budget $K$ | Grid parameter $N$ | Certified grid gap in units of $10^{-12}$ |
|---:|---:|---:|---:|---:|
| 3 | 49 | 16 | 1024 | 14438160808 |
| 4 | 133 | 33 | 1024 | 1555284565 |
| 5 | 276 | 55 | 2048 | 259918775 |
| 6 | 493 | 82 | 8192 | 23822740 |

These are lower bounds only. The proof uses the meridional envelope and area comparison above. Here are the precise properties required. With the unique stable face at the north pole and $m=(F-1)/n$, the meridional radius has at most $m+1$ pieces. On a piece starting at $s$,
$$
\frac{d}{d\theta}\log R(\theta)\ \ge\ \tan(\theta-s).
$$
Every piece has length less than $\pi/2$. For a radial profile $r$ define
$$
 A(r)=\int_0^{\pi/2}\sin(2\theta)r(\theta)^4\,d\theta,\qquad
 B(r)=\int_{\pi/2}^{\pi}-\sin(2\theta)r(\theta)^4\,d\theta.
$$
The centroid condition implies $B(R)\le C A(R)$ for $C=n\tan(\pi/n)/\pi$. Indeed these integrals times $\pi/4$ are the absolute first moments of the two halves of the rotational inner body. Its horizontal disks lie inside the actual sections, which in turn lie inside regular $n$-gons tangent to the disks.

### Reduction to a grid

Suppose $m<K$. Pad the partition to $K$ pieces with zero lengths if needed. Let
$0=x_0\le\ldots\le x_K=\pi$, $\Delta_i=x_i-x_{i-1}$, and define the ideal profile by $r(0)=1$ and
$$
 r(\theta)=r(x_{i-1})\sec(\theta-x_{i-1})\qquad (x_{i-1}\le\theta\le x_i).
$$
Then $R/r$ is nondecreasing. Comparing this ratio with its equatorial value on each half gives $B(r)\le C A(r)$. Abbreviate $A=A(r)$, $B=B(r)$ and $H=r(\pi/2)^4$. In particular $H\le B\le C A\le C H$.

Every $\Delta_i$ is at most $\pi/3$. For the part of a piece on the northern half, let its length be $u$ and its start $s$. For $\theta\le s$ we have $r^4/H\le\cos^4u$, and on $[s,s+u]$ this bound becomes $\cos^4 u\sec^4(\theta-s)$. On the rest of the northern half use 1. Integrating the resulting upper profile by parts gives
$$
 1-A/H\ \ge\ \cos^4u\int_0^u\sin^2(s+t)\,d(\sec^4t)
 \ \ge\ \cos^4u\tan^4u=\sin^4u .
$$
Since $C<5/3$, this implies $\cos^2u>1/3$. For a piece entirely on the southern half with length $d$, integration by parts gives
$$
 B/H-1=\int_{\pi/2}^{\pi}\sin^2\theta\,d(r^4/H)
 \ \ge\ \int_0^d\sin^2(d-t)\,d(\sec^4t)=\frac{\sin^4d}{3\cos^2d}.
$$
Here the actual angle on that piece is at most $\pi-d+t$, and the integral follows by setting $v=\tan t$. It would exceed $2/3$ for $d\ge\pi/3$. Finally if the piece straddles the equator and has total length $d$,
$$
 B/H-1\ \ge\ \cos^4 u\int_u^d \cos^2(t-u)\,d(\sec^4t)
 \ \ge\ 2\cos^2u\,(\tan^2d-\tan^2u).
$$
The last inequality uses $\cos(t-u)\ge\cos t/\cos u$. Consequently $\sec^2d\le (1+(C-1)/2)\sec^2u<4$.

The mesh rays in axial and radial coordinates are $(N-i,\min(i,2N-i))$, $0\le i\le2N$. Their angular spacing is at most $h=2/N$, by differentiating the angle along each straight side. Round every $x_i$ to one of its neighboring mesh angles with mean $x_i$. Use the same uniform variable on $[0,1]$ for every choice, selecting the upper angle for the initial fraction equal to its probability. This preserves order, fixes the endpoints and needs no randomness in the verifier. Denote the rounded partition and profile by primes. Every rounded length is at most $\pi/3+2h$. On this range $\sec^2 t\le5$ and $\tan t\le 2t$ since $N\ge1024$, $\cos t\ge1/2-2h$ and $\tan(t)/t$ is increasing.

We claim
$$
 \mathbb E A(r')\ge(1-6h^2)A,\qquad
 \mathbb E B(r')\le\big(1+(7K+210)h^2\big) B.
$$
For fixed $\theta$, clip each endpoint to $y_i=\min(x_i,\theta)$, and similarly $y_i'$. Put $\alpha_i=y_i-y_{i-1}$, $e_i=y_i'-y_i$, $d_i=e_i-e_{i-1}$. Then
$$
 L=\log\frac{r'(\theta)^4}{r(\theta)^4}
 =4\sum_i\big(\log\sec(\alpha_i+d_i)-\log\sec\alpha_i\big).
$$
Write $b_i=-\mathbb E e_i$. This is a nonnegative tent function of $\theta$, supported on the mesh cell containing $x_i$, of height at most $h/4$ and integral at most $h^2/8$. Indeed if $x_i$ divides its cell into lengths $a,b$, the peak is $ab/(a+b)$ and the area is $ab/2$. A fixed mesh point has zero error. Also $\mathbb E e_i^2\le h^2/4$ since clipping is nonexpansive and the unclipped variance is $ab$. The variables $e_i$ are monotone in the same uniform variable, so $\mathbb E(e_i e_{i-1})\ge\mathbb E e_i\,\mathbb E e_{i-1}\ge0$ (average the product of their differences on two independent draws). Thus $\mathbb E d_i^2\le h^2/2$.

Taylor's inequality bounds $L-4\sum_i d_i\tan\alpha_i$ between 0 and $10\sum_i d_i^2$. The expected linear term is
$$
 4\sum_{i=1}^{K-1} b_i(\tan\alpha_{i+1}-\tan\alpha_i).
$$
For the northern half, use $\exp L\ge1+L$ and retain only the negative terms. The integrated loss is at most $4H(h^2/8)\sum_i\tan\Delta_i\le \pi Hh^2\le6Ah^2$. For an upper bound, whenever $b_i>0$ we have $\alpha_{i+1}\le h$. Hence $\mathbb E L\le 2Kh^2+5Kh^2$. Along the segment between the two clipped length vectors the sum of their components stays $\theta$, so $|L|\le 4(2\pi)(2h)<1/10$. Moreover
$$
 |L|\le8\sum_i(\alpha_i+2h)|d_i|,\qquad
 \mathbb E L^2\le32(\pi+2Kh)^2 h^2
$$
by weighted Cauchy–Schwarz. Since $N\ge16K$, the exponential remainder in expectation is at most $(5/9)\mathbb E L^2\le210h^2$. This proves both estimates.

It follows that some grid partition has $B(r')-cA(r')\le0$ whenever
$$
 c\ge C\frac{1+(7K+210)h^2}{1-6h^2}.
$$
The function `rotation_factor` checks an upper rational for $C$ by squaring, using $(5\tan(\pi/5))^2=125-50\sqrt5$ for order five. Its lower bound for $\pi$ uses $\pi=16\arctan(1/5)-4\arctan(1/239)$ and alternating series. It then rounds the inflated $c$ upward to a multiple of $10^{-12}$.

### Checking every grid partition

Write $w(t)=-c\sin(2t)$ north of the equator and $w(t)=-\sin(2t)$ south of it. For a suffix starting at mesh angle $x$ with radius one, store a lower bound $D_l(x)$ for the minimum of the weighted moment over $l$ pieces. Initially only $D_0(\pi)=0$ is feasible. A step takes the minimum over feasible mesh angles $y\ge x$ with $y-x<\pi/2$ of
$$
 \int_x^y w(t)\sec^4(t-x)\,dt+\sec^4(y-x)D_{l-1}(y),
$$
then rounds down to a multiple of $10^{-12}$. Zero length pieces are allowed. The mesh rotates by $\pi/2$ after $N$ indices, so a transition advances by at most $N-1$. The feasible starting indices form a suffix.

For the unweighted sine integral, substitution $v=\tan(t-x)$ gives the primitive
$$
 g_x(t)=\sin(2x)(v-v^3/3)+\cos(2x)v^2 .
$$
On crossing the equator the integral of $w$ with the secant factor is $-g_x(y)-(c-1)g_x(\pi/2)$. For the starting ray $(X,Y)$, $g_x(\pi/2)=X^2(3Y^2+X^2)/(3(X^2+Y^2)Y^2)$ when the crossing is strict. The code uses integer cross products and dot products for the tangent and clears denominators. Only after comparing candidates exactly does it round the minimum.

The leftmost minimizing index is nondecreasing with the starting index. Here it matters that all previously stored bounds are nonnegative, which the program checks. To prove this, suppose an earlier start $x_1<x_2$ chose a later endpoint $y_2>y_1$ than the second start. Both endpoints are then feasible for both starts. The value at $y_2$ minus that at $y_1$ is the integral of $\sec^4(t-x)$ against the measure on $[y_1,y_2]$ with density $w$ and endpoint masses $-D_{l-1}(y_1)$ and $D_{l-1}(y_2)$. Negative mass precedes positive mass. At $x_2$ the difference is nonnegative. Moving to $x_1$ multiplies the integrand by the positive increasing ratio $\sec^4(t-x_1)/\sec^4(t-x_2)$. The difference stays nonnegative, contradicting the choice of $y_2$ as the leftmost minimizer. This proves that the recursive row search covers every possible improvement. The final strictly positive $D_K(0)$ in the table contradicts the rounded partition, giving $m\ge K$.

## A threefold body with 97 faces

For order three the lower bound above is accompanied by an explicit upper bound,
$$
 49\le F_3\le 97 .
$$
The integer triples in `C3_SUPPORT` are polar normals for the inequalities $a_i\cdot x\le1$. Use the first triple once. Use each remaining triple with both cyclic shifts, giving a rotation by $120^\circ$ about the line through $(1,1,1)$. The origin is strictly interior. A nonaxial triple with negative coordinate sum and its two cyclic shifts add to a negative axial vector. Their planar components span the perpendicular plane. Together with the positive axial first normal they span three-space and have a strictly positive linear dependence, proving boundedness.

The verifier intersects all independent triples of planes by Cramer's rule, discarding points outside any inequality. It finds 190 vertices with exactly three tight planes each. At each such vertex all three planes support genuine faces, since their normals are independent and every other inequality is slack locally. Every label occurs. At a simple vertex each incident pair defines an edge. The calculation pairs their endpoints and counts 285 edges.

For each face, triangles from its first vertex to the face edges partition the face, ignoring zero areas. Coning to the origin gives tetrahedra with sixfold volumes $|\det(h,b,c)|$ and centroids $(h+b+c)/4$. The symmetry makes the volume centroid $G=(g,g,g)$, so $g$ is the volume-weighted mean of the sums of all coordinates of $h,b,c$ divided by 12. All these operations use integers or exact fractions.

Let $h_i=1-a_i\cdot G>0$. The projection onto plane $i$ is $G+h_i a_i/|a_i|^2$. For the axial plane, $h_i(a_i\cdot a_j)<h_j|a_i|^2$ for all other $j$. For every other plane the verifier finds a $j$ with
$$
 h_i(a_i\cdot a_j)>(1+3/100000)\,h_j|a_i|^2 .
$$
Thus the axial face is strictly stable and every other projection is strictly outside its face.

I found the normals numerically using NumPy and SciPy. I parameterized one copy of each orbit by polar angle and azimuth. Along a chain of 27 nonaxial normals with extra chains of lengths 4 and 1 attached at depths 19 and 23, I increased the distance of each plane from the trial center by the secant of its turning angle times a common factor just above one. I searched for a positive axial centroid, adjusted the common factor to bring that moment near zero, rotated the axis to $(1,1,1)$, then scaled and rounded. The submitted check does not assume that any search step was accurate or optimal.

## Exact minimum with two perpendicular mirror planes

**A homogeneous monostable polyhedron invariant under reflection in two perpendicular planes has at least 15 faces, and 15 suffice.** This uses the same nondegeneracy condition as the main question. It also narrows the half-turn problem to 13 or 15 faces.

### Why five meridional pieces after the root cannot suffice

First assume a half-turn about the vertical axis. Use the meridional notation above with the stable plane at $z=1$. The argument below concerns the number of active pieces in the meridional envelope. It does not impose mirror symmetry yet.

We use the central section inequality from [PR #273321](https://github.com/lefttosolve2/open-math-agents/pull/273321). On any plane through the volume centroid, the integral of a squared linear height on either side of its zero line is at most eight times that on the other side. The section need not have centroid zero. Here we use height $z$ on a vertical section.

For a nonaxial orbit write $p_i$ for the vertical polar component and $q_i>0$ for the horizontal length. Set
$$
 T=\min_i\frac{4/3-p_i}{q_i},\qquad
 J(R)=\int_{\pi/2}^{\pi} \cos^2\theta\,R(\theta)^4\,d\theta.
$$
Choose a vertical section through a horizontal normal direction attaining this minimum. On that plane the two opposite horizontal components of this orbit give the two constraints $p_i z\pm q_i x\le1$. Write $H(z,x)$ for the maximum of all the restricted polar forms. It is even in $x$ by the half-turn. The substitution $(z,x)=(\pm r,ru)$, $r\ge0$, shows that each half-section integral of $z^2$ equals $\frac12\int_0^\infty H(\pm1,u)^{-4}\,du$. For the positive sign, the integral without the factor $1/2$ is at most
$$
 \int_0^\infty\max(1,p_i+q_i u)^{-4}\,du
 =\frac{1-p_i}{q_i}+\frac1{3q_i}=T .
$$
Here $p_i<1$ since the root foot is strictly inside all the other constraints. For the negative sign the rotational inner body supplies the lower bound $J(R)$, by the change $u=-\tan\theta$. Consequently $J(R)\le8T$.

Suppose the meridian has at most five nonroot active pieces. Place breakpoints at their starts and at $0,\pi$. Let $r$ be the ideal radius starting at one, growing by $\sec(\theta-l)$ from each piece start $l$. Each length is less than $\pi/2$, and $R/r$ is nondecreasing by the logarithmic derivative bound. The ideal reciprocal radius is the envelope of the forms with polar pairs
$$
 (P_l,Q_l)=(\cos l,\sin l)/r(l)
$$
over the piece starts, including zero. Indeed two consecutive terms exchange dominance exactly at the later start, and the adjacent comparisons give the whole envelope.

Write $T_0=\min_{l>0}(4/3-P_l)/Q_l$. Equivalently $T_0$ is where $\max_l(P_l+Q_l t)$ first reaches $4/3$. The corresponding actual envelope reaches $4/3$ at $T\ge T_0$, since $R\ge r$. For a label attaining $T_0$ we have $Q_lT_0=4/3-P_l\ge1/3$. Thus
$$
 \frac{R(\arctan T)}{r(\arctan T)}
 =\frac34\max_l(P_l+Q_lT)
 \ge 1+\frac{T-T_0}{4T_0}.
$$
By monotonicity on the subsequent angles and Bernoulli's inequality, $J(R)/T\ge J(r)/T_0$.

Put $\gamma=\arctan T_0$ and
$$
 I_k(t)=\int_{\pi/2}^{\pi}
 \cos^2\theta\,\sec^{4k}\!\left(\frac{\theta-t}{k}\right)\,d\theta .
$$
The following two strict inequalities are certified below.
$$
 \begin{aligned}
 81 I_4(t)&>2048\sin t\,\cos^3t &&(0\le t\le\pi/2),\\
 3\sin t\, I_5(t)&>8\cos^3 t\,(4-3\cos^2 t) &&(\pi/9\le t\le\pi/2).
 \end{aligned}
$$

* If $\gamma$ is in the second or a later nonroot piece, then at most four pieces remain, counting the current piece. Starting inside a piece and growing through an additional angle $v$ multiplies the radius by at least $\sec v$, by monotonicity of the tangent. Convexity of $\log\sec$ and padding by zero angles give $r(\theta)\ge r(\gamma)\sec^4((\theta-\gamma)/4)$ on the southern half. Since $r(\gamma)=3/(4\cos\gamma)$, the first inequality proves $J(r)>8T_0$.
* Otherwise $\gamma$ is in the first nonroot piece. Let $a$ be its start. Then $r(a)=\sec a$ and $T_0=(4/3-\cos^2a)/(\sin a\cos a)$. If $a\ge\pi/9$, use at most five pieces from $a$ onward to obtain $J(r)\ge\sec^4a\, I_5(a)>8T_0$ by the second inequality.
* For $a<\pi/9$ we have $T_0=(4\tan a+1/\tan a)/3\ge4/3$, so $\gamma>13\pi/45\ge a+(\pi-a)/5$. In a partition from $a$ to any $\theta\ge\pi/2$ into at most five pieces, the first part already takes at least $\gamma-a>(\theta-a)/5$. Among five lengths with this lower constraint on the first, the sum of their log secants is minimized by taking the first equal to $\gamma-a$ and splitting the rest equally. This follows by Jensen on the other four lengths and differentiating the sum with respect to the first. Thus $r(\theta)\ge r(\gamma)\sec^4((\theta-\gamma)/4)$ again.

Each case contradicts $J(R)\le8T$. Hence at least six nonroot pieces are necessary. As every nonaxial orbit supplies at most one, a half-turn needs at least 13 faces. At equality every orbit must supply its own distinct active piece.

### Exact quadrature

The function `verify_five_profiles` uses $N=720$ and $h=\pi/(2N)$. For $t\in[ih,(i+1)h]$,
$$
 I_k(t)\ \ge\ h\sum_{j=0}^{N-1}
 \sin^2(jh)\,\sec^{4k}((j+N-i-1)h/k).
$$
Both factors in the integrand increase with $\theta$ on the southern half and the secant decreases with $t$. On the right sides of the two target inequalities the code bounds every factor above separately, and on the left it bounds them below. In particular it uses the right endpoint to upper-bound $4-3\cos^2t$. It checks all 720 cells for the first inequality and the last 560 for the second. It also checks $\tan(416h)<4/3$ for the angle $13\pi/45$.

The mesh itself stays symbolic. Using Machin's formula and alternating arctangent series, the program encloses $\pi$ between $31415926/10^7$ and $31415927/10^7$. It bounds cosines above by degree eight Taylor polynomials at the lower argument and below by degree ten at the upper argument, clipping negative lower bounds to zero. The cosine decreases over the whole argument enclosure and the Taylor tails alternate with decreasing magnitudes. Sines use complementary angles. Floor and ceiling at scale $10^7$, including a downward bound on secant powers from upward cosine bounds, ensure all tests are rational inequalities. There is no floating-point quadrature assumption.

### The mirror case

Two perpendicular mirrors give the half-turn by composition. Put the mirrors at $x=0$ and $y=0$. Any example with at most 14 faces would have exactly 13, since the nonaxial faces occur in pairs. A normal with both horizontal components nonzero produces four normals by reflection, giving two orbits with the same $(p_i,q_i)$. This contradicts the six-piece condition.

If all normals lie in the two mirror planes, each plane must have a nonaxial pair for boundedness. Choose the plane containing a normal with minimum vertical component $p$ and call it the $xz$ plane. In that actual section the other plane's normals contribute only vertical terms. For $z\ge0$ they are bounded by the root term, and for $z<0$ by the chosen pair, since $p z+q|x|\ge p_j z$ there. Thus the section itself has an envelope with at most five nonroot pieces. Every nonroot term is strictly beaten at its own angle, because the corresponding foot lies in this plane and violates a genuine constraint of the solid. Hence the same meridional monotonicity and growth bound hold. In the five-profile argument use this actual section and the best of its own pairs. The negative integral now equals $J(R)$ for its section radius, so the contradiction applies unchanged.

For the matching example take the following seven inequalities, with all independent sign choices represented by the absolute values.
$$
 \begin{aligned}
 99z&\le1,\\
 44|x|+72z&\le1,&63|x|+44z&\le1,\\
 69|x|+17z&\le1,&65|x|-9z&\le1,\\
 53|x|-30z&\le1,&35|x|+3|y|-44z&\le1 .
 \end{aligned}
$$
The program `verify_two_mirrors` uses the exact solid test above. The body has 15 faces and 25 vertices. Only $99z=1$ is stable. For the centered polar normals every other face $i$ has a blocking face $j$ with $a_i\cdot a_j>(1+1/1000)|a_i|^2$. The numerical search that suggested these integers used five successive paired tilts and two terminal pairs with opposite transverse components. It plays no role in the verification.

### How sensitive is this example to the mass distribution?

For this calculation alone, keep all bounding planes fixed and allow the center of mass to move. Write its initial position as $G=(0,0,g)$, computed for the uniform solid. The largest open ball about $G$ on which the strict classification of all faces persists has radius
$$
 \rho=\frac{8+99\cdot 44^2g}{99\cdot44\sqrt{7120}} .
$$
The full span in $y$ is $L=2(1+44/99)/3$, attained at $x=0,\ z=1/99$. Then $24 < 10^6\rho/L < 24.01$. For a span of 100 mm this is just over 2.4 micrometers. This quantifies sensitivity to the center of mass alone. It does not bound errors in fabricating the planes.

Indeed let $p$ be the perpendicular foot on $n\cdot X=1$. The slack $s=1-m\cdot p$ of a different constraint has gradient $-v$ as a function of $G$, where $v=m-n(m\cdot n)/|n|^2$. The program checks $s^2\ge\rho^2|v|^2$ for every other constraint at the stable face, and for at least one strictly violated constraint at each other face. It checks that this ball lies inside the solid. Thus no displacement shorter than $\rho$ changes the classification. For $n=(\pm44,0,72)$ and $m=(0,0,99)$ equality holds. Moving $G$ by $sv/|v|^2$ moves the foot by the same vector, to a point on the edge shared with the stable face, strictly inside all remaining constraints. This proves sharpness.

This settles the minimum for two perpendicular mirrors. A 13-face example with a half-turn cannot have a mirror plane. Each orthogonal symmetry fixes the centroid and the oriented stable normal, so it acts on the horizontal plane. An additional reflection together with the half-turn would give two perpendicular mirrors, while a rotation of order at least three has already been excluded. The symmetry group of such an example would therefore consist of the half-turn and the identity alone.

### An orbit chain forced by a half-turn

The half-turn argument gives a stronger structural condition even for larger face counts. In each nonroot orbit choose a blocker of a representative and use its image as blocker of the opposite face. This is possible by symmetry. **Every such choice has an orbit at depth at least six.** In particular, if a 13-face example has a half-turn then its six nonroot orbits form one path. Ordering the orbits by decreasing polar norm fixes this path, so no blocker can skip an orbit.

To see this, suppose each path has length at most five. Use $T$ and $J(R)$ as above. Independently for each $\theta\in[\pi/2,\pi]$, take a label attaining the meridional envelope and consider its path from the root. Write $\alpha_i$ for the successive polar angles and $d_i$ for the plane distances, starting with $\alpha_0=0$ and $d_0=1$. The blocker condition gives
$$
 d_i\ge d_{i-1}\sec(\alpha_i-\alpha_{i-1}).
$$
Indeed the true turning angle is acute and at least the absolute difference in polar angles. At the final label $l$ we have $R(\theta)=d_l\sec(\theta-\alpha_l)$, with the final angle difference also acute in absolute value.

Put $u=\pi/9$. If no path angle reaches $u$, then $\theta<\pi/2+u$ and $R(\theta)\ge d_l/\sin\alpha_l$. Since $T\le4d_l/(3\sin\alpha_l)$, this gives $R(\theta)^4/T\ge 3/(4\sin^3\alpha_l)>6$.

Otherwise let $\alpha=\alpha_i$ be the first angle at least $u$, so $u\le\alpha<u+\pi/2$. We use the following upper bounds $b$ for $1/d_i$ and budgets $k$ for the remaining turns including the final projection.

| First crossing | $b$ | $k$ |
|---|---|---:|
| $i=1$ | $\cos\alpha$, with $\alpha<\pi/2$ | 5 |
| $i=2$ | $(1+\cos\alpha)/2$ if $\alpha\le2u$, otherwise $\cos u\cos(\alpha-u)$ | 4 |
| $i\ge3$ | $\cos(\alpha-u)$ | 3 |

The middle line maximizes $\cos t\cos(\alpha-t)$ over $0\le t\le u$. The last line uses just the most recent turn and $d_{i-1}\ge1$. Jensen on the signed remaining turns, padding by zeros, and the bound $T\le(4d_i/3-\cos\alpha)/\sin\alpha$ now give
$$
 \frac{R(\theta)^4}{T}\ \ge\
 \frac{3\sin\alpha}{b^3(4-3b\cos\alpha)}
 \sec^{4k}\!\left(\frac{\theta-\alpha}{k}\right).
$$
The denominator is increasing for $0\le b\le1$.

The function `verify_orbit_depth` takes the minimum separately on each southern cell, using the same mesh and directed Taylor bounds as the preceding quadrature. For $\alpha$ in cell $i$ and $\theta$ in cell $N+j$, it uses the lower sine and cosine endpoint bounds, the upper $b$ at the left endpoint, and the separation $\max(0,N+j-i-1)h$. All factors are rounded down at scale $10^7$. It includes the no-crossing bound where applicable and permits a cap of 100 elsewhere. Multiplying by the lower $\sin^2(jh)$ and summing times the lower mesh step gives $J(R)/T>8.26$. This contradicts the central section estimate.

### An obstruction independent of transverse tilts

There is a further test for the six-orbit half-turn case. It does not settle that case globally. It can eliminate a whole family at once, even when the central section passes the factor-eight test.

Choose the $x$ direction nonorthogonal to every horizontal normal. Write the constraints as
$$
 z\le1,\qquad |x+b_i y|\le w_i(z)=h_i-g_i z .
$$
Let $L=\max_{g_i<0} h_i/g_i$, $f=\min_i w_i$, and $A(z)$ be the horizontal area. We suppose $h_i>0$, $h_i>g_i$ and at least one $g_i<0$. Put
$$
 M_+=\frac14\int_0^1 zA(z)\,dz,\quad M_-=\frac14\int_L^0 (-z)A(z)\,dz,\quad
 D_i=\int_0^1 zf(z)(w_i(z)-f(z)/2)\,dz .
$$
At $y\ge0$ the length along $x$ is
$$
 \left[\min\left(2f,\ \min_{i<j}(w_i+w_j-|b_i-b_j|y)\right)\right]_+ .
$$
Indeed, the smallest upper endpoint minus the largest lower endpoint is the minimum over ordered pairs of their differences. Interchanging the indices supplies the absolute value. Integrating just the bound from $2f$ and one pair gives $|b_i-b_j|A(z)/4\le f(w_i+w_j-f)$, so $M_+|b_i-b_j|\le D_i+D_j$.

In the negative part put $y=M_+ t$ and use the half-turn for negative $y$. This proves the necessary condition
$$
 \frac{M_-}{M_+}\ge B(w):=\frac12\int_L^0\int_0^\infty (-z)
 \left[\min\left(2f,\ \min_{i<j}(w_i+w_j-(D_i+D_j)t)\right)\right]_+\,dt\,dz .
$$
A centered solid requires $B(w)\le1$. This applies to every choice of the transverse tilts $b_i$ and every admissible section direction $x$.

For a concrete family take
$$
 (g_i)=\frac{1}{1000}(1521,607,139,-274,-804,-1702),\quad e=10001/10000,\quad
 h_1=e(1+g_1^2)/g_1,\qquad h_i=e h_{i-1}(1+g_i^2)/(1+g_i g_{i-1}).
$$
These are successive strict blockers in the $xz$ section, by taking the scalar products of $(1,g_i)/h_i$ with their predecessors starting at $(0,1)$. The section ratio $\int_L^0 z^2 f\,dz/\int_0^1 z^2 f\,dz$ lies between 7 and 8. Yet $B(w)>1.01538$.

This excludes a neighborhood too. Put $c=499/500$ and $m=501/500$. For any affine widths $v_i$ satisfying the same initial positivity assumptions and
$$
 c w_i(0)\le v_i(0)\le m w_i(0),\qquad v_i(1)\le m w_i(1),\qquad
 v_i(cL)\ge c w_i(L),
$$
we have $B(v)\ge(c^2/m)^2 B(w)>1$. In fact $v_i\le m w_i$ on the positive interval. Thus $D_i(v)+D_j(v)\le m^2(D_i(w)+D_j(w))$ by monotonicity of $f(H-f)$ in both variables on $0\le2f\le H$, where $H=w_i+w_j$. On the negative interval $v_i(cz)\ge c w_i(z)$. Restrict the integral defining $B(v)$ to $[cL,0]$ and change variables by $(z,t)\mapsto(cz,ct/m^2)$ to get the claimed factor.

The function `verify_pair_example` checks the numbers with rational arithmetic. It splits the section integrals at all line crossings. For $B$ it clips a rectangle in $(z,t)$ to the polygon on which each affine form is nonnegative and minimal. A single pair gives a finite upper limit on $t$ throughout $L\le z\le0$. Equal forms are counted only once. On each triangle of area $a$, two affine functions $u,v$ with vertex values $u_i,v_i$ have product integral $a((\sum u_i)(\sum v_i)+\sum u_i v_i)/12$. Applying this with $u=-z$ and the minimal form as $v$ gives the certificate.

### Exclusion at every azimuth of the true meridional profiles

The same six numerical widths $w_i=h_i-g_i z$ also give an obstruction under a different convention. Use them as the **true distances from the axis** of the bounding lines of the horizontal section. Allow completely arbitrary horizontal unit vectors $u_i$ and constrain the horizontal coordinate $X$ by
$$
 |u_i\cdot X|\le w_i(z),\qquad z\le1 .
$$
For every bounded such solid, $M_->1.007M_+$. This is independent of blocking. It excludes a neighborhood too. Put $c=999/1000$, $m=1001/1000$ in the preceding perturbation conditions. For the same directions, $M_+(v)\le m^2 M_+(w)$ by containment on the positive part. On the negative part the change $(X,z)\mapsto(cX,cz)$ gives $M_-(v)\ge c^4 M_-(w)$, and $1.007 c^4>m^2$.

#### Bounding every pair of angles

Keep the definitions of $A,f,D_i,L$ with the new widths. Set $M=M_+$ and
$$
 E_{ij}=\int_0^1 zf(z)(\min(w_i,w_j)-f(z))\,dz .
$$
Let $\delta_{ij}\in[0,\pi/2]$ be the acute or right angle between the unoriented lines determined by $u_i,u_j$, allowing zero. Then
$$
 M\sin\delta_{ij}+2(1-\cos(\delta_{ij}/2))E_{ij}\le D_i+D_j .
$$
To see this, work separately at each positive height. Choose the horizontal $x$ direction along a normal attaining $f$. Write $c_i,c_j$ for the absolute cosines of the two normals with this direction. The projected strip widths in the preceding test are $w_i/c_i,w_j/c_j$, the minimum is still $f$, and the absolute difference in slopes is $\sin\delta_{ij}/(c_ic_j)$. Hence
$$
 \sin\delta_{ij}\, A(z)/4 \le f(c_j w_i+c_i w_j-c_i c_j f).
$$
A zero cosine is covered by continuity, taking directions approaching the selected one. The difference between the expression in parentheses and $w_i+w_j-f$ is nonpositive. The decrease is
$$
 (1-c_j)(w_i-f)+(1-c_i)(w_j-f)+(1-c_i)(1-c_j)f.
$$
Now $c_i+c_j\le 2\cos(\delta_{ij}/2)$ by taking the norm of the sum of the two sign-adjusted unit normals. Integrating gives the bound.

If $M\ge30$, choose a fixed frame aligned with the second normal, indexed by 1. Every absolute cosine is then at least $\eta=\sqrt{1-((\max_i D_i+D_1)/30)^2}$. The projected widths lie between $w_i$ and $w_i/\eta$. The projected constants $D_i$ are at most $D_i/\eta^2$ by monotonicity of $f(w_i-f/2)$. In the preceding pair integral substitute $t\mapsto \eta^2t$. This yields $M_-/M\ge \eta^2 B(w)>1.007$ as checked by the program.

#### When the positive moment is smaller

Suppose instead $M_-\le1.007M$. Start with the bound $M\ge0$. At each step given a lower bound $m_0$ on $M$, use the pair inequalities with $m_0$ on the left to bound the projective angles above by $P_{ij}$. Choose signed representatives at angles $\psi_i\in[-\pi/2,\pi/2]$ relative to the second normal. Put $s=P_{1i}+P_{1j}$. Then $|\psi_i-\psi_j|\le s$. When $s+P_{ij}<\pi$, the alternative separation of at least $\pi-P_{ij}$ is impossible, so use $\min(s,P_{ij})$. Call these bounds $U_{ij}$ and put $U_{ii}=0$.

At negative height $z$ and horizontal radius $r>0$ the angular directions are measured modulo $\pi$. Each active strip with $w_i\le r$ permits an interval of half-length $\arcsin(w_i/r)$ about $\psi_i+\pi/2$. Intersect these intervals first on the real line. Their intersection gives a lower bound for the permitted angular measure modulo $\pi$, since its length is at most $\pi$ if any strip is active. Thus a lower bound on $r$ times the permitted measure is
$$
 \left[\min_{i,j}\{r\arcsin(w_i/r)+r\arcsin(w_j/r)-r U_{ij}\}\right]_+ .
$$
Take all active pairs including equal indices, and use $\pi r$ when none are active. Half the integral over $r$ bounds $A(z)/4$ below.

The program rounds widths down, integrates the innermost disk and then takes up to 76 annuli with steps at most one eighth of the current radius apart from integer resolution. It splits also at each strip activation. On a panel choose for each active strip a tangent lower bound
$$
 \arcsin v\ge v/\cos t-(\tan t-t),\qquad 0\le t<\pi/2 .
$$
After multiplication by $r$ these bounds are affine in $r$. Their pairwise sums minus the angle terms have a concave minimum. Interpolate the two endpoint lower bounds linearly and integrate its positive part. Any omitted tail contributes nonnegatively.

For the volume integral split $[L,0]$ into 20 equal pieces. The square root of the section area is concave by the planar Brunn–Minkowski inequality and convexity of the solid. Thus one may interpolate lower bounds on $\sqrt{A/4}$, using zero at $L$. In coordinates $-z=(j+t)|L|/20$ with $0\le t\le1$, the integral of $(j+t)((1-t)a+tb)^2$ over $t$ is
$$
 \frac{4j(a^2+ab+b^2)+a^2+2ab+3b^2}{12}.
$$
The resulting lower bound for $M_-$ divided by $1.007$ improves the lower bound for $M$. After 246 steps it reaches 30, which was already excluded.

The fixed-point scale is $10^8$. The program integrates the positive-height expressions exactly on pieces separated by line crossings and rounds $D_i$ up, $E_{ij}$ down. Machin's identity bounds $\pi$ as before. Bisection only decreases an upper angle bound when the proposed angle violates the inequality even with the degree-seven Taylor lower bound on sine and $2(1-\cos(t/2))\ge t^2/4-t^4/192$. The exact left side increases on the projective range. Angles tested just beyond $\pi/2$ are upper bounds anyway. The tangent table uses $t=j/100$, $0\le j\le156$, with upper and lower cosine bounds of degrees 20 and 18 and an upper sine bound of degree 21. The coefficient of $v$ is rounded down and the subtracted constant up. Any table entry is valid. The choice near the middle of the panel only affects sharpness. Area integrals, square roots and updates are rounded down.

## Exact minimum with more than one nonidentity symmetry

More generally, **15 is the minimum under the single assumption that there are at least two distinct nonidentity Euclidean symmetries**. In particular any example attaining the unrestricted minimum has at most one nonidentity symmetry.

Indeed the symmetry group acts faithfully on the finite set of vertices. Every element fixes the centroid and the outward unit normal to the unique stable face, hence acts on the orthogonal plane. A finite subgroup of the orthogonal group of that plane with at least three elements either contains a rotation of order at least three or contains two perpendicular reflections. To see the latter, in the absence of higher rotations the only possible nonidentity rotation is a half-turn. The product of two distinct reflections is a nonidentity rotation. Thus in this case there is a half-turn and a reflection, and their product is the perpendicular reflection. In space the two mirrors contain the stable normal axis.

The first case needs at least 49 faces. For $n>6$ apply the order-three **comparison** with the same piece budget 16, since $C_n\le C_3$ by monotonicity of $\tan x/x$ on $(0,\pi/2)$ and the proof uses the symmetry only to deduce $B\le C_n A$ and $F=1+nm$. Thus that proof gives $F\ge 1+16n$ for every $n\ge3$, irrespective of divisibility by three. The second case needs at least 15 faces, attained by the 25-vertex example.

For the 15-face result alone there is also a short analytic way to dispense with the first case, independent of the rotation grid calculation. Suppose $n\ge3$ and $F\le14$. Then $m\le4$ and the whole meridian has at most five pieces. Normalize as in the rotation proof and put $M=R(\pi/4)^4$. By monotonicity, $A\le (1+M)/2$. Since $C_n\le3\sqrt3/\pi<5/3$, we get $D=B-A\le (1+M)/3$.

On an interval of length $u$ spanning at most $k$ pieces, integrating the logarithmic derivative bound and using Cauchy gives growth of $R^4$ by a factor at least $\exp(2u^2/k)$. Hence $R(3\pi/4)^4\ge\exp(\pi^2/10)M>(8/3)M$. Integrating $\sin^2\theta\,d(R^4)$ over the middle half gives $D>(5/6)M$. Thus $M<2/3$ and $B\le(5/3)A<25/18$.

On the southern half there are at most four pieces because the root ends before the equator. Consequently $R(\pi/2+u)^4\ge\exp(u^2/2)$. Jensen's inequality for the probability density $\sin(2u)$ on $[0,\pi/2]$ yields
$$
 B\ge\exp\left(\int_0^{\pi/2} (u^2/2)\sin(2u)\,du\right)
   =\exp(\pi^2/16-1/4)>25/18,
$$
a contradiction. The two exponential estimates follow from $\pi>3.14$ and the Taylor sums through degrees four and two at $197/200$ and $9/25$, respectively.

## With symmetry the vanishing-area minimum is 17

Under the same condition of at least two nonidentity symmetries, the least budget for arbitrarily small stable area relative to each other area is **17**. The two cuts applied in the $x$ direction to the 15-face mirror example preserve both mirrors by taking $b=0$. Conversely we prove that with at most 16 faces even the stable fraction of total surface area stays uniformly positive.

By the preceding symmetry reduction a sequence violating this must have two perpendicular mirrors and exactly 15 faces. Put the centroid at zero, use the same coordinates as in the mirror argument, and scale each coordinate separately by the inverse of its maximum absolute value. This normalization commutes with the mirrors and gives both ball bounds used in the compactness argument. Indeed the transformed solids lie in the unit cube. They contain $(0,0,\pm1/3)$ by averaging, convexity and the inclusion of the negative one-third copy. They also contain $(\pm1,0,z_x)$ and $(0,\pm1,z_y)$ for some $|z_x|,|z_y|\le1$. Taking one quarter of any of these points and three quarters of a suitable axial point gives the four horizontal axis intercepts of length $1/4$. The resulting octahedron contains a fixed ball.

Use $a_i,b_i,M,P$ as in the compactness argument and pass also to fixed label permutations under the two reflections. Now $M$ is diagonal. Its vertical entry is positive since the root survives. Again at least three labels coalesce at the projected root. There are at most thirteen distinct nonzero projected labels.

### Full rank

In rank three the centered limit with normals $b_i$ has the two mirrors. Every distinct nonroot facet has a distinct weak blocker. Redundant labels can be kept for this condition. The 15-face mirror lower bound applies also in this weak setting, as follows.

The root is still strictly longest among distinct labels. A negative axial facet cannot occur. Its axial foot would be relatively interior by averaging a relative interior point under the half-turn, which is incompatible with a distinct weak blocker. Use the genuine facets for the meridional envelope. At a putative interior local maximum, a maximizing term must have its maximum there, hence its angle is the angle in question. Take the section direction aligned with this actual facet normal. If the foot strictly violates a constraint the term cannot be maximal. Otherwise the foot lies on the boundary of the facet, since a distinct supporting plane through the foot precludes relative interior. A different genuine facet through this point supplies another term at least as large. Equality in the completed envelope forces its horizontal component to align as well, unless axial. At a local maximum both terms must have zero derivative, and equality of value and derivative makes their polar pairs identical. Alignment then forces the normals themselves to agree, a contradiction. This proves the required monotonicity. In the one-plane argument where every facet normal lies in a mirror, the same reasoning works directly in the chosen section. The positive and negative axial terms from the other mirror are dominated as before. A normal in that other mirror with nonzero horizontal component restricts to a vertical form, whose nonzero value cannot have a stationary point at an interior angle. All subsequent five-profile tests use weak integral comparisons and give strict contradictions. Thus full rank is impossible.

### Loss of one horizontal dimension

Rank one is impossible as before. Suppose rank two and call the lost coordinate $y$. The polygon in the surviving $xz$ plane needs thirteen edges by the angular test. Thus exactly three original labels coalesce at the root and every other label projects to its own distinct edge. In particular every other label has zero $y$ component **before** projection too. Otherwise its reflection in $y=0$ would consume a second label for the same projected edge.

At least one root-cluster label has nonzero $y$ component by boundedness of $P$. The axial root itself has none. The two companions must be reflections of one another in $y=0$, with the same vertical component as the root, and no $x$ component because their projections equal the root. Use the linear change $M^{1/2}$ on the surviving coordinates, retaining the $y$ coordinate. Scale the section to put the root at $z=1$. In these centered coordinates the whole limiting body has the form
$$
 (x,z)\in Q,\qquad |y|\le c(1-z)
$$
for some $c>0$.

By the two-arc argument for $Q$ its radius is increasing on either side from the root to its unique maximum. Reflection in $x=0$ puts that maximum at the opposite pole. Pairing angles $t,\pi-t$ for $0<t<\pi/2$ gives $\int_Q z\,dx\,dz<0$ by polar integration. In particular the vertical first moment of the limiting solid is
$$
 2c\int_Q z(1-z)\,dx\,dz<0,
$$
contradicting centering. This concludes the lower bound.

# Appendix. The twelve-label certificate

## Provenance and changes

The rest of this appendix reproduces the mathematical derivation for the lower bound in [PR #273321](https://github.com/lefttosolve2/open-math-agents/pull/273321), with a location reference adjusted for this combined file. The source of this derivation and the corresponding part of the verifier is [Gavin Lewis (MoistGavin), revision 830c0d1f](https://github.com/MoistGavin/open-math-agents/commit/830c0d1f52b862ca7a6e2f8fbe07cece83f9a9d5), under the repository's [Apache-2.0 license](https://github.com/lefttosolve2/open-math-agents/blob/main/LICENSE). His credits are retained at the end. The present adaptation and the results above were prepared for mikkolaaks0 using OpenAI Codex (GPT-6.3 Astra). The original results and data remain attributable to their authors.

The geometric proof for twelve labels is unchanged. The adaptation runs every original lower test, limits the decompressor's working memory, and retains the verified profiles for use in the thirteen-label extension. It replaces the upper check, adds the new results described above and shortens the running time of the lower tests. Details of the latter changes are as follows.

* Integer powers of two in denominators use right shifts for floor division, including on negative integers. The global scale is $2^{24}$ and the local path scale is $2^{22}$. The half-angle parameter denominator is $2^{12}$. Products of fixed powers give the shifts indicated in the code.
* The tests reuse determinants, endpoint projections, values of the same triangle integrals and other repeated quantities. Extrema over angular intervals still account for stationary directions and both endpoints with outward rounding. The tangent index chosen using a cosine is clamped below as before. Its admissibility is checked at the point of use by the polynomial inequalities.
* For a positive-sector upper bound, a candidate whose two positive endpoint supports are both at most those of an already used candidate can be skipped. Its reciprocal fourth-power integral is no smaller. For negative-sector improvements the summands are nonnegative. One may stop a sum at the current best minimum and cap an improvement at the first integer that suffices to prove the strict inequality. Thus changes to search order and these early exits preserve every required bound.
* The numerical archive supplies candidate choices for the verified inequalities, decoded solely as data. It contains no executable instructions for the Python interpreter. The code checks the full enumerations and rejects any unresolved twelve-label profile before using its comparison on thirteen labels.

### A guide to the computation

The rooted tree counts for sizes four through twelve are 4, 9, 20, 48, 115, 286, 719, 1,842 and 4,766. Adding redundant inequalities reduces the verification to the 4,766 trees of size twelve. Of these, the first projection test rules out 1,319. The arm tests rule out another 3,329 and the path tests handle the remaining 118, with 605 profiles in 46 groups. The order of enumeration makes these counts disjoint. Functions whose names end in 11 are geometric tests retained from an earlier calculation. They apply to any number of labels meeting their hypotheses.

All code is plain Python. The large data literal in the adapted portion of the file is a Base85-encoded XZ archive of numerical choices, decoded with the standard library. Each record has a two-byte big-endian length. The dictionaries bind geometrical descriptors to record numbers starting at zero. The last record contains the path multipliers and tree instructions described below. The verifier reconstructs each partition and checks its inequalities.

## From support planes to a rooted tree

Translate the centroid to zero. Write the solid as the intersection of the half spaces $a_i\cdot x\le1$ of its distinct facets, and $K=\operatorname{conv}\{a_i\}$. The centroid is interior, so these normalizations exist. The perpendicular foot on face plane $i$ is $a_i/|a_i|^2$. Every unstable face in a nondegenerate counterexample must have a foot strictly beyond a different plane, say that of its parent $p$. Consequently

$$
a_i\cdot a_p > |a_i|^2.
$$

The parent has greater norm. Choosing any such parent for each unstable face gives a tree rooted at the unique stable face. Rescale so its normal $e$ has unit length. The counterexample has strict blocking throughout. When a local test relaxes the blocker inequalities to weak inequalities, distinct normals still decrease strictly in norm along each edge away from the root, by the equality case of Cauchy–Schwarz. The program certifies the short and long trees by different methods.

## Centroid restrictions on the polar

Let $s_i(x)=1-a_i\cdot x$. Each $s_i$ has volume mean one. Write $V$ for the volume. On facet $F_k$ put
$$
S_{ki}=\frac{1}{V|a_k|}\int_{F_k}s_i\,dA.
$$
Applying the divergence theorem to $s_i$ times a constant vector, then to $x s_i$, gives $\sum_k S_{ki}a_k=-a_i$ and $\sum_k S_{ki}=3$. In the second identity the term $-a_i\cdot x$ integrates to zero. Thus $-K/3\subseteq K$. We also use $S_{ki}/3\le 2/5$. For any direction $w$, if $A\ge B\ge C$ are the three largest upper estimates for the projections $w\cdot a_k$, and $L$ is a lower estimate for $\max_k(-w\cdot a_k)$, then

$$
6A+6B+3C\ge5L.
$$

Indeed choose the minimizing label $i$. The convex combination for $-a_i/3$ can put at most two fifths of its weight on each of the two largest values.

### Why twelve labels suffice

Suppose there are fewer than twelve faces. Keep the original solid and blocker tree. Adjoin leaves to its root until the tree has twelve vertices. Give each new label a different normal $t e$ with $0<t<1$, avoiding the finite list of original normals. Since $e\cdot x\le 1$ on the solid, each new inequality $t e\cdot x\le 1$ is strictly redundant. Each new label is strictly blocked by the root because $t>t^2$. The normals remain distinct and their norms strictly decrease along the edges. A label need not be a facet from this step onward.

The polar hull stays fixed since $0$ is interior and the segment from zero to $e$ belongs to the hull. All support values, central sections, moments and the centroid are unchanged. Convex representations of $-a_i/3$ can be extended with zero weights on the added labels. For an added normal, express it as a convex combination of the original normals in the hull and average their capped representations. This preserves the coefficient cap. Equivalently the three largest projection upper bounds can only increase, and the actual opposite support is unchanged. The facet integrals and the coefficient argument below concern only the original facets. All subsequent exclusions use only the support bounds, sections, or the labeled tree and its blocking inequalities. Consequently a smaller counterexample would also supply one of the twelve-label cases checked here.

### Why the coefficient cap holds

Here is a version of the argument in Appendix A of PR 224970. For nonnegative affine functions $h=s_k$, $f=s_i$ let $E$ denote volume expectation. By continuity of parallel slices at a facet,
$$
S_{ki}=\lim_{u\downarrow0}\frac{E[f\,1_{h<u}]}{u}.
$$
If it exceeded $6/5$, take $c$ strictly between them. For every sufficiently small $u$ let $g=f(1_{h<u}-cu)$, so $Eg>0$. Choose $N$ so large that $\|g\|_\infty/N<u$.

Apply the two-function [Kannan–Lovász–Simonovits localization lemma](https://www.renyi.hu/~miki/KannanLovSimIso.pdf) in dimension three to $g\pm N(h-1)$. In the interior these are lower semicontinuous, with positive integrals. Extend by zero outside, taking the lesser of zero and the interior lower limit on the boundary. The resulting compactly supported functions are lower semicontinuous, since on the boundary the new value is at most both one-sided lower limits. The lemma states that for two lower semicontinuous integrable functions on Euclidean space with positive integrals there is a segment and a nonnegative affine weight along it such that both integrals against the weight raised to dimension minus one are positive. Here the exponent is two. It crosses the interior. Trim the segment to the body, ignoring its two endpoints. In the resulting probability measure $E_*g>0$ and $|E_* h-1|<u$.

Parametrize in increasing order of $h$ on $[0,1]$. Its minimum $l$ is below $u$ and its maximum exceeds $1-u$. The density and its mean parameter have the form
$$
q(t)=3(1-t+rt)^2/(1+r+r^2),\qquad
m=\frac{1+2r+3r^2}{4(1+r+r^2)},\quad 0\le r\le\infty.
$$
Use the limiting density for the infinite endpoint. Since $h$ is affine, the initial interval where $h<u$ has length at most $um/(1-2u)$. Normalize $E_*f=1$, which is possible since $E_*g>0$. Both endpoint values of $f$ are bounded by four since $1/4\le m\le3/4$, and $f(0)\le 1/(1-m)$.

Uniformly over these densities and normalized affine functions, the product $q f$ has bounded derivative. Hence $E_* g>0$ implies
$$
c \le \frac{m q(0)}{1-m}+O(u)
=\frac{3(1+2r+3r^2)}{(1+r+r^2)(3+2r+r^2)}+O(u).
$$
The fraction is at most $6/5$. After clearing denominators the difference has numerator $3(1-3r^2+6r^3+2r^4)$, positive since $1-3r^2+6r^3$ has minimum $8/9$ on the nonnegative axis. Taking $u$ to zero is a contradiction.

## A section inequality

In linear coordinates $(x,y,t)$ write $Q=P\cap\{t=0\}$. We prove
$$
\int_Q (\max(0,-x))^2\,dx\,dy\le 8\int_Q(\max(0,x))^2\,dx\,dy.
$$
The coordinate $x$ can be any nonzero linear functional on the section. Only a common area factor changes with the choice of the other coordinate.

For $v=(x,t)$ let $H(v,y)$ be the maximum of all the normalized support forms of the solid. It is convex, positively homogeneous and comparable to Euclidean norm. Define
$$
R(v)=\left(\int_{\mathbb R} H(v,y)^{-4}\,dy\right)^{-1/3}
\quad(v\ne0),\qquad R(0)=0.
$$
This is a form of [Ball’s convex body construction](https://pmc.ncbi.nlm.nih.gov/articles/PMC10756892/). Here is a direct proof. Scaling gives positive homogeneity. For $R(v)=R(w)=1$, match the cumulative probabilities of the two continuous positive densities $H(v,s)^{-4}$ and $H(w,s)^{-4}$ by an increasing map $T$. Differentiation gives $T'=(H(w,T)/H(v,s))^4$. If $a,b\ge0$ and $a+b=1$, convexity gives
$$
H(av+bw,as+bT(s))^4\le (a+bT'(s))H(v,s)^4.
$$
Integrating reciprocals with substitution $as+bT(s)$ proves $R(av+bw)\le1$ unless the vector is zero, when the inequality is immediate.

The planar convex body $L=\{R\le1\}$ has centroid zero. For unit $u$ on the circle use $(v,y)=(ru,rs)$, with volume element $r^2\,dr\,ds\,du$. The $v$-moment of the solid is $\int u R(u)^{-3}du/4$, which is three quarters of the first moment of $L$.

For any affine depth on $L$ with minimum zero and maximum $D$, the fraction having depth at least $qD$ is at least $(1-q)^2$ by contracting toward a maximizer. Thus its mean is at least $D/3$. Applying this to all support directions gives $-L/2\subseteq L$. The two radial lengths in any opposite directions therefore differ by a factor of at most two. In $Q$, the substitution $(x,y)=(\pm r,rs)$ makes the two integrals of squared height equal to $R(\pm(1,0))^{-3}/4$. Cubing the radial bound proves the inequality. The constant eight is attained for $-2\le x\le1$, $|y|\le1$, $|t|\le x+2$.

## Bounds on a chain of blockers

For unit direction $u$ and a path from a vertex $a$ to a descendant $b$ at distance $k-1$, multiplying the norm decreases and the final projection gives
$$
u\cdot b\le |a| T_k(u\cdot a/|a|),\qquad
T_k(t)=\cos(\arccos(t)/k)^k
$$
for $k\ge2$. When the left side is positive all angles are acute and sum to at least the angle of $a$ to $u$. Apply concavity of log cosine and its monotonicity. A nonpositive left side already suffices. Use $T_1(t)=\max(0,t)$ for a point itself. The same product without a final projection bounds a descendant's norm from its angle to an ancestor $k$ edges away. The bound is nondecreasing in $k$ since extra zero angles are allowed.

For $k\ge2$ the increasing function $T_k$ is concave. Write $w=\cos(\arccos(t)/k)$ and $C_k(w)=\cos(k\arccos(w))$. Then $T'_k(t)=kw^{k-1}/C'_k(w)$. The roots of $C'_k$ are $\cos(j\pi/k)$ for $1\le j<k$. Pairing opposite roots shows $C'_k(w)/w^{k-1}$ is a positive constant times a product of factors $1-c^2/w^2$ over the positive roots $c$. On $w>\cos(\pi/k)$ this is nondecreasing. Thus rational tangents give certified upper bounds. Their slopes and intercepts are nonnegative. In particular the perspective $rT_k(u/r)$ is nondecreasing in both $u$ and $r$ where $r>0, |u|\le r$.

## Two selected subtrees

The program checks the two-anchor subdivision data before using any descriptor to classify a tree. Each key $(m,j,M,J,e_*,b)$ describes two anchors. For $b=0$ choose two distinct depth-two anchors. For $b=1$ they must share a parent. For $b=2$ the first anchor is at depth three with the second as its parent. Assign the first anchor and all its descendants to the first group. The second group comprises the second anchor and its remaining descendants. Outside these groups and the two anchor parents the maximum depth must be at most $e_*$. Maximum depths within the groups are $m,j$ measured from the root. A multiplicity code of zero allows at most one label per depth. Code three permits arbitrary multiplicity. A code one or two permits that many labels at maximum depth with unrestricted shallower multiplicity.

### Directions and radii

Use coordinates $(z,x,y)$ with unit root $(1,0,0)$. Rotate or reflect so the unit directions of the two anchors have coordinates
$$
b_1=(\cos\theta,\sin\theta\cos q,\sin\theta\sin q),
\qquad b_2=(\cos\theta',-\sin\theta'\cos q,\sin\theta'\sin q).
$$
Their horizontal projections make angle $\pi-2q$ with $0\le q\le\pi/2$. Assign any azimuth to a zero horizontal projection.

For a depth-two anchor $r b_1$, its parent is $(e+v)/2$ with $|v|\le1$ by the root blocker inequality. Its radius satisfies $2r\le\cos\theta+v\cdot b_1$, so write $2r=\cos\theta+\cos\delta$ with $0\le\delta<\pi-\theta$. This gives $v\cdot b_1\ge\cos\delta$. The same reasoning applies to the other anchor. Five scalar intervals for $\theta,\theta',\delta,\delta',q$ therefore cover all configurations.

For a probe $w$ of length $R$ put $f=w\cdot b_1$. On the allowed spherical cap for $v$, the maximum of $w\cdot v$ equals the maximum over $0\le a\le\delta$ of
$$
f\cos a+\sqrt{R^2-f^2}\sin a.
$$
For the minimum use a minus sign and minimize. These extrema also work for the cut unit ball since a maximizing or minimizing point can be taken on the sphere. They are nondecreasing in $f$ and widening $R$ at fixed $f$ widens the bounds. This gives the parent estimates in `Arm.bounds`. A positive lower bound on the anchor projection $rf$ uses the worst horizontal component and largest $\delta$, then the two endpoints of $\theta$. On the region of positive radius, both positive factors are log concave. The directional factor is a sine and cosine combination with second derivative equal to its negative. For the other factor $(\log(\cos\theta+c))''=-(1+c\cos\theta)/(\cos\theta+c)^2\le0$ for $|c|\le1$. Thus the minimum of their product is at an endpoint. If the lower radius may reach zero, the lower projection used is zero. A zero placeholder for a lower estimate is only used to omit a test that needs a positive number.

When the parent is shared, a unit $v$ satisfying both cap inequalities exists. The affine space fixing the two inner products with the original $v$ intersects the unit ball and has dimension at least one. Hence it reaches the sphere. The angle between anchors is at most $\delta+\delta'$. For a cap sum less than $\pi$, `overlap` compares the cosine of its largest possible value to an upper bound on
$$
\cos\theta\cos\theta'-\cos(2q)\sin\theta\sin\theta'.
$$
The code first maximizes $-\cos(2q)$, bounds $\sin\theta'$ in the appropriate direction, and tests both bounds for $\cos\theta'$ in a maximization over $\theta$.

For a depth-three first anchor, its $\delta$ interval instead encodes an independent radius $r\in[0,1]$. The other anchor is its parent. Thus the first radius is bounded by the product of the second radius and the cosine of the angle between anchors. Nonpositive cosine is impossible. The direct $T_3$ bound on the norm from the root also applies. These give `limit` and the bounds used by `Third`.

### Support and section tests

Each subtree supplies upper projections for its parent, its deepest label and its next two deepest labels. For depth $n$ descended from depth two the envelope uses $T_{n-1}$. From depth three use $T_{n-2}$. Unassigned labels use the unrestricted depth bound from the root. For the capped comparison we keep enough copies to bound the three largest projections, repeating a depth estimate when multiplicity permits. Unused slots may overestimate these maxima. The same parent may be counted twice. A missing parent slot in `Third` has zero because the actual parent belongs to the second group. In `support11` the probes have first component $-1$. The root cannot improve the largest three estimates used. A lower estimate in the opposite direction uses the root and the negatives of upper estimates on parent projections.

The section tests use the plane $y=(d/16)z$ and height $H=z+(t/16)x$. In $(H,x)$ coordinates use the rays through $(n-|i|,i)$ for integers $-n\le i\le n$ and their negatives. Consecutive determinants equal $n$. Some probes first align the horizontal axis with the first anchor or opposite the second anchor, including probes with $d=0$. Then one arm uses azimuth zero, the other $2q$, with the signs specified above.

The endpoint of the section along ray $w$ is $w/\max_i(w\cdot a_i)$. For successive rays of heights $u,v$ and positive supports $a,b$ the triangle from zero contributes to the squared height integral
$$
\frac{n}{12}\frac{(ub)^2+ubva+(va)^2}{(ab)^3}.
$$
On the negative side upper support bounds give an inner triangle by convexity. On the positive side use one known linear form with positive lower bounds at both ends. That form remains a lower bound for the support over the whole sector by linearity, giving an outer triangle. Take the best such choice in each sector. Besides the known normals the forms can use their negatives divided by three, which belong to $K$. If no such estimate is available, the section test cannot reject the box. The inequality proved above excludes the box when the negative lower sum exceeds eight times the positive upper sum.

### An improvement when only one label can attain the extreme

Write $H_i$ for the negative support upper estimate at ray $w_i$, and $E_i$ for the estimate without a single deepest label $p$. Wherever $E_i<H_i$ the true support is at most $\max(E_i,p\cdot w_i)$. For each subtree with repeated deepest labels the corresponding improvement is zero. With no label at the deepest allowed level one may use a dummy zero vector in its place.

The function `improve` needs only the interval between the first and last indices with $E_i<H_i$. For at least two such indices, one may move the projected $p$ to increase all interior products while leaving the two horizontal ray products unchanged, until some upper estimate $H_i$ in this interval binds. The interval contains at least one interior ray unless it is a singleton, in which case no gain is used. At a binding index $i$ express $w_j$ using $w_i$ and the adjacent ray $w_k$ toward $j$. The coefficient on $w_k$ is nonnegative. This gives an upper bound on $p\cdot w_j$ via the exact value at $i$ and the estimate at $k$. Combine with $E_j$ and $H_j$. The program takes the minimum gain over possible binding indices. Gains computed independently for the two groups add since their strict improvement sets are disjoint. Each triangle term is a sum of products of nonnegative powers of the reciprocal supports with nonnegative coefficients. Cross terms of simultaneous gains are nonnegative.

### How to check the subdivision

The arm records are written in preorder. In the regular subdivisions used by `replay11`, `replay12`, `replay47` and `replay74`, zero means to bisect a weighted widest interval at the integer midpoint, taking the lowest index on ties. The weights are $(20,20,10,10,14)$ except in `replay74`, where they are $(18,18,30,13,8)$. Function `decision` reconstructs the axis. Other arm records store bisection axes zero to four directly. Both closed children must be checked. In `replay8` and `fringe`, codes 160 to 164 specify the axis for a split at the following two-byte little-endian interior pivot. Other codes from five upwards select a support or section test to recompute. All entries must be consumed. Infeasible radius intervals and incompatible shared parents are discarded directly. Equal descriptors allow interchange of the two anchors, so one can omit boxes strictly in reverse polar angle order.

The angle index $i$ from 0 to $P=4096$ means $2\arctan(i/P)$, with reflection about $\pi/2$ for indices up to $2P$. Thus all endpoint sines and cosines are rational and two angles sum to at least $\pi$ exactly when the indices sum to at least $2P$. The alternate radius coordinate for depth three is $i/(2P)$.

All support bounds use units of $1/S$ for $S=2^{24}$. The minimum of $z\cos a+x\sin a$ uses the endpoints and a possible change of derivative from negative to positive. For the latter use the negative Euclidean norm rounded down. Negation gives the upper bound. Square roots in the cap bounds round upward. A floating estimate in `tangent` proposes a rational $w$ of denominator 1024. Exact positivity of $C'_h(w)$ for $2\le h\le k$ shows $w>\cos(\pi/k)$ by induction on $k$, since all roots but the largest are below the preceding threshold. The derivative and intercept of the tangent are evaluated rationally. Rounding the slope down and adding two units to the truncated intercept covers both errors because the argument is between $-1$ and $1$.

For the projection from a depth-two anchor, `top` bounds $UV/2$ with $U=\cos\theta+\cos\delta$ and $V$ the upper tangent to $RT_k(f/R)$. Besides multiplying independent upper bounds it uses $UV\le(\beta U+V)^2/(4\beta)$ for a chosen $\beta>0$. The linear combination is maximized jointly over $\theta$. For $k=1$ a nonpositive possible projection can always be replaced by zero for the maximum test. In the triangle sums the common factor cancels. Integer division rounds down, an added unit gives an upper bound, and subtracting a unit from a difference of floors is conservative.

### Additional arm tests

The routine `verify11` checks two sets of certificates. All of the sector and barycentric inequalities, angular parametrizations and rounding conventions above still apply. In these tests an aligned horizontal frame may use a nonzero value of $d$. In the first alignment the horizontal directions become $(1,0)$ and $(-\cos(2q),\sin(2q))$, by rotating the coordinates through $q$. The other alignment gives $(\cos(2q),\sin(2q))$ and $(-1,0)$. Each section uses $y=(d/16)z$ in the chosen frame, a plane through the centroid for every alignment and every $d$.

A test may allow extra polar vertices, outside the rooted tree being examined, with the following common upper bound on their projections along $w=(z,x,y)$. Put $r=\sqrt{x^2+y^2}$ and set
$$
D(w)=\max(0,\max(z,3z/2)+2r).
$$
For a residual parameter $e<0$ the ordinary bound on all unassigned labels of depth at most $-1-e$ is increased to its maximum with $D$. This accounts for any number of extra vertices satisfying the bound. The barycentric test uses three copies. The extra vertices need supply no linear *lower* bound. Positive $e$ and zero have the old meaning, with no extra vertices. The function `suffix11` rounds $r$ upward by deriving it from the upper bound on $|w|$ and the exact axial coordinate.

#### One anchor

In `SINGLE11`, each key $(m,j,k,e,t)$ uses one anchor of multiplicity type $k$ with all descendants of depth at most $m$, and assigns unrestricted depth at most $j$ to everything outside its subtree. `Residual11` supplies three copies of the free depth-$j$ bound, plus a zero placeholder. The negative $e$ option allows the same extra vertices as above. In `replay_single11` the horizontal frame is aligned with the anchor and $d=0$. The direction code selects a barycentric test, or just a tilt and subdivision count for a section test. Only two of the five interval coordinates are needed. In the first part they are the polar angle $\theta_2$ of the depth-two anchor and its cap parameter $\delta$. This part covers $\theta_2$ at least the angle indexed by $t$.

* The first two certificates with $t=0$ cover all depth-two anchors. If the maximum depth is at most six, let the long paths be the paths to labels deeper than three. When these paths have a common depth-two vertex, one certificate works if all depths are at most five, and the other works if at most one vertex has depth six.
* For maximum depth six with arbitrary multiplicity and a common depth-three vertex on all long paths, take $t=768$. The depth-two part covers $\theta_2\ge a=2\arctan(3/16)$. For $\theta_2\le a$ the second part uses the common depth-three anchor. The coordinates are now its angle $\theta_3$ and radius $\rho$, with radius index $i$ representing $i/(2P)$. As before, $\rho\le T_3(\cos\theta_3)$. For $\theta_3>a$, the angle between the second and third vectors is at least $\theta_3-a$. Blocking and the second norm at most one then give $\rho\le\cos(\theta_3-a)$. A negative upper bound is impossible. The code also uses this cosine bound when the entire interval is above $a$, maximizing the linear form with coefficients $\cos a,\sin a$. Both ancestors may be included in the free depth-three bound.
* The certificate $(8,2,3,2,2048)$ concerns only the range $\theta_2\ge 2\arctan(1/2)$, or $\cos\theta_2\le 3/5$. It rules out a depth-two anchor with arbitrary multiplicities through depth eight and residual depth at most two. Its use below is before any change of root.

The two-anchor set `DATA11` uses the preceding pair tests with the expanded direction list and the signed residual convention above. The other entries of the descriptors are unchanged. Negative residuals may be used even if there are no extra vertices.

#### Changing the root

The classifier `covered11` tries the original tree and up to two successive deletions of a root with a unique child. After a deletion it uses only tests permitting extra vertices and having depth bound six, measured from the new root. The deleted vertices must be justified by the bound $D$. All tests apply to the original polar body. There is no assumption that deleting a label would preserve the centroid. Normalize the new root $c$ to unit length by common scaling, and take it as the axial direction. Every remaining vertex is a descendant of $c$ or $c$ itself.

For one deletion let $b$ be the old root. Its axial component is $b_z>1$ by blocking. The direction $-c$ has maximum projection at most $T_7(-1)$ from descendants, with negative projections of $b,c$. Since $-b/3$ belongs to the polar body,
$$
 b_z\le3T_7(-1)\le 3/2.
$$
If the transverse part of $b$ is nonzero, write its direction as $u$. In the direction $-c-u$ the projections of $b,c$ are again negative, so
$$
 b_z+|b_\perp|\le 3\sqrt{2}T_7(-1/\sqrt{2})\le3.
$$
Thus $|b_\perp|\le2$, giving the bound $D$.

For two deletions the original tree has a single initial path $b,p,c$ and depth at most eight. Apply the depth-eight certificate above in the original coordinates. Consequently $b_z\ge 3|b|/5$ in the new coordinates, and $p_z>1$. The direction $-c$ gives $b_z,p_z\le3/2$ as before. In the direction $-b/|b|$ both $b$ and $p$ have negative projection by blocking. Hence
$$
 |b|\le3T_7(-3/5)\le\sqrt{5}.
$$
All three numerical bounds on $T_7$ are checked by the same rational tangents as before. Now $|p|<|b|$ implies $|p_\perp|\le2$, and $|b_\perp|\le4|b|/5\le2$. If $b_z\ge1$ both vertices satisfy $D$ immediately. If $b_z<1$ then $|b_\perp|\le(4/3)b_z$, so $b\cdot w\le b_z(z+2r)\le\max(0,z+2r)$. This proves the required bound also in that case.

## The remaining rooted trees

The verifier `verify_paths12` uses the preceding arm tests, the opposite barycentric bound with coefficient cap $2/5$, and the ratio 8 for second moments on central plane sections. Its additional test localizes the ancestors of a marked label by a quadratic form along the blocker path. The tree setup and opposite barycenter criterion follow drdedge's nine-face certificate, [PR 224970](https://github.com/lefttosolve2/open-math-agents/pull/224970).

Write $e=a_0$ for the unit root. For the proof write
$$
T_k(t)=\cos(\arccos(t)/k)^k\quad(k\ge2),\qquad T_1(t)=\max(0,t).
$$
On a path starting at $a$ and ending $h$ edges later at $b$,
$$
w\cdot b\le |w|\,|a|\, T_{h+1}(\hat a\cdot\hat w).
$$
Here hats denote unit directions. This is the cosine-product bound used for the arms. The $T_k$ are nondecreasing in $k$, by inserting a zero turning angle. With the terminal projection omitted, $|b|\le |a| T_h(\hat a\cdot\hat b)$ for $h\ge1$. Thus in direction $-e$, a depth-$d$ vertex has projection at most $T_{d+1}(-1)$. The opposite barycenter criterion gives two tests.

* For the largest three depth bounds $A\ge B\ge C$ on nonroot vertices, $6A+6B+3C\ge5$. This is `initial`.
* Some vertex, called the mark, has $-e\cdot a\ge1/3$. Its depth is at least four. All its ancestors have length at least $1/3$.

From the one-vertex tree through size twelve, `trees` forms all rooted trees by placing a multiset of smaller trees under a root. It orders the children by size and, at equal size, lexicographically. For each tree assigned to a path check try each possible mark. Write $z_i=e\cdot a_i$ on the path to the mark, using subscripts for depths along this path. In mode zero choose the root-coordinate cutoffs $c_i$ given in `collect12`. Modes one and two replace some coordinates by angles as detailed below. The first label after the root has $z_1\ge |a_1|^2\ge1/9>c_1=\lfloor S/10\rfloor/S$. The mark has negative root coordinate. There must be a first depth $k\ge2$ where $z_k\le c_k$. If fewer thresholds than path vertices are specified, the last threshold equals 1. Hence the tests only need to consider the listed depths. Prior vertices have $z_i\ge c_i$. Thresholds are arbitrary choices for the cover and need no optimality property.

Fix an anchor $b=a_k$ at this crossing. For each vertex, `lab` records a pair $(i,j)$ where $a_i$ is its last common ancestor with $b$, and $j$ counts edges from $a_i$ to the vertex. Retain the entire multiset of pairs. The tests only use this multiset, the chosen cutoffs, and the maximum distance to a possible mark. Thus `collect12` groups cases with identical profiles. For a group it takes the largest marked depth since this only enters the necessary reach test through a $T_k$ that increases with $k$.

### Bounds along a path

Fix $k$ and write $b=r(\cos\theta,\sin\theta,0)$ in a meridional coordinate system with $e=(1,0,0)$. When $b$ is parallel to $e$, use any such meridian. One box bounds $\theta\in[0,\pi]$ and $r\in[1/3,1]$. A box can be discarded if $r>T_k(\cos\theta)$ throughout, or if $3rT_{d-k+1}(-\cos\theta)<1$ throughout for marked depth $d$.

A bound using the fixed endpoints can enclose the internal vertices in balls. Take $0<q\le1$ and form $d_0=0,d_1=1,d_{i+1}=2qd_i-d_{i-1}$, requiring $d_1,\ldots,d_k>0$. Set $y_i=q^{-i}a_i$. The blocker inequalities imply
$$
\sum_{i=1}^k(y_{i-1}\cdot y_i-q|y_i|^2)\ge0 .
$$
For fixed endpoints, the negative quadratic term on the $k-1$ interior variables has tridiagonal matrix $T$ with diagonal $q$ and neighbors $-1/2$ in every coordinate. Its leading determinant of size $m$ is $d_{m+1}/2^m$, by expansion along the last row, so $T$ is positive definite. Cofactors give $(T^{-1})_{ii}=2d_i d_{k-i}/d_k$. The critical equations give the maximizing points $\bar y_i=(d_{k-i} e+d_i y_k)/d_k$. Substitution gives the maximum
$$
V=\frac{d_{k-1}+2e\cdot y_k-d_{k+1}|y_k|^2}{2d_k}.
$$
By completing the square, the deviations from the maximizing points have total $T$-energy at most $V$. Cauchy–Schwarz in this quadratic form gives
$$
|a_i-q^i\bar y_i|^2\le q^{2i} V\,2d_i d_{k-i}/d_k.
$$
Each choice of $q$ supplies a necessary ball. `Bounds` bounds $|a_i|$ and projections onto probes $w=(z,x,0)$ from these balls, sometimes keeping just a subset. For a tag $(i,j)$ with $j>0$, it bounds projection by applying the cosine-product bound from $a_i$ and independently from the root. When estimating a maximum, `shorten` may omit a tag $(i,j)$ if another $(i',j')$ satisfies $i'\le i$, $j'>0$, $i'+j'\ge i+j$. The latter bound applies to every descendant of $a_{i'}$ through $j'$ edges by monotonicity. The capped barycentric test always keeps multiplicities.

### Using the first crossing

Let $a=a_i=(u,v,\ldots)$ be $h=k-i\ge1$ edges before $b$ and let $M$ be an upper bound on $|a|$. The tangent bound at $1$ gives
$$
a\cdot\hat b\ \ge\ h|b|-(h-1)M.
$$
For $h=1$ this is the blocker inequality. For $h\ge2$ use $T_h(t)\le(h-1+t)/h$. For any $w=(z,x,0)$ with $x\ge0$,
$$
(w\cdot a)\sin\theta\ \ge\
(z\sin\theta-x\cos\theta)u+x\left(hr-(h-1)M\right).
$$
Bound the right side below by minimizing the angular factor and using $u\in[c_i,M]$. Divide a positive lower bound by the upper sine, or a nonpositive one by the positive lower sine when available (either sine gives zero if the numerator is zero). When the sine lower bound vanishes, omit the test for nonpositive numerators, except for a zero numerator with $x=0$. In that exceptional case the zero lower bound is valid since $z\ge0$: if $z<0$ the nontrivial angular interval contains an angle with positive sine, producing a strictly negative numerator bound. For the division with positive numerator the true sine is necessarily positive by the displayed inequality. For negative $x$ apply this argument to $-w$. Function `Crossing.chain` intersects these bounds with the ball estimates and $|v|\le\min(M,\sqrt{1-c_i^2})$.

For $(i,j)$ with $0<i<k$ and $j>0$, `off` also applies the cosine-product bound from $a_i$ using a partition of its possible polar angles in $[0,\pi/2]$. For each closed interval, an upper bound $C$ on its cosine gives $|a_i|\le T_i(C)$. Omit the interval if $C\,T_i(C)<c_i$. Bound $w\cdot\hat a_i$ above by maximizing $z\cos\alpha+|x|\sin\alpha$ on the interval. Take the greatest remaining upper bound. This permits all azimuths. Assigning 0 if no interval remains is safe because that case is impossible.

### Direction and section tests

For direction $w$ let $M(w)=\max_i w\cdot a_i$. The possible lower bounds on $M(w)$ come from root and path vertices, and also their negatives divided by three since $-K/3\subseteq K$. `captest` takes the three largest upper bounds $A,B,C$ on projections in direction $w$ and a lower bound $L$ on $M(-w)$. It requires $6A+6B+3C\ge5L$.

Function `tailcap` takes the direction $-\hat b$ and divides the support values by $r$. This gives $T_{j+1}(-1)$ as an upper bound for a tag $(k,j)$. For earlier $i$, use the tangent bound just proved to bound $-\hat b\cdot a_i$ (for $i=0$ use $-\cos\theta$), followed by the $j$-step bound, and independently the full path from $e$. These nonnegative upper bounds can be divided by the lower radius. The opposite support divided by $r$ is at least $\max(1,\cos\theta/r)$.

For the section test take $H=z+tx/16$. Probe the rays through $(16(n-|i|)-ti,16i)$ for $-n\le i\le n$, and their negatives. Consecutive determinants all equal $256n$. For one consecutive pair write $u,v$ for the nonnegative heights $|H|$ on the unscaled probes and $a,b$ for positive supports. As in the arm proof, omitting the common determinant divided by 12, the triangle contributes
$$
\frac{(ub)^2+(ub)(va)+(va)^2}{(ab)^3}.
$$
On the positive side, apply the same linear support lower bound at both endpoints of the sector to obtain an outer triangle, and take the best such bound per sector. If none works, skip this test. On the negative side, separate upper bounds on the two supports yield an inner triangle by convexity. A lower negative sum exceeding eight times the upper positive sum excludes the box.

The strengthened section test for the path argument appears below under “Two exposed labels on the negative side”.

The recursive test starts with the whole angle and radius range, bisecting into both closed children whenever some profiles remain. It stops successfully only after all profiles are excluded. Compressed bytes specify which direction and moment tests to try at nontrivial nodes in preorder. Every enabled test is re-evaluated with exact bounds. Missing instructions, unused instructions, and unresolved profiles raise exceptions.

### Integer rounding

All decisions in `verify_paths12` use integers or rational numbers. The scale is $S=2^{22}$. Angles use the same rational half-angle parametrization as the arm proof. The extrema of $z\cos\theta+x\sin\theta$ are bounded using the endpoints, with the negative full norm rounded down if the derivative switches from negative to positive, and negation for the upper bound. Each cosine-product tangent is evaluated at $q=j/512$ with the above positivity check on $d_i$. The Chebyshev cosine value is $d_{k+1}-qd_k$ and the slope is $q^{k-1}/d_k$. Slopes and intercepts are nonnegative. Flooring the scaled slope and increasing the floored scaled intercept by two covers both errors for inputs in $[-1,1]$. Thus `upper` can use independent upper bounds on norm product and dot product, clipping the latter to the allowed interval. The first argument $k=1$ uses the positive part directly.

For the ball estimate, let
$$
D=d_{k-1}+(2/q^k)\,r\cos\theta-(d_{k+1}/q^{2k})r^2.
$$
`green` floors the three coefficients in units of $1/S$. The angular upper cosine replaces $\cos\theta$ in the linear term, rounding the product upward. The scaled quadratic maximum is attained at an endpoint or an interior stationary point checked exactly. Each coefficient error costs at most one unit as $0\le r\le1$ and the upper cosine is at most $1+1/S$. The latter excess, if present, only increases the unrounded linear term. The added seven units cover all three errors and the final floor. The nonnegative multiplier $q^{2i}d_i d_{k-i}/d_k^2$ of $D$ in the squared radius rounds upward. The two coefficients expressing the center as $Ae+Bb$ round down, moving the center by at most $2/S$. Adding four units to the floored square root covers that displacement and the root rounding. `rmax` uses $|Ae+Bb|^2=A^2+2AB\,e\cdot b+B^2r^2$ rounded upward, then adds the enlarged radius. Lower projections round down and upper projections round up. Finally `value` floors $S^2$ times the triangle expression for unscaled supports, implemented by multiplying by $S^6$ with scaled supports. Adding one gives an upper bound.

### Angle cuts along longer paths

The functions `verify12` and `verify_cut12` use the same moment and barycentric tests. The following describes the geometry of their additional subdivisions. An angle specified by an integer index $u$ means the one given by `point(u)`, in particular $2\arctan(u/4096)$ for $0\le u\le4096$. All thresholds below are in these indices.

If a marked path has normals $a_i$, let $\theta_i$ be the polar angle of $a_i$ about its unit root. We can use $a_k$ instead of the usual depth-two anchor. Its depth-$m$ descendants including the anchor itself have the bound
$$
 |a_k|\, |w|\, T_{m-k+1}(\hat a_k\cdot\hat w).
$$
As a result, the `Third` class with length parameter $m-k+3$ works at any of the depths used below. The ancestral vertices are included separately in the residual bound. For $k=1$ the radius is at most $\cos\theta_1$. For $k\ge3$ it is at most $T_k(\cos\theta_k)$. At $k=2$ we continue to use the original cap parametrization.

Suppose also $\theta_{k-1}\le a$, with $a<\pi/2$. For $\theta_k>a$ we have $|a_k|\le\cos(\theta_k-a)$ by blocking. For $\theta_k\ge2a$ and $k\ge3$ we use the stronger
$$
 |a_k|\le \cos(a/(k-1))^{k-1}\cos(\theta_k-a).
$$
Indeed, writing $u=\theta_{k-1}\in[0,a]$, the angular decrease through the first $k-1$ steps gives the same expression with $u$ in place of $a$. On the interval where the last cosine is positive the logarithmic derivative is $-\tan(u/(k-1))+\tan(\theta_k-u)$, nonnegative since $\theta_k\ge k a/(k-1)$. No feasible configuration can have that cosine nonpositive. The routine `limit12` implements these bounds, using the stronger one only if the box is entirely in the indicated range. A negative projection upper bound leads to exclusion of positive radii. As usual, every angular tangency is evaluated by rational bounds.

#### Pair and path certificates

For ordinary pair tests with residual depth $e\ge0$, `PAIR12` uses the earlier descriptors. In the $e=4$ test the residual vertices must include at most one vertex of depth four, and at most two of depth at least three. Hence the top three upper estimates for residual labels can use depths $4,3,2$. In the split $6,4$ test, the first subtree starts at depth two and all its deeper labels must have one common depth-three ancestor. The two records divide at $\theta_2=768$. In the low-angle record the first anchor changes to that depth-three label, so its original first two ancestors are included in the free depth-two bound. Each pair of equal arm descriptors has the original ordering symmetry.

The keys in `GAP12` are $(m,k,M,t,u,L,e)$. The selected path anchor is at depth $k$, has angle at least $t$, and if $k\ge3$ its immediate predecessor has angle at most $u$. Within its subtree the maximum depth is $m$ with multiplicity code $M$. When $M=0$, it suffices that there be at most one vertex of depth $m$ and at most one of depth $m-1$. All others then use depth $m-2$ or less, so the top three estimates still work. The test aligns the meridian with the anchor and applies the specified direction or tilt in that frame. The ordinary remaining labels are covered by the list $L$, while a negative $e$ supplies an additional bound for deleted labels explained below.

Each group $(i,d,w,s)$ in $L$ bounds labels of depth at most $d$, with at most $s$ labels at depth $d$ if $s<3$. With $i=0$ it uses the usual free depth bound. Otherwise all these labels descend from the path vertex at depth $i$ with polar angle at most $w$. In any probe direction $v$ this ancestor's unit direction has dot product at most
$$
 f=\max_{0\le\theta\le w}\bigl(v_z\cos\theta+|v_\perp|\sin\theta\bigr)
$$
and its length is at most one. Thus the directional estimate can be reduced to $|v|T_{d-i+1}(f/|v|)$ if smaller. For $d=i$ this uses the nonnegative part. The same rules apply to positions assigned depth $d-1$. The top three bounds from all groups are sorted together. For the improvement step, all groups after the first allow arbitrary multiplicity, so an improvement from deleting one position can occur only if the first group has a single possible deepest vertex and its estimate strictly exceeds all the others. It is the same label on every affected ray.

In `walk12` take a path of depth seven. Write $X_i$ for the depth multiset of labels outside the subtree rooted at the path's $i$th vertex, counting its ancestors as outside. The test requires $\max X_4\le5$ and one of the following alternatives.

1. $\max X_2,\max X_3\le3$ with at most one three in $X_2$.
2. $\max X_3\le3$ with at most two threes in $X_3$. Depths six and seven have at most one label each in the whole tree.
3. $\max X_2\le2$, $\max X_3\le4$ with at most two fours in $X_3$. Depths six and seven have at most one label each in the whole tree.

Take $b=1088$ for the first two alternatives and $b=896$ for the third. First use the anchor at depth two if its angle is at least $b$. Otherwise use depth three if its angle is at least $768$. Otherwise use depth four. In the second step of alternative 1 every additional depth-three label outside the new subtree descends from the previous depth-two anchor and can use its angle bound. The same holds for depth-four labels in the second step of alternative 3. In the last step any outside depth-four or depth-five label comes from the depth-two or depth-three anchor. The three groups allow arbitrary depth three, depth four from the depth-two anchor at angle at most $1088$, and depth five from the depth-three anchor at angle at most $768$. These groups cover all the stated cases.

#### Bounds on deleted ancestors and their other children

As before, no vertex is actually removed from the convex body. Normalize the new root $c$ to unit length and use it as the axial direction. Write $E$ for the original root after rescaling. With two steps denote the intermediate label by $p$. In both cases the earlier polar angles are measured against $E$. If the angle between $E,c$ is bounded by $a$, then
$$
 |E|\le E_z\sec a,\qquad |E_\perp|\le E_z\tan a.
$$
Let $h$ be the maximum permitted depth below $c$. Other than the old ancestors we allow direct children of $E$, and in some two-step cases also direct children of $p$. These have depth at most two in the original tree, hence projection at most $|E| T_3(-1)=|E|/8$ in direction $-\hat E$. The old ancestors have nonpositive projection there by blocking. The projection of $-E/3$ is larger than the bound for these side labels, so
$$
 |E|\le 3T_{h+1}(-\cos a).
$$
Similarly in direction $-c$, any such side label with parent $b$ has projection at most $(|b|-b_z)/2$. Here $|b|\le|E|$, $E_z\ge\cos a$ since $|E|\ge1$, and $p_z>1$ when present. With one step $E_z>1$.

The code `facts12` uses the following angle and numerical bounds, with all displayed terminating decimals exact. A dash signifies no side labels.

| Steps | $h$ | angle cutoff $a$ | $|E|$ preliminary | $\sec a$ | $\tan a$ | side parents |
|---|---|---|---|---|---|---|
| 1 | 5 | 1088 | 1.66 | 1.153 | .580 | $E$ |
| 1 | 6 | 1472 | 1.94 | 1.297 | .826 | – |
| 1 | 6 | 1184 | 1.85 | 1.184 | .632 | $E$ |
| 2 | 4 | 768 | 1.34 | 1.073 | .390 | $E,p$ |
| 2 | 5 | 1088 | 1.66 | 1.153 | .580 | $E,p$ |

The preliminary bounds put every allowed side label's projection in direction $-c$ below $T_{h+1}(-1)$, or below the rational upper estimate for it. Thus the projection of every old ancestor on $c$ is at most three times that estimate. For $h=5$ and $6$ we get $1.27$ and $1.45$ respectively. For $h=4$ we only need the case of at most two labels at depth four. Side labels have projection below $1/4$ in direction $-c$. The three largest projections are consequently bounded by two depth-four estimates and a depth-three estimate. Their capped average is below $1/3$, impossible. The high-angle alternative for this case uses a depth-two anchor under depth limit six, with all other labels at most depth two.

For a probe $(z,x,y)$ set $g=\sqrt{x^2+y^2}$ and $r=\sqrt{z^2+g^2}$. The negative parameters in `suffixX` implement the following bounds.

* Parameters $-1,-2$ concern only the deleted root $E$ with one step. For $h=5,6$, respectively, the bounds are $D=\max(z,1.27z)+.74g$ and $D=\max(z,1.45z)+1.20g$. These apply to the pairs of simple arms $5+5$ and $6+4$ at $c$. Parameter $-3$ also allows side children of $E$ for $5+4$ when $h=5$. Their parent has norm at most $1.27\cdot1.153<1.47$, giving the extra upper bound $(1.47r+D)/2$ by the blocker ball. The high-angle tests at the original depth-one anchor use depth limits six and seven, with at most depth one outside.
* Parameter $-4$ applies to two steps with $h=5$ and side children only of $E$. Here $|E|\le1.47$ and $|p_\perp|\le\sqrt{1.47^2-1}<1.09$. Both deleted ancestors are bounded by $\max(0,\max(z,1.27z)+1.09g)$, using $|E_\perp|\le.580 E_z$ if $E_z<1$. For a side child the blocker ball gives the sharper bound $1.27(1.153r+z+.580g)/2$ by factoring out $E_z$. This also dominates the free depth-one estimate $(r+z)/2$ for any additional child of $c$. The pair tests use maximum depths five and three with any multiplicities, or simple arms five and four. The original high-angle test uses the depth-two anchor with depth limit seven, allowing at most depth three and at most one third-level vertex outside.
* Parameter $-5$ allows side children of either $p$ or $E$ with two steps and $h=5$, assuming at most one vertex each of depth five and four below $c$. For projection on $-c$, a side child of $p$ is bounded by $(1.47-1)/2<1/4$ and one of $E$ by $1.27(1.153-1)/2<1/4$. The capped barycentric estimate therefore bounds $E_z,p_z$ by $1.08$ using descendant depths $5,4,3$. This gives $|E|,|p|\le1.25$ and $|p_\perp|\le.75$. Set $D=\max(z,1.08 z)+.76 g$. For the deleted ancestors the upper bound is $\max(0,D)$. For a side child use $(1.25r+D)/2$ with the **unclipped** $D$. For $p$ and for $E$ when $E_z\ge1$, the separate bounds on norm and projection suffice. When $E_z<1$ we have $E\cdot w\le E_z(z+.580 g)\le\max(0,D)$. For a side child keep the norm and projection together. Then $|E|r+E\cdot w\le E_z(1.153r+z+.580g)\le 1.153r+z+.580g\le1.25r+D$, since $r\ge|z|$ makes the bracket nonnegative. A direct child of $c$ satisfies the same upper bound since $r+z\le1.25r+D$. This covers the simple pair $5+3$ and allows additional children of $c$. The high-angle test is as for $-4$.
* Parameter $-6$ concerns the simple pair $6+3$ after one step with angle bound $1184$. Any other children of $E$ have projection on $-c$ bounded by $1.45(1.184-1)/2<1/4$. The three largest estimates are bounded by descendant depths $6,5,4$, so the capped barycentric test gives $E_z\le1.30$. Use $\max(0,\max(z,1.30z)+.83g)$ for $E$ and $1.30(1.184r+z+.632g)/2$ for its other children. The original high-angle depth-one test uses the unique highest two levels, of depths seven and six. In the new coordinates the long arm is tested at its second anchor for angles at least $640$, otherwise at its third anchor. In the latter case the old upper bound still applies to deleted labels, and the free group allows one depth-three label and any number of depth two outside the anchored subtree.

The classifier `covered12` checks the tree assumptions explicitly. For overlapping groups it suffices that every label can be assigned to a valid group. Every upper bound on extra labels can be repeated three times. Projections are rounded in units $1/S$ as before, and the transverse length $g$ is bounded above from the upper estimate for $r$ and the exact $z$.

### Low-angle regions of the two remaining arm pairs

The two remaining rooted trees of depth at most seven have two simple arms. The first two records of `verify_cut12` exclude $6+5$ whenever either second angle has index at most $672$. For $7+4$, `replay47` excludes the region where the short arm has second index at most $580$ and the long arm at least $944$. In all three tests the arm with small second angle uses a depth-three anchor, with the first two vertices included in the free depth-two group. The other arm uses an ordinary depth-two anchor. The second angle and radius bound are as in `limit12`.

It remains to explain `replay74`, which excludes $7+4$ whenever the long arm has second index at most $944$. In the long arm put $a=2\arctan(944/4096)$. Up to third angle index $1664$ apply the same test. For the higher range, the code verifies the endpoint is at least $3a/2$. It compares cosines by squaring the positive sides using
$$
 \cos(3a/2)=\frac{4096\cos a-944\sin a}{\sqrt{4096^2+944^2}} .
$$
Writing $\theta$ for the third angle, the derivative argument for `limit12` shows that the radius of the depth-three anchor has the form
$$
 \rho=t C\cos(\theta-a),\qquad C=(1+\cos a)/2,\qquad 0<t\le1 .
$$
An interval entirely at $\theta\ge a+\pi/2$ is impossible. Otherwise the radius index now bounds $t$, scaled by $2P$.

The `ReducedArm` bounds use this representation. For a positive lower estimate on the third normal's dot product, take the lower endpoint of $t$ and the lower horizontal contribution, then minimize the product of the two positive trigonometric factors at the angular endpoints. Both factors are log-concave wherever positive and the bound is omitted when positivity fails. For an upper estimate along a ray, write $f(\theta)$ for the dot product of the anchor's unit direction with the ray, $r$ for the upper ray length, and $(A,B)$ for the scaled tangent coefficients as before. Apart from positive constants the result must bound
$$
 \cos(\theta-a)\, (A r+B f(\theta)).
$$
One estimate multiplies separate upper bounds. For any positive integer $b$, another upper bound is
$$
 \frac{1}{4b}\left(A r+\max_\theta(B f(\theta)+b\cos(\theta-a))\right)^2.
$$
This follows by squaring the difference, and it is safe to replace a negative parenthesis by zero because the two factors on the feasible set are nonnegative. The maximizing linear trigonometric expression uses the same endpoint and derivative tests. In code $b$ is `beta`, chosen by dividing the upper bound for the second factor by the upper bound for the first. The choice need only be positive. The other arm, projections, sector sums and improvements are unchanged.

### Additional depth-eight certificates

The numbering of angles, the free bounds and the residual group conventions are as in the earlier angle cuts. The tests are in `verify8`. Here `covered8` includes the cases of `paired8`, which also require the separate central dual verification.

#### One first child

Suppose the unique first child is $c$. Consider the following two cases.

1. The tree at $c$ is a pair of simple paths of lengths seven and three. In the classifier this follows from eleven labels including $c$, maximum depth seven, and two children with no later branching.
2. There is a path at $c$ of length seven for which all labels outside the subtree through path position $i$ have depth at most $i$ relative to $c$, for $i=2,3,4$.

Take respectively the first-angle cutoffs $1490,1600$. The first two records in `PATH8` exclude the high alternatives, including all descendants of $c$ and allowing depth one outside. In the low alternatives normalize $c$ to unit length as before. The deleted root $E$ has $E_z>1$. In case 1 the capped barycentric test looking down the axis bounds $E_z$ by
$$
 \frac35(2T_8(-1)+2T_7(-1)+T_6(-1))\le 1.48.
$$
In case 2 use $3T_8(-1)\le1.60$. Multiplying by the corresponding tangent bound gives $|E_\perp|\le 1.25,1.50$, respectively. The checks are in `facts8`, and `Gap8` adds three copies of the resulting upper projection bound for $E$, clipped below by zero, to the residual list.

In the new frame, test the long path's second angle against $1110,1200$ respectively. Use this anchor above the threshold. Otherwise use depth three if the third angle has index at least $768$, else depth four. In case 1 the depths outside the anchor subtree are at most three, with only one possible three except in the depth-four test. In case 2 any outside label of depth three in the second test or four in the third test comes from the preceding anchor with its indicated angle bound. Other outside labels have depth at most two or three respectively. These are the records with last parameters $-7$ and $-8$.

#### Two marked paths

There are simple arms of lengths eight and three, either disjoint away from the root, or sharing their first vertex and accompanied by one more direct child of the root. The classification requires twelve labels, depth eight, two labels at depth three, and two separate simple subtrees rooted at depth two, with all other labels of depth at most one. A shared first parent can be counted twice. The additional child is bounded by a free depth-one estimate.

When the short second angle has index at most $700$, test the long path at depth two if its second angle has index at least $1336$, else depth three if the third angle reaches $1120$, else depth four if the fourth reaches $768$, and depth five otherwise. In the first three tests the short terminal uses the residual group $(2,3,700,1)$ based on the **short** second angle, with free depth two for other short labels. For depth four the long third vertex is covered by $(2,3,1336,3)$ based on the **long** second angle. For depth five all outside labels of depth at most three are free, and the long fourth vertex descends from its third vertex with angle at most $1120$.

Now take the short second index at least $700$. If the long second index is at least $1610$, use `check11` with parameters $(3,8,0,0,1,0)$, ignoring any constraint that the two first parents coincide. The only region omitted by `zone8` satisfies the following inequalities in angle indices. The half-azimuth parameter is $q\le864$, the short and long second angles are $a\in[700,3584]$ and $u\in[1610,3584]$, their respective cap angles $d,v$ are at most $1408$, $a+d\le4320$, and $u+v\le4224$. In addition $u\ge1740$ for $q>500$, and $u+v\le4140$ for $q\ge640$. This omission requires the central dual test. Here and in the next test a non-midpoint subdivision carries its pivot as two little-endian bytes, with the strict interior check in `replay8`.

For the remaining long second indices at most $1610$, use the long third anchor when its index reaches $1088$. Below that, switch to depth four at fourth index at least $768$, or to depth five otherwise. The depth-four test permits one free depth-three label (the short terminal), with the long third vertex covered by $(2,3,1610,3)$. The depth-five test reuses the previous depth-five certificate because $1088\le1120$.

#### The long third anchor

Let $a$ be the actual angle with index $1610$, $e$ the unit root, $p$ the long second label, and $b(t)=e\cos t+u\sin t$ with $u$ the unit horizontal direction of the third label. Its angle is $t$ and its radius is $\rho$. Put $C=(1+\cos a)/2$. Maximizing over the second angle $s\le a$ gives the support function for $p$ in unit directions of polar angle $t$,
$$
 F(t)=\max_{0\le s\le a}\cos^2(s/2)[\cos(t-s)]_+
 =
 \begin{cases}
 \cos^3(t/3),&t\le3a/2,\\
 C[\cos(t-a)]_+,&t\ge3a/2.
 \end{cases}
$$
The maximum follows by the logarithmic derivative argument for the earlier angle cut. Blocking gives $p\cdot b(t)\ge\rho$, so write $\rho=\lambda F(t)$ with $0<\lambda\le1$. The long radius variable in this branch indexes $2P\lambda$. Boxes past $a+\pi/2$ are impossible. The test `outer8` compares against $3a/2$ by squaring the cosine formula, using its checked positive numerator. For $t<3a/2$ the lower cosine in `size8` is verified by $4x^3-3x\le\cos t$ on the increasing branch $x\ge1/2$. Upper cosine-cube bounds use the earlier tangents.

On its positive interval $F$ is decreasing and log-concave. The two formulas have equal logarithmic derivatives at the junction. For lower third-label projections the endpoint rule therefore applies as in the earlier reduced-arm test, with zero used only where the lower bound is omitted. For upper descendant projections use the same product and squared-sum bounds with $F$ in place of the former cosine factor. Use the exact linear trigonometric expression for $F$ if the whole interval starts at or beyond $3a/2$, restricted to feasible angles. Otherwise bound $F$ by a tangent for $T_3(\cos t)$ on the entire interval. The three highest descendant estimates correspond to $T_6,T_5,T_4$.

Two more bounds on $p$ enter `Anchor8`. First, $|p|\le1$ and $p\cdot b(t)\ge D$, where $D$ is a nonnegative lower bound on $\rho$. For a direction $w$ of length $r$ and $h=w\cdot b(t)$, the support of this spherical cap is $r$ if $h\ge Dr$, otherwise
$$
 Dh+\sqrt{(r^2-h^2)(1-D^2)}.
$$
This follows by maximizing the component along $b(t)$ and the orthogonal component in the unit ball. It is nondecreasing in $r,h$ on the valid domain. Negating the probe also gives a lower bound.

Second, let $t_0$ be the angle at the left box endpoint. Only for $t_0>a$ use the additional restriction
$$
 p\cdot b(t_0)\ \ge\ \lambda C\cos(t_0-a).
$$
Indeed $p\cdot b(t)\ge\lambda C\cos(t-a)$, and
$$
 (p\cdot b(t_0))\cos(t-a)-(p\cdot b(t))\cos(t_0-a)
 =\sin(t-t_0)\big((p\cdot e)\sin a-(p\cdot u)\cos a\big)\ge0
$$
by the polar angle restriction on $p$. The needed cosines are positive. For any $g\ge0$ and lower bound $L$ on the right side,
$$
 p\cdot w\le |w+g b(t_0)| F(\angle(e,w+g b(t_0)))-gL,
$$
with zero substituted for the first term at the zero vector. The function `cap8` takes several nonnegative multipliers in each selected direction. It rounds the axial and transverse components of the shifted vector upwards, which is valid because all candidate second labels have nonnegative axial coordinate and the support maximum aligns their horizontal part. It also rounds the resulting length $U$ upwards at fixed axial coordinate $Z$, thus increasing the transverse length to $\sqrt{U^2-Z^2}$. The same rule at $-w$ supplies lower bounds. The long first vertex, along with any extra first-level label, uses the ordinary free depth-one bound.

## A separable test for two long arms

This test applies to $(p,11-p)$ with $p=3,4,5$, where the lengths count non-root labels. For $p=3$ it also permits the two depth-one labels to coincide and an extra arbitrary depth-one label. Upper estimates may count a common label twice. For $p=4,5$ the test applies after the low-angle tests above. The function `covereddual` accepts only two simple arms meeting at the root, of the two stated lengths, for these last two cases.

The remaining parts of parameter space are split into outer and central regions. The outer proofs in `fringe` for $p=4,5$ use the previous geometric tests with the same bisection format. In addition a byte $160+i$ gives an interior integer split of coordinate $i$ read in little-endian order from the next two bytes. The initial lower angle indices of the short and long arms, respectively, are $(580,944)$ for $p=4$ and $(672,672)$ for $p=5$. `zone` lists all the restrictions for bypassing an outer test. The outer tests for $p=3$ are specified separately. What follows proves that the central regions can all be discarded.

### Splitting the loss in the negative integral

Write $s=+1$ for the short arm and $s=-1$ for the long one. The coordinates of the unit depth-two direction are $(\cos\theta,s\sin\theta\cos q,\sin\theta\sin q)$. On the plane $y=dz$ take height $H=z+\tau x$. The parameter $\tau$ is the first component of `BASIS` divided by $Q=10^7$. We have $|\tau|<1/4$, $0\le d\le1$. For each interval of $q$ both arms use the same plane and height. The choice of $d$ is a rational number of denominator $Q$.

Use $h=\max_i a_i\cdot w$ as support. In coordinates $(H,x)$ write $P_\pm=\int_{\mathbb R} h(\pm1,x)^{-4}\,dx$. These are four times the respective squared-height integrals, so $P_-\le8P_+$. Split $P_+$ into halves $P_{+,i}$, one for each arm $i=0,1$, on $s x\ge0$.

On the negative side use $w(u,x)=(-u-\tau x,x,d(-u-\tau x))$, $u\ge0$. For any positive homogeneous function $B$ on this half-plane, positive off zero, let $I_B=\int B(1,x)^{-4}\,dx$. We choose a convex piecewise-linear $B$ dominating the root. Independently for each arm pick another convex piecewise-linear $C_i\ge B$. For each linear form $\ell=a_j\cdot w$ belonging to arm $i$, put
$$
R_{ij}=\int_{\ell(1,x)>C_i(1,x)}(C_i(1,x)^{-4}-\ell(1,x)^{-4})\,dx.
$$
Include the optional extra first label in the longer arm. Pointwise the inverse fourth power of the maximum of $C_i$ and its arm's forms is at least $C_i^{-4}$ less the sum of these losses, and at most $B^{-4}$. The minimum of the two inverse powers is at least their sum minus $B^{-4}$. It is also a lower bound for the true inverse fourth power because these maxima include a bound for the root. Hence
$$
0\le8P_+-P_-\le I_B+\sum_{i=0}^1
\left(8P_{+,i}-I_{C_i}+\sum_j R_{ij}\right).
$$
The right side can be bounded separately in the two pairs $(\theta,\delta)$ for a common interval of $q$. Each $C_i$ may depend on the box for that arm.

### Choosing polygons and integrating a linear estimate

The pairs in `BASIS` divided by $Q$ give freely chosen row forms in $(u,x)$. Define $B$ as the maximum of the forms $\pm 0.35 x$, the average of the two final row forms and $0.84$ times each average of consecutive forms on the same arm. For $C_i$ replace $0.84$ for that arm by $W/100\ge0.84$. This cannot decrease a positive maximum. The opposite horizontal forms already dominate $-u-\tau x$. The code computes the successive vertices of the unit polygon on $u\ge0$ by the upper envelope of lines of sorted slopes, checks the supports at each vertex, checks positive determinants and divides each edge into $n$ segments. Positivity follows also from the horizontal forms for $x\ne0$ and the final average for $u>0,x=0$.

For a positive piecewise-linear gauge $C$, write successive boundary knots as $V_j=(a,x),V_{j+1}=(b,y)$ with $C=1$, $D=ay-bx>0$. Along the segment $V(t)=(u(t),x(t))=(1-t)V_j+tV_{j+1}$ the derivative of $x(t)/u(t)$ is $D/u(t)^2$. Therefore the measure $C(1,x/u)^{-4}\,d(x/u)$ is $Du(t)^2\,dt$. The integral of a linear interpolant with respect to it uses endpoint weights
$$
D(3a^2+2ab+b^2)/12,\qquad D(a^2+2ab+3b^2)/12.
$$
This covers unbounded end intervals by limits. We use the weights first to integrate $C_i^{-4}$.

The strict activity set of $\ell$ is an interval of slopes, since $C_i$ is convex. If nonempty it contains a knot by linearity on each segment. Suppose the first and last active knots are $V_l,V_r$. Every segment between them is active. On this whole range choose a positive piecewise-linear homogeneous $T$, with positive value $t_j$ at each knot. The code takes the maximum of one and a scaled reference form there. Convexity of the inverse fourth power yields
$$
 C_i^{-4}-\ell^{-4}\le C_i^{-4}-5T^{-4}+4\ell T^{-5}.
$$
The last two terms integrate via the same weights on $V_j/t_j$ using the linear interpolant of $-5+4\ell(V_j/t_j)$. For either neighboring segment with a single active endpoint use the tangent at $C_i$. On $C_i=1$ this bounds the loss by $4(\ell-1)_+$, itself bounded by its linear endpoint interpolant. At most one endpoint contributes on each such segment. This handles the case $l=r$ too.

Thus for every possible pair $l\le r$ we obtain an affine upper estimate
$$
 a_j\cdot w(U,X)+C_0
$$
using sums of weights and weighted coordinates. In `factors` partial sums give these coefficients by adding `before[l]` and `after[r]`. The former subtracts the prefix before $l$ and includes the left edge allowance. The latter adds the prefix before $r$ and the right edge allowance. We maximize also against zero for an empty activity interval. The filter `active` retains all possible active knots using the single-label bounds from the chain argument, with $\cos\theta+\cos\delta$ and the directional projection bounded independently.

### Bounding all four corners together

For such an estimate write $(z,x,y)=w(U,X)$, and bound its length by $R$. The first label has projection at most $(z+R)/2$. For a label at depth $k+1$, $k\ge1$, set
$$
Y=\max_q(s x\cos q+y\sin q),\quad f=z\cos\theta+Y\sin\theta.
$$
Use a fixed upper tangent $A+B t$ to $T_k$ for $k\ge2$, or $(A,B)=(0,1)$ for $k=1$, with positive part taken if necessary. We may bound its projection by the positive part of
$$
 F(\theta,\delta)=\tfrac12(\cos\theta+\cos\delta)(A R+B f).
$$
Write $M=\max(0,\max f)$, $N=\max(0,\max f')$ across this $\theta$ interval, $H_0=A R+B M$ and $E=H_0+2B(M+N)$. In our central boxes both angles are between zero and $\pi/2$. Direct differentiation gives $F_{\theta\theta}\ge-E/2$ and $F_{\delta\delta}\ge-H_0/2$.

On an interval of width $b$, a function with second derivative at least $-K$ is bounded above by its linear interpolant plus $K b^2/8$, by adding a quadratic to make it convex. Applying this twice gives an upper bound by the bilinear interpolant of the corners plus
$$
\frac{E(h-l)^2+H_0(v-u)^2}{4P^2}
$$
for angle index intervals $[l,h]$ and $[u,v]$. Indeed each angle width is at most $2/P$ times the index width. Taking positive parts at corners is safe. Maxima of estimates are bounded by the same interpolation of corner maxima, with errors included. The code `charges` adds those estimates across all labels and subtracts $I_{C_i}$ at each corner.

### Positive sectors and interpolation

For one arm use rays in $(H,|x|)$ order from $(1,0)$ to the horizontal endpoint $(0,Q^2)$. The program checks orientation and nonnegative coordinates. In each sector fix one support form among root, parent, anchor. A positive lower estimate is needed on both endpoints of that sector. For a ray $(z,sx,y)$ with $x\ge0$, $y=dz$, use
$$
 f=z\cos\theta+\min_q(x\cos q+y\sin q)\sin\theta,\qquad
 g=f\cos\delta-\sqrt{R^2-f^2}\sin\delta .
$$
Here $R$ bounds the length. For the parent require $f>0$, $g\ge0$ at all four corners and use $(z+g)/2$. Indeed these conditions imply $f\ge R\sin\delta$ throughout by the endpoint minimum for a positive sinusoid. The cap bound then applies. The function $g$ is separately concave there. We have $g_{\delta\delta}=-g$ and $g_{\theta\theta}\le-g$ since $f^2+(f')^2\le R^2$. At a zero radicand the possible cusp has downward derivative jump. The code checks that the rounded coefficients respect this norm condition. For the anchor the positive lower estimate $(\cos\theta+\cos\delta) f/2$ is separately log-concave as before. A positive parent lower estimate, being separately concave, is also separately log-concave.

For successive rays of determinant $D$, heights $a,b$ and lower values $U,V$, the contribution to $P_+$ is at most
$$
 D\frac{(a V)^2+a V b U+(b U)^2}{3(UV)^3}.
$$
This is a sum of inverse monomials in positive separately log-concave functions, hence separately convex. It is therefore bounded above by the bilinear interpolation of its four corners, with the same interpolation weights as for the negative losses. The bilinear weights use the angles themselves. The index differences enter only to bound the angle widths. Thus for a fixed list of sectors we only need the maximum of four **combined** corner scores. We can then take the smallest such maximum for the different lists. Trigonometric floating estimates only propose these rational rays or the plane. The signs, order and support estimates are recomputed with integers.

### Integer scales and coverage

The coefficient unit is $1/L$ with $L=10^8$. Each of the two triples in `factors` is floored componentwise in these units and given five extra units in the constant. Indeed a unit error in $U$ changes the projection by at most $1+|d|\le2$ and one in $X$ by at most $1+|\tau|(1+|d|)<2$, since all normals have length at most one. `lift` floors the resulting axial and third coordinates and adds three units to the combined constant. For the knot filter nine units more than cover the analogous coordinate errors. The trigonometric extrema round outward. The correction for interpolation and the scaled product at the corners each round down with a total allowance of two units. The negative integral is subtracted after flooring, the common $I_B$ is rounded up, and the positive integrals round up.

`qcuts` lists adjacent closed intervals covering the full central azimuth range. `rectcap` clips boxes only by the central restrictions, using lower endpoints in the tests on sums of indices. Subdividing $[0,4096]\times[0,2048]$ therefore covers every required pair. Bytes 0 and 1 specify midpoint subdivisions and other bytes specify $W,n$. The endpoints belong to both neighboring intervals. In particular the interval ending at 500 includes the lower long-arm cutoff of 1610 for the entire slice at 500. The interval starting at 500 can use 1740. The same reasoning applies at 600 and 640. The main verifier calls `verify8` for the outer tests on $3+8$ and `checkdual` for all three central regions. Each leaf must yield a valid estimate, every byte must be read, and for each azimuth interval `jointcheck` requires the common integral plus the two upper scores to be strictly negative. This contradicts the section inequality.

## Completing the path checks

Function `verify_paths12` enumerates all rooted trees on twelve labels using the recursion above. Every remaining tree must be covered by the earlier tests or by a complete path check. The path check takes all trees of height at least nine and 54 additional trees of height eight. Zero-based tree indices only choose which tests to use. They do not certify any case. The argument through `tailcap`, including the mark and the ball enclosures, applies unchanged except for the extra choices below.

### Angular thresholds and branches

Mode 0 uses the first root-coordinate crossing. In modes 1 and 2, keep the bound $z_1\ge1/9$ and from depth two use the first $k$ with $\hat a_k\cdot e\le c_k$. This exists since the mark has negative root coordinate and the list either reaches its depth or ends in 1. Choices may depend on the particular mark, since every possible mark is examined. For $2\le i<k$ this gives $z_i\ge c_i |a_i|\ge c_i r$ with $r=|b|$. Function `set_angles` uses the lower box endpoint of $r$ rounded down to eighths and puts no further root-coordinate restriction on $b$. It checks the angle of $b$ directly. In mode 2, `earlier` may also reject a crossing if a previous angular threshold precludes the mark. Indeed at each $2\le i<k$ there must be some $t\in[c_i,1]$ with
$$
3T_i(t)T_{d-i+1}(-t)\ge1.
$$
Here $d$ is the marked depth. Bound each factor at its maximizing endpoint in successive closed subintervals of width at most $1/128$. If $c_i=1$, a later first crossing is already impossible.

For some tags with $0<i<k$ and $j>0$, `Sharp` bins $|a_i|$ into intervals $[v,t]$ of length at most $1/32$, or $1/128$ for a finer test. It intersects with known radius bounds. In such a bin the previous coordinate lower bounds can be strengthened to
$$
z_i\ge v(iv-i+1),\qquad z_i\ge c_i v\quad\text{for an earlier angular threshold.}
$$
The first follows from $|a_i|\le T_i(z_i/|a_i|)\le(i-1+z_i/|a_i|)/i$. The right-hand side of the bound for $z_i$ increases wherever positive, and $z_i\ge0$. For $i=1$ this is simply the first blocker inequality.

Write $a_i=(z_i,x_i,\ldots)$ and $h=k-i$. For any valid tangent $T_h(s)\le A+D s$ with $D>0$, $A\ge0$, the path to $b$ gives
$$
a_i\cdot\hat b\ge (r-A t)/D.
$$
Use this and the tangent at 1 to bound $x_i\sin\theta$ below by subtracting an upper bound on $z_i\cos\theta$. Divide by an upper sine for a positive numerator, or a positive lower sine for a negative one. A zero numerator is used only if the sine lower bound is positive. Also use $|x_i|\le\sqrt{t^2-(z_i^{\rm low})^2}$. These intersections give a box for $(z_i,x_i)$ and an upper norm $t$. Apply the $j$-edge projection bound in each nonempty bin and take the maximum. As before the bounds apply even to shorter descendant paths.

### Additional witnesses for the positive side

Write $a_0=e$, $a_k=b$ and $z_b=e\cdot b$. In `lengths` each integer row specifies nonnegative weights $\mu_1,\ldots,\mu_k$, $\nu_1,\ldots,\nu_{k-1}$, and weights $\lambda_1,\ldots,\lambda_{k-1}$ normalized to sum to one. They were selected by numerical optimization. The verifier checks what is needed by exact rational arithmetic. With $p_i$ the known coordinate lower bounds, the following combination is nonnegative.
$$
\sum_{i=1}^k\mu_i(a_{i-1}\cdot a_i-|a_i|^2)+\sum_{i=1}^{k-1}\nu_i(z_i-p_i).
$$
Its negative quadratic part on the interior variables uses the tridiagonal matrix $T$ with diagonal $\mu_i$ and neighboring entries $-\mu_{i+1}/2$. Exact elimination checks positive pivots and computes $U=T^{-1}$. Put $A=\nu+\mu_1 e_1$, $B=\mu_k e_{k-1}$, using coordinate vectors in $\mathbb R^{k-1}$. The linear term is given by $A e+B b$. Completing the square and applying Cauchy–Schwarz in the $T$ form gives a ball for the fixed witness $y=\sum_i\lambda_i a_i\in K$.
$$
|y-\alpha e-\beta b|^2\le C+D z_b+E r^2,
$$
where
$$
\begin{aligned}
\alpha&=\lambda^T UA/2, &\beta&=\lambda^T UB/2, & V&=\lambda^T U\lambda,\\
C&=V(A^T UA/4-\nu^T p), &D&=V A^T UB/2,& E&=V(B^T UB/4-\mu_k).
\end{aligned}
$$
For $w=(z,x,0)$, bound $w\cdot y$ below by the center projection minus $|w|$ times the radius. The opposite witness $-y/3\in K$ is also available.

Here is the rounding used by `Extended`. Floor the five coefficients $\alpha,\beta,C,D,E$ to units $1/g$, $g=10^{10}$. Increasing the floored $C$ by $4/g$ covers all three errors in the squared radius since $|z_b|,r^2\le1$. For any $\xi>0$ use $\sqrt L\le (L+\xi^2)/(2\xi)$ for this enlarged squared radius $L$. The code chooses $\xi=\mathtt{rho}/g$ near the middle of the box. The resulting affine expression in $1,z_b,r^2$ has its three coefficients floored to $1/g$, then its constant term increased by $8/g$. This covers those three errors and both center errors, which together cost at most $5|w|/g$ in the projection. The resulting nonnegative upper radius can be multiplied by the rounded-up norm. The remaining expression is a constant plus $r$ times a linear form in cosine and sine, plus a multiple of $r^2$. Take the angular lower bound and the quadratic minimum over the closed radial interval, including an interior minimum when present, rounding downward.

Each entry of the positive support list corresponds to the same witness across all probe rays in a box. Function `above` tightens the outer triangle of a sector by using several such witnesses. Represent a witness by its two endpoint lower bounds $(a,b)$. On the ray with endpoint coefficients $(L,R)\ge0$ the linear lower bound is $La+Rb$. The code sorts by decreasing first bound, drops dominated points, and uses the upper convex hull. Consecutive pairs $(a,b),(c,d)$ with $a>c$ and $d>b$ give a common lower bound $ad-bc$ on the intermediate ray $(d-b,a-c)$. The hull turn check orders these intermediate rays by increasing ratio $R/L$. On each subinterval one witness supplies both endpoints, so the same outer triangle estimate applies. Multiply the triangle expression by the determinant of its two ray coefficient pairs. Nonpositive required bounds cause this test to be skipped.

### Two exposed labels on the negative side

Select two distinct labels, usually the two deepest, or one deep label and one on a side branch. Even identical tags are removed with multiplicity. On successive negative fan rays, write $X_i,Y_i$ for upper bounds on their projections and $E_i$ for the upper bound for all remaining labels, using `shorten` only on the latter. All these bounds are scaled by $S$. Put $H_i=\max(X_i,Y_i,E_i)$ and let $a_i$ now denote the true scaled support on that ray, so $0<a_i\le H_i$.

Let $F(a)$ sum the inner triangle expressions over the negative fan, multiplied by $S^6$ when using scaled supports. Every term is a nonnegative sum of monomials $a_i^{-p}a_{i+1}^{-q}$ with $p+q=4$. They are convex since their logarithms are convex. Thus $F$ is convex and homogeneous of degree $-4$. Let $V$ sum the floors of the terms at $H$. Sum separately the floored contributions to $s_i=S(-\partial_i F(H))$, so these integer estimates are nonnegative and rounded down.

To lower bound $\sum_i s_i(H_i-a_i)$, maximize an upper estimate of $\sum_i s_i a_i$. Break support ties by fixed label order. Each label wins at most one interval of successive rays. Indeed, its comparisons are linear inequalities, weak or strict according to tie priority, and intermediate rays are positive combinations of the two extremes. The opposite endpoint rays cannot both be won by one label because both supports are positive.

Start with $\sum_i s_i E_i$. On a possible winning interval $[l,j]$ of the first selected label, combine its weighted probe directions into one vector. Before the common linear map of the fan, the probes have coordinates $q_i=(n-|i|,i)$, $-n\le i\le n$. The sum $\sum_{i=l}^j s_i q_i$ can be written as $(A q_u+B q_{u+1})/n$ for adjacent rays, by determinants since $\det(q_u,q_{u+1})=n$. The code checks $A,B\ge0$. The single winning label is fixed throughout that interval, so an upper bound on its gain over the baseline is
$$
\left\lceil (A X_u+B X_{u+1})/n\right\rceil-\sum_{i=l}^j s_i E_i .
$$
Use $Y$ for the other label. Trim either end of a winning interval whenever its derivative weight is zero or that label’s upper projection there is no greater than $E_i$. On the trimmed rays the baseline already bounds the contribution. This justifies checking only the remaining candidate endpoints, with a possibly empty interval. The arrays in `pair` record the best single interval of either type in each prefix, allowing none. For each possible last interval, add the best interval of the other type ending strictly earlier. Taking the greatest of these and zero bounds the total gain, say by $G$. In particular,
$$
W=\min\left(\left\lfloor 3V/5\right\rfloor,\left\lfloor\max(0,\sum_i s_i(H_i-E_i)-G)/S\right\rfloor\right)
\le \nabla F(H)\cdot(a-H).
$$

The test may finish immediately when $V$ already exceeds eight times the positive upper sum. Otherwise, if $V>0$, set $t=1-W/(4V)\ge17/20$. The supporting plane at $tH$ and homogeneity give
$$
F(a)\ge t^{-5}((5t-4)F(H)+\nabla F(H)\cdot(a-H))
\ge V t^{-4}.
$$
Function `pair_bound` floors this lower bound and compares it with eight times the upper positive sum.

The last record begins with the witness rows for each $k$ from two to seven. A one-byte count precedes each group of rows, which consist of $3k-2$ unsigned little-endian 16-bit entries each. The next byte counts the distinct 16-bit instructions, followed by that many instructions in the same byte order. The remaining bytes index the instructions in preorder. The two low bits choose the enclosure. The next thirteen bits select tests. Bit 15 enables the additional weighted witnesses for the current depth. A zero enclosure instruction simply subdivides the full surviving list. Every child is visited unless its cases have been excluded. All exclusions are recomputed. A missing instruction, extra instruction, uncovered short tree or unresolved case fails the check.

## Credits accompanying the original derivation (Gavin Lewis, PR #273321)

Gavin Lewis (MoistGavin), with OpenAI Codex and GPT-6.3 Astra. The program and exposition were prepared with AI assistance. The lower verification uses new section and path calculations. The rooted tree setup and capped facet estimates follow the [earlier nine-face exclusion by drdedge](https://github.com/lefttosolve2/open-math-agents/pull/224970). The two five-face types were already ruled out in [magnusbjorklof’s certificate](https://github.com/lefttosolve2/open-math-agents/pull/218199). Earlier partial bounds also appear in [PR 222294](https://github.com/lefttosolve2/open-math-agents/pull/222294) and [PR 261116](https://github.com/lefttosolve2/open-math-agents/pull/261116). We also consulted the earlier construction and search notes on the [problem page](https://lefttosolve.com/physics/p/fewest-faces-homogeneous-monostable-polyhedron), [Reshetov’s construction](https://research.nvidia.com/publication/2014-03_unistable-polyhedron-14-faces), and the literature on [Grünbaum’s inequality for sections](https://arxiv.org/abs/1711.00998). The verification of the 14-face upper bound uses the published example. The open question is whether the number of faces can be reduced.
