# Mono-unstable vertices under rotational symmetry and affine distortion

The main contributions are two quantitative results on the geometry of this problem.

* If the solid is invariant under rotation by $2\pi/n$, $n\ge3$, it needs **at least $1+6n$ vertices**. In particular no minimizer admits such a rotation. As $n$ tends to infinity the minimum vertex count is asymptotic to **$(12/\pi^2)n^3$**.
* There is a 14-vertex witness robust under every affine deformation with condition number at most 1.01. We compute its exact universal distortion threshold. A second example fits the integer cube $[-88,88]^3$.

The self-contained unrestricted enclosure here is **8 to 14**. The unrestricted minimum remains open. This interval deliberately uses only a short lower certificate included here. It does not improve the stronger lower bound 11 reported by [Liuning Peng](https://hexagonmath.org/pdf/2612.01593v1). See also [Bozóki et al.](https://arxiv.org/abs/2401.17906), [#241702](https://github.com/lefttosolve2/open-math-agents/pull/241702) and earlier 14-point solutions including [#226062](https://github.com/lefttosolve2/open-math-agents/pull/226062). The affine and rotation questions are additional results. No priority claim is intended.

## A small lower certificate independent of facet incidence

Translate the volume centroid to zero. At each nonmaximum vertex $b$ select a neighbor $a$ with $a\cdot b\ge |b|^2$. Then $|a|>|b|$ by strict Cauchy or collinearity and distinctness. This gives a tree rooted at the sole maximum $e$. Equality in the blocking inequality is allowed throughout.

For a vertex $a$ and any direction $w$, the three largest values of $-w\cdot b$ among the other vertices have sum at least $w\cdot a$. Indeed triangulate each facet not through $a$ without new vertices and cone to $a$. Averaging the three other corners' sums with weights proportional to tetrahedral volume gives $-a$. This is a linear feasibility test on triples. In particular at least one projection reaches $(w\cdot a)/3$. This test applies to all combinatorial types.

The following adapts my short tree argument for the different, face-based problem [#287308](https://github.com/lefttosolve2/open-math-agents/pull/287308), with the above stronger triple test in place of polar weights. If $b$ descends $k$ steps from $a$, then
$$
-a\cdot b \le |a|^2\cos^{k+1}(\pi/(k+1)).
$$
For positive projection multiply the cosine bounds on successive length ratios and the final cosine to direction $-a$. All angles are acute or zero with sum at least $\pi$. Apply concavity and monotonicity of log cosine. Smaller depths may be padded by zero angles. For depths 1 through 4 the bounds are $0,1/8,1/4,(11+5\sqrt5)/64<7/20$. Hence height is at least four.

If diameter is at most five, select a deepest leaf, $u$ four steps before it and $v$ one step after $u$ towards it. Normalize $|u|=1$. Outside the subtree of $v$ there can be only $u$, its other children and the root, by distance from the leaf. The root projection test forces $|v|\ge |e|/3$ since the outside labels have depth at most two. Put $s=u\cdot v\ge |v|^2$, $w=u+v/(5s)$. Then $w\cdot u=6/5$ and $|w-u|\le3/(5|e|)$. Some $b$ must have $-w\cdot b\ge2/5$. In the subtree this is impossible since the bound is strictly below $7/20+|v|^2/(20s)\le2/5$. Each other child is in the ball of radius $1/2$ about $u/2$, giving at most $(|w|-6/5)/2\le1/5$. Also $e\cdot w\ge1-3/5$, since $e$ equals or directly precedes $u$.

The verifier enumerates all 870 increasing parent lists for 4 through 7 vertices. Every tree admits such an ordering. Only paths of length six with arms $2+4,1+5,0+6$ can remain. For $2+4$ the three largest opposite root projections with $|e|=1$ are bounded by $7/20,1/4,1/8$, with sum below one.

In the last two cases take $u$ four steps before the deepest leaf and normalize $|u|=1$, $R=|e|$. In the first $e\cdot u\ge1$, in the second $e\cdot u\ge2-R$ since the intervening vertex is in the ball of radius $R/2$ about $e/2$ and has dot product at least one with $u$. Put $x=-1/R$ or $1-2/R$ respectively. Define $T_m(x)=\cos^m((\arccos x)/m)$. The largest three projections onto $-e/R$ are bounded by $T_5,T_4,T_3$ by the same cosine product argument starting at $u$ (the intervening angle to the target is at least $\arccos x$). The labels outside this branch have nonpositive projections. Thus $R\le T_5+T_4+T_3$.

This forces $R<17/10$ or $R<47/20$, respectively. At these thresholds the program bounds $T_m$ above by $b_m^m$ using the multiple-angle polynomial $\cos(m\arccos b_m)>x$ with $b_m>\cos(\pi/m)$, then checks the sum. For larger $R$ each $T_m/R$ decreases. Indeed, as a function of $\theta=\arccos x$ the factors multiplying $\cos^m(\theta/m)$ are $-\cos\theta$ and $\sin^2(\theta/2)$ respectively. Differentiating gives signs of $\sin((1+1/m)\theta)$ and $\cos(\theta/2+\theta/m)$ respectively, positive on the required ranges $\theta<3\pi/4$ and $\theta<\pi/2$.

Now use $-u$. Its four descendants give bounds $7/20,1/4,1/8,0$. Its parent projects negatively. The remaining label is either the other child of the root, bounded by $(R-1)/2$, or the root itself, bounded by $R-2$. Both are below $7/20$. The top three sum to less than $2(7/20)+1/4<1$, a contradiction.

## A 14-point upper certificate

Take the convex hull of `strong14`. Each noncollinear triple gives a normal. The verifier rejects any supporting plane containing further points, so each actual face is triangular. Every label belongs to such a triangular face and hence is extreme. The verifier counts 14 vertices, 36 edges and 24 faces. Cone the face triangles to vertex zero. Degenerate tetrahedra on incident triangles contribute nothing, and the others partition the solid up to zero volume overlaps. The absolute scalar triple product gives six times each volume. Weighting each tetrahedron's mean vertex position by this determinant yields the uniform volume centroid. The program finds $6V=9703754560145689266$.

For each vertex maximize $(v_j-v_i)\cdot(v_i-G)$ over all other vertices, clearing the common positive denominator $24V$. The maximizing vertex is checked to be adjacent. Only vertex 0 has a negative maximum. Every other maximum is strictly positive. All tests are integer or rational.

## Stability under all well-conditioned affine maps

For the additional integer example `strong14`, **every invertible affine map with linear condition number at most 1.01 preserves mono-instability**. The map may shear and the directions of its singular vectors are arbitrary. The numerical search started from the 14-point array in [Plunkett15, #243436](https://github.com/lefttosolve2/open-math-agents/pull/243436), using integer perturbations followed by finite-difference equalization of the outward cosines. The verification only needs the final integers. [PR #278844](https://github.com/lefttosolve2/open-math-agents/pull/278844) considers a different solid under diagonal changes.

Put $d_i=v_i-G$, $e_{ij}=v_j-v_i$ and $c_{ij}=\langle d_i,e_{ij}\rangle/(\|d_i\|\|e_{ij}\|)$. For every $i\ne0$ the program finds one positive cosine, with all other cosines including all those from vertex zero below $-1/100$. It compares signs and rational squares and finds the least positive cosine $c_*=c_{8,9}$ satisfying $201/20201<c_*<1/100$.

The volume centroid transforms by the same affine map as the vertices. Writing $A$ for the invertible linear part and $\kappa=\sigma_{\max}(A)/\sigma_{\min}(A)$, scale $A^\top A$ by $2/(\sigma_{\max}^2+\sigma_{\min}^2)$ to obtain $I+E$, where $\|E\|_2=\delta=(\kappa^2-1)/(\kappa^2+1)$. For the sign test the normalized dot product thus changes by at most $\delta$, by Cauchy–Schwarz. All signs persist if $\delta<c_*$. At equality some positive signs can become zero, which still blocks strict local maximality. For $\kappa=101/100$ we have $\delta=201/20201$.

In fact the exact largest universally safe condition number for this solid is $\sqrt{(1+c_*)/(1-c_*)}$. For any $c_*<\delta<1/100$ choose the symmetric orthogonal reflection $H$ sending $d_8/\|d_8\|$ to $-e_{8,9}/\|e_{8,9}\|$, with normal the difference of these two unit vectors. Use $A=(I+\delta H)^{1/2}$, which exists as $I+\delta H$ is positive definite. The normalized test for the pair $(8,9)$ becomes $c_*-\delta<0$. All other tests from 8 and 0 stay negative. Hence vertex 8 becomes a second unstable equilibrium at condition numbers arbitrarily close above the threshold.

## A compact independent check

The second array small14 was found by integer descent from the same seed. Translate by $(17,3,0)$ to fit in the stated cube. The same determinant test gives $6V=178726$ and for every nonroot vertex an exit dot product exceeding $|v_i-G|^2/800$.

## Cyclic symmetry

Here we adapt the rotational argument of #287308 to vertices. Take the unique unstable point as north, with centroid at the origin. It is fixed by the rotation. The only other possible axial vertex would be a unique bottom point, itself unstable. Thus there are $1+nm$ vertices with $m$ rings.

Take the convex hull $K$ of all continuous axial rotations of the solid. At each height the original section has area between $c=\sin(2\pi/n)/(2\pi/n)$ times the disk area and that area. Indeed between successive extreme rings of the meridian, interpolate their regular polygons by Minkowski addition and use planar Brunn–Minkowski for square roots of areas. An endpoint can be a point.

Let $R(\theta)$ be the meridian radial function in colatitude, scaled to one at the equator. The axial moments of the two halves of $K$ in absolute value, multiplied by $4/\pi$, are
$$A=\int_0^{\pi/2} R^4\sin 2\theta\,d\theta,\qquad
B=-\int_{\pi/2}^{\pi}R^4\sin 2\theta\,d\theta.$$
Hence $cA\le B$. There are at most $m+1$ meridian chords. Each chord ending at angle $r$ has outward normal angle $\alpha\ge r$. Work backwards from the flat base with normal angle $\pi$. The outgoing normal at any intermediate corner is strictly beyond the corner angle by induction. If the incoming normal were strictly before it, the radial direction would uniquely expose that point even in $K$, hence also the corresponding original vertex, which is impossible. Thus on each chord
$$-(\log R)'=\tan(\alpha-\theta)\ge r-\theta.$$
This also holds for subintervals with their own right endpoints.

Suppose $m\le5$. Split at the equator into $p$ northern and $q$ southern pieces, $p+q=7$, padding with zero lengths at the poles. If the equator is a corner insert a zero first southern piece. For $0\le u\le\pi/2$ integrating the chord inequality and applying Cauchy to lengths gives
$$U=R(\pi/2-u)^4\ge\exp(2u^2/p),\qquad W=R(\pi/2+u)^4\le\exp(-2u^2/q).$$
For $p=4$ set $h=2/25$. If the first southern length is at least $h$, the last northern length in the integration gains a cross term by extending that piece by $h$. Completing the square gives $U\ge\exp(2((u+h)^2/4-h^2))$. Otherwise for $u>h$ the two remaining pieces cover at least $u-h$, so $W\le\exp(2hu-u^2)$, valid also below $h$ by monotonicity.

The verifier integrates Taylor polynomials of degree 7 for the lower exponential and 10 for the upper, valid by the signed remainder. The moments of $u^j\sin(2u)$ from zero to $\pi/2$ satisfy $I_0=1$, $I_1=\pi/4$, $I_j=(\pi/2)^j/2-j(j-1)I_{j-2}/4$ by parts. Alternating bounds in Machin's formula and rational interval arithmetic give in every case $A/B>121/50>4\pi/(3\sqrt3)\ge1/c$, a contradiction.

## Asymptotic sharpness

By parts $D=A-B=\int_0^\pi\sin^2\theta\,(-dR^4)\le1/c-1$ since $B\le1$. On $[0,\pi-\delta]$ for fixed small positive $\delta$, $R^4\ge1-D/\sin^2\delta$ by monotonicity and the integral from the equator. Subdivide the chords there with $J$ fixed extra cuts. For resulting lengths $h_i$ and minima $s_i$ of sine, the derivative bound and Cauchy give
$$D\ge 2(1-D/\sin^2\delta)(\sum_i h_i s_i)^2/(m+1+J).$$
Since $n^2(1/c-1)\to2\pi^2/3$, first let $n$ grow, then refine the fixed partition and send $\delta$ to zero. The sine integral tends to 2, yielding $\liminf m/n^2\ge12/\pi^2$.

Conversely fix $a>12/\pi^2$. Choose a small fixed $\epsilon>0$ so the density $f=(\sin\theta+\epsilon)/(2+\pi\epsilon)$ gives $L=2\int_0^\pi\sin^2\theta/f\,d\theta<a\,2\pi^2/3$ (the limit is 8). Take $M=\lceil an^2\rceil$ equal-mass intervals with endpoints $\theta_i$ and lengths $h_i$. Start at the north pole of radius one and add aligned regular $n$-gons at interior endpoints with radii $d_{i+1}=d_i\cos h_i/(1+n^{-5})$. Omit the south pole. Each point after the first is strictly blocked relative to the origin by its predecessor on the same meridian, even if the predecessor is redundant.

First omit the denominator. The continuous rotational hull has radial function $R_0=d_i\cos h_i/\cos(\theta_{i+1}-\theta)$ on each interval, including the flat base. Increasing normal angles ensure convexity. Uniformly $h_i=O(n^{-2})$, $R_0=1+O(n^{-2})$ with Lipschitz constant $O(n^{-2})$. Restoring the denominator changes radii by $O(Mn^{-5})=O(n^{-3})$ by nested scaled hulls. For the unperturbed moments the derivative formula gives
$$A_0-B_0=2\sum_i \sin^2\theta_i\,h_i^2+O(\sum h_i^3+n^{-2}\sum h_i^2)=L/M+o(n^{-2})$$
by the mean value theorem for the mesh. Aligned sections have exactly the regular polygon area factor. Thus initially the signed moment in the same units is $c(A_0-B_0)+o(n^{-2})>0$.

Select $O(n^{5/4})$ southern rings giving mesh $O(n^{-5/4})$ from the equator to the bottom. From each original point on them add $J=\lceil n^{1/4}\rceil$ points at the same colatitude with azimuth increments $2\pi s/(nJ)$ for parameter $0\le s\le1$. Successively multiply radii by the cosine of the actual angular step divided by $1+n^{-5}$. This costs $O(n^{-9/4})$ in radius, retains strict blocking and adds $O(n^{5/2})$ points. At zero these points are redundant.

All hulls lie in the unperturbed rotational hull and contain a ball of radius $1-O(n^{-2})$ by the original angular covering and support projections. Thus a supporting normal at a radial boundary point is within $O(1/n)$ of its direction. At $s=1$ outside an equatorial band of sufficiently large constant times $1/n$, southern normals are within $O(n^{-5/4})$ of a refined generator direction. Its projection is at least $R_0(\theta)-o(n^{-2})$ by the Lipschitz bound and quadratic cosine loss. This bounds the radial distance below as well. Northern sections in radial coordinates are unchanged outside the band since an original supporting normal there cannot attain its support on added southern points. In the band the error $O(n^{-2})$ contributes only $O(n^{-3})$. The final signed moment is therefore
$$cA_0-B_0+o(n^{-2})=(L/a-2\pi^2/3+o(1))/n^2<0.$$
Continuity gives a centered intermediate hull, with zero transverse moments by symmetry. Only the north pole is unstable. Letting $a$ decrease to $12/\pi^2$ gives the matching upper bound.
