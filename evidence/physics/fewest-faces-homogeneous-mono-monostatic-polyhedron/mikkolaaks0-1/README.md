# A 112-facet homogeneous solid with sharp density tolerances

**Yes, fewer than 1,000 facets suffice.** This submission certifies $11\le F^\ast\le112$. It does not determine the minimum. The upper witness has **112 facets, 330 edges and 220 vertices**. With the numbering in `run.py` (starting at zero), only face 0 is stable, only vertex 36 is unstable and no edge is a saddle.

[Granaria's #264534](https://github.com/lefttosolve2/open-math-agents/pull/264534) already proposes 112 facets and a lower endpoint of 10. Our contributions are a different explicit rational solid optimized for density errors, two *sharp* density thresholds computed on both solids, and a compact lower certificate that excludes through 10 facets. Other proposals for the related monostable problem are discussed below. We make no priority claim for the 1,000-facet question.

Run `python3 -I run.py` with Python 3.12. All inputs are in the file. Only integers and exact rational numbers enter the proof. The last line encloses the integer $F^\ast$. The additional robustness results describe the two witnesses, not every minimizer.

## Convexity, completeness and equilibrium tests

`NEW_VERTICES` lists the actual rational vertices as primitive quadruples $(X,Y,Z,Q)$ representing $(X,Y,Z)/Q$, $Q>0$. Each integer row $a_i$ of `NEW_PLANES` imposes $a_i\cdot x\le W$ with $W=10^{11}$. The origin is a strict interior point. For four specified rows, the four alternating maximal minors have the same strict sign. Thus the rows span three-space and have a positive dependence. No nonzero recession direction can have nonpositive dot product with all four, so the intersection is bounded.

The program checks each vertex against **every** plane. Exactly three are tight and their independent intersection recovers that vertex by Cramer's rule. The vertices are distinct. Euler's formula and minimum vertex degree three give $V\le 2F-4$ for a bounded full-dimensional 3-polytope. With $n$ rows we already have $2n-4$ vertices, so all vertices are listed and all $n$ planes support distinct facets. A pair of tight facets at a simple vertex determines an edge. We require two endpoints per such pair and a single polygonal cycle at each facet. Every triangle of each boundary fan gives a nonzero tetrahedron with the origin. These tetrahedra partition the body up to shared boundaries.

Use $E$ for expectation under uniform volume probability and $G=E[x]$ for the solid centroid. For a tetrahedron with vertices $0,A,B,C$, set $s=A+B+C$. Its volume is $|\det(A,B,C)|/6$. Its first two raw moments under its own uniform probability are
$$
s/4,\qquad (ss^\top+AA^\top+BB^\top+CC^\top)/20.
$$
This follows by integrating the barycentric monomials of degree one and two on the standard simplex. `moments` averages with the exact volumes and subtracts $GG^\top$ for the covariance $\Sigma$.

At an edge with endpoints $v,w$ and facets $i,j$ test the signs of four affine functions of the mass center $z$. The following two are used in both orders.

* At $v$ take $(v-z)\cdot(w-v)$. Positive means $v$ cannot be unstable. A vertex is unstable exactly when all its outgoing tests are negative, because the incident rays generate its tangent cone.
* At $i$ take $(W-a_i\cdot z)(a_i\cdot a_j)-(W-a_j\cdot z)|a_i|^2$. Positive means the projection to plane $i$ violates inequality $j$. Adjacent inequalities cut out the facet in its plane, so all negative means precisely a stable face.

The two endpoint tests are both negative exactly when the projection on the line is internal to the segment. For that projection $p$, the coefficients of $p-z$ in the two outward normals are obtained by inverting their positive-definite Gram matrix against $(W-a_i\cdot z,W-a_j\cdot z)$. Both coefficients are positive exactly when both facet tests are negative. Hence **all four negative** is precisely a saddle. The program counts directly and requires every test to be nonzero. This stronger condition also rules out every boundary incidence in the problem, including the boundary of each vertex normal cone. Positive factors clearing denominators have no effect on any test.

## Two precise models for imperfect material

For each signed test write $h(x)=b+c\cdot x$ and $\mu=E[h]=h(G)$. With positive density $\rho$, the sign at the new center is the sign of $E[\rho h]$, since its mass denominator is positive. We ask for the smallest perturbation causing a degeneracy. Both ratios below are invariant under a common change of length units.

| Density model | New solid | Reference in #264534 | Certified improvement |
|---|---:|---:|---:|
| Relative RMS at fixed mean | 120926278444 | 93730535773 | $>29\%$ |
| Pointwise error relative to nominal | 143187461233 | 112661172754 | $>27\%$ |

Each integer $k$ in the two numerical columns means the interval $[k,k+1]\cdot10^{-15}$. Below each threshold all four signs on every edge are unchanged. The examples below reach an actual boundary. In particular these are not just lower estimates from sufficient conditions.

### RMS at fixed mean

Require $E[\rho]=1$ and use $\|\rho-1\|_2$ with volume probability. Cauchy–Schwarz applied to $E[(\rho-1)(h-\mu)]$ gives the threshold for each row
$$
r=|\mu|/\sqrt{c^\top\Sigma c}.
$$
The minimizing row is isolated from all others by integer square roots and directed division. With $G=g/D$ and $K=D^2H\Sigma$ integral, the square is exactly $(bD+c\cdot g)^2H/(c^\top Kc)$. The affine density
$$
\rho(x)=1-\frac{\mu}{c^\top\Sigma c}\,c\cdot(x-G)
$$
has mean one, distance $r$ and makes this row zero. The verifier checks strict positivity at every vertex, sufficient by affinity. The critical endpoint is vertex 5 on the edge of faces 0 and 92 for the new solid, vertex 17 on faces 0 and 107 for the reference.

### Pointwise error

Now allow $|\rho(x)-1|\le d$ almost everywhere, without fixing total mass. The first possible zero for a row occurs at
$$
d=|\mu| / E[|h|].
$$
Indeed $|E[(\rho-1)h]|\le d E[|h|]$, attained in the adverse direction by $\rho=1-d\,\mathrm{sign}(\mu h)$. For the limiting rows $d<1$ so this two-valued density is positive. Cauchy–Schwarz gives $d\ge r/\sqrt{1+r^2}$. Thus rows with $r\ge 3/10000$ cannot limit a pointwise threshold below $2/10000$.

To check the absolute integral, let the four heights on a tetrahedron be $s_i$. We need $4E_{\rm tet}|h|$. For one sign only this is $|\sum_i s_i|$. Otherwise reverse all heights if necessary to leave at most two strictly positive ones. With $P=4E_{\rm tet}[\max(h,0)]$ the answer is $2P-\sum_i s_i$ in that orientation.

For distinct heights,
$$
P=\sum_{s_i>0}\frac{s_i^4}{\prod_{j\ne i}(s_i-s_j)}.
$$
One derivation integrates the third derivative of $f(t)=\max(t,0)^4$ over the unit 3-simplex with argument $\sum\lambda_i s_i$. This integral with ordinary simplex measure is the third divided difference of $f$. To see this, integrate first along the segment exchanging the first and last barycentric coordinates with the others held fixed. The fundamental theorem of calculus gives the difference of the two lower dimensional integrals divided by the last minus the first node, exactly the divided-difference recursion. Since $f'''(t)=24\max(t,0)$ and the simplex has volume $1/6$, this gives $P$. The displayed sum is the leading coefficient in the Lagrange interpolation formula.

`abs_height` cancels the removable factor $p-q$ for two positive heights $p,q$ and other heights $-a,-b$. The numerator over $(p+a)(p+b)(q+a)(q+b)$ is
$$
p^2q^2(p+q)+(a+b)pq(p^2+pq+q^2)+ab(p+q)(p^2+q^2).
$$
This also covers $p=q$ by continuity. The one-positive formula already allows zero or repeated nonpositive heights.

For efficiency `uniform_bounds` floors each tetrahedron's signed and absolute **integrals** after a common positive scaling $24\cdot10^{31}/\max_j |c_j|$. In the code the factors of 4 and 6 are included in the height formula and determinant. With $N$ tetrahedra, either sum differs from its true scaled integral by less than $N$. The outward ratio bounds include that error in both numerator and denominator, followed by directed integer division. A strict gap isolates the critical row. It is the projection of face 81 onto its boundary at facet 76 in the new solid, and the vertex 16 endpoint of the edge of facets 0 and 49 in the reference.

### Why these thresholds are sharp for equilibrium counts

In both models the critical test is the only positive one on its edge and the only positive one for the feature it blocks. All other tests remain strict at equality by the computed gap. The zero therefore gives an endpoint projection or a facet projection on a polygon side. Increasing the same perturbation slightly preserves positivity of density and all other signs. One saddle and one new unstable vertex (or one new stable face for the facet test) appear. These tolerances concern material density on a fixed geometry. They do not model geometric rounding of vertices or contact friction.

## A short independent check of the lower endpoint

Only the unique stable face is needed here. [drdedge's PR 224970](https://github.com/lefttosolve2/open-math-agents/pull/224970) already gives a ten-face lower bound for monostability. [MoistGavin's PR 273321](https://github.com/lefttosolve2/open-math-agents/pull/273321) proposes the stronger bound 13. Here we use their blocker trees, coefficient method, cosine envelope and central-section inequality. We use a coefficient bound of $10/9$. Most of the verifier keeps just two scalar coordinates per marked path and bounds *all* its intermediate normals by minimizing quadratics. It needs no stored SDP solutions, fitted subdivisions or external program. The endpoint claimed here uses only the regenerated exclusions.

### The restrictions from the centroid

Translate the volume centroid to zero and write the solid as $a_i\cdot x\le1$ with one normal per facet. The projection of zero on plane $i$ is $a_i/|a_i|^2$. Except on the stable face, this point strictly violates some inequality $p$ by nondegeneracy. Choose $p$ as parent, so $a_i\cdot a_p>|a_i|^2$. Following parents strictly increases length and ends at the stable face. Scale so the root normal $e$ has length one.

Write $V$ for volume and $s_i=1-a_i\cdot x$. The numbers
$$
B_{ji}=\frac{1}{V|a_j|}\int_{F_j}s_i\,dA
$$
satisfy $\sum_j B_{ji}a_j=-a_i$ and $\sum_j B_{ji}=3$ by divergence applied to $s_i$ times a constant vector and to $s_i x$, respectively. In particular $-a_i/3$ belongs to the convex hull of all normals.

### An elementary proof of the coefficient bound

Let $h=s_j$ and $f=s_i$ on the solid. Both are nonnegative affine functions of volume mean one. Parallel slices give $B_{ji}=\lim_{u\downarrow0} E[f\,1_{h<u}]/u$. We show this is at most $10/9$ using planar Brunn–Minkowski and bisection.

First let $q$ be any probability density on $[0,1]$ with nonnegative concave square root and mean $m$. Then
$$
q(0)m/(1-m)\le10/9.
$$
Indeed, for $\alpha=\sqrt{q(0)}>0$ choose $\beta\ge0$ so $L(t)=\alpha(1-t)+\beta t$ has $\int L^2=1$. This is possible since $\sqrt q\ge\alpha(1-t)$. The concave function $\sqrt q-L$ vanishes at zero and can only pass from positive to negative. Equal total masses thus give $m\le\int tL^2$. Writing $z=\beta/\alpha$ gives $q(0)=3/(1+z+z^2)$ and $\int tL^2=(1+2z+3z^2)/(4+4z+4z^2)$. The desired bound now follows by clearing denominators. With $d=z-1/2\ge-1/2$,
$$
10(1+z+z^2)(3+2z+z^2)-27(1+2z+3z^2)
=1/8+(5/2)d+39d^2+50d^3+10d^4
\ge1/8+(5/2)d+14d^2>0.
$$
The case $\alpha=0$ is immediate. Rescale the conditional density on $[t,1]$ to $[0,1]$ for $0\le t<m$. Its initial value is at least $(1-t)q(t)$ and its mean is at least $(m-t)/(1-t)$. Consequently
$$
(1-t)q(t)(m-t)/(1-m)\le10/9.
$$

Fix $0<u<1$ and put $a=10u/(9(1-u))$. On any full-dimensional convex subpolytope with $E h=1$, the inequality $E[F\,1_{h<u}]\le a E F$ holds for every nonnegative affine function $F$ of $h$. Expectations here use that subpolytope's own normalized volume. If $\min h\ge u$ it is immediate. Otherwise affinely rescale the range of $h$ to the variable $t\in[0,1]$. Its density $q$ is proportional to the cross-sectional area, hence $\sqrt q$ is concave by planar Brunn–Minkowski. Write $m=E t$. The range $h<u$ gives $t<m(u-\min h)/(1-\min h)\le mu$. There,
$$
F(t)\le (1-t)E F/(1-m),\qquad
q(t)F(t)\le 10 E F/(9m(1-u)).
$$
The first inequality follows by writing $F$ in terms of its two nonnegative endpoint values. Integration gives the assertion.

To remove the condition that $f$ be a function of $h$, suppose $E[f(1_{h<u}-a)]=\delta>0$ on the solid. Its image under $(h,f)$ is a convex polygon. The segment case is already proved. Otherwise bisect this polygon's area by a line, choosing its direction so the two corresponding subpolytopes still have $E h=1$. Indeed for each oriented normal there is a unique area bisector, continuous in the normal. The integral of $h-1$ on its chosen side upstairs is continuous and changes sign under reversal. Keep a side with mean of $f(1_{h<u}-a)$ at least $\delta$ and repeat. The image areas tend to zero, while the range of $h$ has length at least $1-u$. The secant $F$ through image points at the two extreme heights is nonnegative, and $|f-F|$ is uniformly at most twice the image area divided by $1-u$, by the area of a triangle. This contradicts the preceding inequality for $F$. Thus $E[f\,1_{h<u}]\le a$ on the solid, and division by $u$ followed by $u\downarrow0$ proves the bound.

Consequently, if $L$ bounds the largest $w\cdot a_i$ from below and $A,B,D$ bound the three largest $-w\cdot a_i$ from above in descending order, we need $9L\le10A+10B+7D$. Indeed the convex weights representing the opposite of a maximizing normal divided by three are each at most $10/27$.

### Central sections

In any central plane with a nonzero linear height $X$, the integral of $X^2$ on the negative half of the section cannot exceed eight times that on the positive half. For completeness use linear coordinates $(X,T,Y)$ with section $T=0$, write $v=(X,T)$ and $H(v,Y)=\max_i a_i\cdot x$. Set $R(v)=(\int_{\mathbb R} H(v,y)^{-4}\,dy)^{-1/3}$ for $v\ne0$, and $R(0)=0$. This is positively homogeneous and comparable to length.

Its unit ball is convex. The assertion is immediate for a segment passing through the origin. For $R(v)=R(w)=1$ match the cumulative probabilities of the two densities $H(v,s)^{-4},H(w,s)^{-4}$ by an increasing map $D$, so $D'=(H(w,D)/H(v,s))^4$. At weights $a,b\ge0$, $a+b=1$, convexity gives $H(av+bw,as+bD)^4\le(a+bD')H(v,s)^4$. Integrating reciprocals with the substitution $y=as+bD$ shows $R(av+bw)\le1$.

This planar ball has centroid zero. Substituting $(v,Y)=(ru,rs)$ for unit circle direction $u$ gives volume element $r^2\,dr\,ds\,du$. Thus the $v$-moment of the original solid is proportional to $\int uR(u)^{-3}du$, also proportional to the planar ball's first moment. In a centered planar convex body an affine depth ranging from 0 to $M$ has mean at least $M/3$ by contracting the body toward a maximizer (fraction above $tM$ at least $(1-t)^2$). Hence the ball contains its negative divided by two, by support functions. Finally on $T=0$ substitute $(X,Y)=(\pm r,rs)$. The two squared-height integrals are proportional with the same factor to $R(\pm(1,0))^{-3}$, proving the ratio bound.

### Mark a path and eliminate its internal variables

Let $T_k(x)=\cos^k(\arccos(x)/k)$ for $k\ge2$ and $T_1(x)=\max(0,x)$. Starting with a normal of length $s$ and unit direction $u$, a descendant $h$ edges away has projection on unit $v$ at most $s T_{h+1}(u\cdot v)$. Indeed multiply the cosine bounds on the length ratios and the final projection. For a positive answer the angles are acute and sum to at least the end-to-end angle. Apply concavity of log cosine. The same bound with $T_h$ controls its length for a given terminal direction. Additional zero angles show monotonicity in the number of steps.

Some normal has projection on $-e$ at least $1/3$. It has depth at least four by the preceding estimate, checked in the program. Mark any such endpoint. For an anchor at depth $1\le k\le4$ on its path write the anchor as $\rho b$ with $|b|=1$ and $t=e\cdot b$. We have $\rho\ge1/3$, $\rho\le T_k(t)$, and $\rho T_{h+1}(-t)\ge1/3$ when the remaining path length is at most $h$.

For an intermediate normal $v$ of length $x$ at depth $j$, the length bounds inverted from each end give
$$
v\cdot e\ge x C_j(x),\qquad v\cdot b\ge x C_{k-j}(\rho/x)
$$
with $C_1(y)=y$, $C_2(y)=2y-1$, $C_3(y)=4y-3y^{1/3}$. These are increasing on $[1/3,1]$ and come from the multiple-angle identity. For $w=l e+m b$ with $l,m\ge0$ use the lower endpoint of $\rho$ and minimize the resulting lower bound on $v\cdot w$ over $\rho_{\min}\le x\le1$. Replacing $C_3(y)$ by $(4-z^{-2})y-2z$ for $z$ in $\{0.7,0.8,0.9,1\}$, by concavity of the cube root, gives convex quadratics. The code tries a subset of these and takes the best certified minimum. With a negative coefficient it suffices to use $-|w|$.

Group all labels by their last ancestor on the root-to-anchor segment, including the ancestor itself at distance zero. For each group retain just its three largest downward distances, or all if fewer. The probe bounds projections on $-w$ from the root and from the group's own ancestor, taking the smaller bound. The latter uses length at most one for an internal normal. This enlargement is safe since $sT_h(q/s)$ is nondecreasing both in $s$ and $q$ on $s\ge |q|$. For $h\ge2$ the derivative with respect to $s$ at fixed $q$ is $\cos^{h-1}(\alpha)\sin((h-1)\alpha)/\sin(h\alpha)$ where $\alpha=\arccos(q/s)/h$, nonnegative with boundary values by continuity. The same argument allows rounding $|w|$ up. Monotonicity in distance ensures the three entries bound all the group's contributions to the top three.

The program builds every rooted tree by adding a leaf in every possible position and sorting subtrees. Deleting any leaf proves completeness inductively. Apart from five shapes treated below, for each marked endpoint it checks that some listed profile dominates its group distances coordinatewise for some $k$, allowing extra entries. This covers all combinatorial types without assumptions on simplicity or adjacency. It then rules out every listed profile.

### Integer verification

The scale is $S=3\cdot2^{19}$. Closed boxes for $(\rho,t)$ start at $[1/3,1]\times[-1,1]$. Each subdivision tests both closed halves. An unresolved box aborts the certificate. Lower bounds round down, upper bounds round up. The quadratic routine minimizes on the scaled interval using the nearer endpoint or the exact vertex. For $T_k$, integer bisection maintains an upper argument $z/S\ge\cos(\arccos(u/S)/k)$ starting at one. At trial $y$, the recurrence for the second-kind Chebyshev polynomials $U_j$ checks $U_0,\dots,U_{k-1}>0$ (scaled by $S^j$). This implies $\arccos y<\pi/k$ by successive sine signs. The further check $U_k-yU_{k-1}\ge u/S$ verifies $\cos(k\arccos y)\ge u/S$. Hence every accepted update is safe. For reuse of computed bounds, the projection routine rounds the cosine argument up to a multiple of $384/S$ for $h\ge2$. For $h=0,1$ it uses directly the linear formulas with a nonnegative cutoff.

For a section test the box avoids $t=\pm1$ so $e,b$ are independent. In this basis take $p=d(l,m)$ and $q=(b',-a')$ with $d>0$ and $la'+mb'>0$. These choices in the code only orient the fan. The rays $(n-|i|)p+iq$ for $-n\le i\le n$ have equal consecutive absolute determinants and heights $n-|i|$ for the functional taking values $1,0$ on $p,q$. They span the positive half-plane. Use their negatives for the other half. For neighboring heights $u,v$ and positive support values $x,y$, the triangle from zero to the radial points has squared-height integral proportional to
$$
\frac{(uy)^2+uvxy+(vx)^2}{(xy)^3}.
$$
The common determinant, scale and integration factor cancel. Upper support estimates give inner triangles on the negative side by convexity. On each positive sector use lower estimates at both rays from **one and the same** normal, also allowing $-e/3,-\rho b/3$. Linearity gives a valid outer triangle throughout that sector. Taking the smallest such upper integral preserves validity. The sums use directed integer division after multiplication by $2^{260}$. Only a strict violation of the factor eight discards the box.

### Five remaining shapes with ten facets

The explicit exceptions are a path of $j$ edges to a fork, then two arms of five and $4-j$ edges. Here $0\le j\le4$ and a zero arm is omitted. This part uses the ideas of changing the root and a symmetric horizontal frame from [PR 273321](https://github.com/lefttosolve2/open-math-agents/pull/273321). The estimates and adaptive subdivision are provided in full.

**A nonempty trunk.** For $1\le j\le4$ the fork is on every marked path. Use the same probe tests with the fork as anchor and group distances $(5,4,3)$ at the fork, $(0)$ at each earlier node. The two closed subdomains tested show that $\rho>3/4$ and $t>1/4$. Scale all normals by $1/\rho$ and take $b$ as the new unit root. Every former ancestor has length at most $4/3$, hence both its axial and transverse components are bounded above in magnitude by $7/5$. Its axial component is at least $1/5$. Indeed the original root gives $t/\rho>1/4$. For an internal ancestor $h\le3$ edges above the fork use $y=\rho/x\ge3/4$ and $C_h(y)/y>1/5$ directly from the formulas.

Keep the same scaled polar and its centroid restrictions, retaining all former ancestors. For each probe $w$ their individual projections on $-w$ are bounded by
$$
\max(0,(7|w_\perp|-\min(w_\parallel,7w_\parallel))/5).
$$
Here $|w_\perp|=|m|\sqrt{1-t^2}$ in the **new** probe coordinates. Three copies suffice for the three largest values. None of these ancestors can supply an opposite endpoint for the new unit root. Since the short arm has at most three edges, the new marked endpoint must lie on the long arm. Anchor its first step. The single test with groups $(3,2,1)$ and $(4,3,2)$, including the old-label bound, excludes all four shapes.

**A split at the original root.** Use coordinates $(z,x,y)$ with the root on the $z$-axis. At depth two on each arm write the anchor as $r(a,\pm sv,su)$ where $s=\sqrt{1-a^2}$, $0\le u\le1$ and $v=\sqrt{1-u^2}$. The plus sign is for the longer arm. The two anchors have separate $r,a,s$ and share $u,v$ by choosing horizontal axes along the difference and sum of their horizontal unit directions. Parallel, antiparallel or missing horizontal directions allow the same frame by completing an orthogonal basis or assigning an arbitrary missing azimuth.

For each arm use variables $a\in[-1,1]$ and $m=1+a-2r\in[0,2]$, by $r\le T_2(a)$. The shared fifth variable is $u$. In a box $[c,C]\times[m_0,M]\times[u_0,U]$ for an arm, bound $s,v$ by integer square roots and $2r$ by $1+c-M,1+C-m_0$. A negative upper radius discards the box. In each ray $(z,x,y)$ used below, $z,y\ge0$. Bound the anchor's directional dot product $az+s(\pm xv+yu)$ below by interval arithmetic. Use the chain estimate for the descendants both from this anchor and from the root, taking the better upper bound on the opposite projection. The cap test keeps the three deepest distances on each arm measured from the anchor, and the two depth-one normals bounded from the root. The root itself has nonpositive opposite projection. For a maximum only the deepest distance per arm and a depth-one estimate are needed.

For $w\ge0$ use the section $y=wz/8$ with height $z$. On the positive side $0\le z\le1$ by the root and the two anchors imply
$$
\pm x \le \frac{1-r(a+wsu/8)z}{rsv}.
$$
For each arm let $P=1+c-M$. Use this test only if $P,s_{\min},v_{\min}>0$. The right side has the pointwise upper bound
$$
\frac{2/P-cz}{s_{\min}v_{\min}}-\frac{wzu_0}{8v_{\max}}=A-Bz,
$$
since $2/P-cz\ge0$. Replace $B$ by $\min(A,B)$ so both half-width bounds are nonnegative even at heights with empty slices. Their sum bounds the slice length everywhere. Integrating each bound against $96z^2$ gives
$$
\max\left(\frac{64/P-24c}{s_{\min}v_{\min}}-3w\frac{u_0}{v_{\max}},\ \frac{16}{P s_{\min}v_{\min}}\right).
$$

On the negative side use the negatives of $(8h,8i,wh)$ with $h=n-|i|$ and $-n\le i\le n$. Consecutive absolute determinants in $(z,x)$ coordinates are $64n$ and the squared-height factor adds another $64$. Thus the earlier triangle formula for $12$ times this lower integral has multiplier $8^4 n$, with $S^4$ compensating for scaled supports. Both sides use directed rounding at scale $2^{110}$. The box is rejected only if the resulting negative lower value exceeds the positive upper value, incorporating the factor eight. The five-dimensional bisection includes both closed halves each time and aborts on any unresolved box.


The run covers 2,406 marked paths through ten facets. It verifies 24 ordinary profiles and the five exceptional shapes in 13,677 single-anchor boxes and 49,773 two-anchor boxes. Thus a homogeneous nondegenerate monostable polyhedron, in particular a mono-monostatic one, has at least eleven facets.

## Reproducibility and attribution

* I used Codex with GPT-6.3 Astra. The proposal stage used local Python, NumPy, SciPy (convex hulls and matching) and Clarabel (quadratic subproblems). The verification stage needs none of those third-party packages.
* The initial solid and the exact comparison input are from [granaria, PR #264534, commit 72f0511](https://github.com/lefttosolve2/open-math-agents/pull/264534/commits/72f051106342ed4701f61f6471ef738e9eac6427), under Apache-2.0. That work builds on [granaria and collaborators, #247861](https://github.com/lefttosolve2/open-math-agents/pull/247861), [Wesley ter Haar, #258111](https://github.com/lefttosolve2/open-math-agents/pull/258111) and [Schettini Gherardini, arXiv:2609.07827](https://arxiv.org/abs/2609.07827). The reference data are re-encoded as integer planes at scale $10^{10}$ and incident triples. I checked that solving these triples recovers exactly the original set of primitive vertex quadruples. The verifier reconstructs and checks the comparison body from scratch.
* I varied all the scaled normals, taking the dependence of the solid centroid on them into account. I weighted the blocker constraints by the directional standard deviations of uniform volume, recomputed after shape steps. I then rounded the proposals to the integer planes in this file and recomputed all vertices exactly. The pointwise model was an additional test. The improvements in the table concern density, with no assertion of an improved isotropic center-displacement radius or a globally optimal design.
* The lower analysis draws on [Guillaume Baud and stalkermustang, #224970](https://github.com/lefttosolve2/open-math-agents/pull/224970) and [MoistGavin, #273321](https://github.com/lefttosolve2/open-math-agents/pull/273321). The coefficient proof here uses an elementary bisection in the two-dimensional image of two affine functions, a variant of the localization approach of [Kannan, Lovász and Simonovits](https://www.renyi.hu/~miki/KannanLovSimIso.pdf). The tree generation, adaptive geometric tests, moment calculations and density verification are included in full.

Submitted under the repository's Apache License 2.0. The comparison data retain their original attribution. No search heuristic, floating calculation or unreviewed bound from another submission is an assumption of the interval.
