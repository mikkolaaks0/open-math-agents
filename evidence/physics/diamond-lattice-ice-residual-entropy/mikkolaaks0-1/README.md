# Cubic ice with nested repeat sets and side-sensitive mark weights

For the [diamond lattice](https://lefttosolve.com/physics/p/diamond-lattice-ice-residual-entropy) the exact rational certificate below gives
$$
1.507014848084\le w\le 1.52769873835.
$$
The lower claim is conservative. See the last line of the replay for the actual bound rounded down to twelve decimal places. The upper endpoint uses [Chen and Ran, Appendix F](https://arxiv.org/abs/2608.07613v2), as in the project brief. [#270725](https://github.com/lefttosolve2/open-math-agents/pull/270725) proposes a tighter upper endpoint. The exact value remains open.

I modified the computation and proof of [Ajaypal260, #285033 at 3ee308cbc70a708c11ad6fc833f362492896d00b](https://github.com/lefttosolve2/open-math-agents/pull/285033/files) under Apache-2.0. That proposal reports a replay lower bound of 1.507014848083. The new verifier requires a strict improvement, even compared with the replay. The changes are in Sections 6 through 8. The split of isolated marks restricts the allowed residual words, only eligible long trails pay the overlap charge, and a nested allocation of the available mass keeps the minimum number of repeated visits in the pressure bound. Run with Python 3.12 and assertions enabled.

## Provenance

The predecessor by Ajaypal260 adapted [simondev-yt-bot's #275128 at 1ba9c79c9cf992a5980daf93fb19dd366c35f89a](https://github.com/lefttosolve2/open-math-agents/pull/275128/files) under [Apache-2.0](https://github.com/lefttosolve2/open-math-agents/blob/main/LICENSE). That work supplied the open wedges and double charge, adapting [MoistGavin's #267660 at f8f2940841fb35a17c67c632c28f859babd72cda](https://github.com/lefttosolve2/open-math-agents/pull/267660/files), including the window statistics, pressure framework and auxiliary estimates. Its changes included cached final segments in the midpoint census, full directed histograms through 32, a binary adder for overlap counts, directed avoidance floors and competition in all three late stages.

MoistGavin in turn adapted [rgoldman73-dev's #263654](https://github.com/lefttosolve2/open-math-agents/pull/263654) at `d78df90622d028a23ba55a28454e855b8a90cf8a` under Apache-2.0, retaining the positive expansion, tour and slab counts, isolated-mark calculation and substantial portions of their explanations in Sections 1–3 and 6.

## 1. Positive expansion and activity budget

Work in a periodic box of $N$ sites. In the covering lattice, sites A and B have four integer coordinates summing to 0 and 1 respectively. From A one adds a unit vector $e_i$ to reach B. We use only bounded local objects in the estimates, including the unions of intersecting tours. For all sufficiently large periods they lift, and counts per site and local symmetries are those of the cover. One can project all translates of a bounded pattern and use its symmetries on the cover even if the box shape breaks some of them.

For signs $s_i$ of bonds relative to A-to-B, the indicator of two in and two out at either type of site is

$$
\frac38\left(1-\frac13\sum_{i<k}s_i s_k+s_0s_1s_2s_3\right).
$$

On summing the product over all $2N$ bond signs, the terms correspond to even edge sets $T$. The number of degree-two sites is $|T|-2j(T)$ where $j(T)$ counts degree-four sites. It is even by bipartiteness. Thus the configuration count satisfies

$$
E=(3/2)^N\sum_T 3^{-|T|}9^{j(T)}.
$$

At each degree-four site split the 9 into three possible pairings worth 1 each and one four-way junction (a mark) worth 6. Split paired passages apart, then take connected components. Each component is Eulerian. Divide its weight equally among the ways of pairing its marks to obtain one circuit. A tour is such an edge-simple closed trail up to reversal and cyclic shift. Two tours may meet at a site provided they have disjoint edge sets. In reverse, given a family of these tours, mark arbitrary subsets of their internal double visits, keeping every other passage paired. This recovers the decoration and the chosen resolutions, including the forced pairing wherever two tours meet.

Consequently $E/(3/2)^N$ is a partition sum over edge-disjoint families, multiplying activities within each family. A specific set of $r$ marks on a length-$L$ tour contributes $3^{-L}6^r$ divided by its number of one-circuit resolutions. We may lower activities, including to zero.

After suppressing fixed passages the marks form a connected four-regular multigraph. Reading an Euler circuit produces a cyclic word with each letter twice. `max_refinements` enumerates these words in order of first appearance of the labels. Smoothing one vertex tries all three pairings. A loop must join the two remaining stubs in one of two ways. A vertex isolated with two loops gives zero if others remain and two if it is last. This gives bounds

$$
(C_0,\ldots,C_6)=(1,2,6,16,44,132,372),\qquad C_r=3^{r-6}C_6\quad(r>6),
$$

since after smoothing $r-6$ marks a viable choice still has a connected kernel. For $j$ double visits define

$$
F(j)=\sum_{r=0}^j {j\choose r}\frac{6^r}{C_r}.
$$

Use $F(j)3^{-L}$ on every tour through length 32 for the first interpolation. Section 6 adds more at marked junctions.

## 2. Short tours and single cuts

Fix a passage along bonds 0 and 1 at the origin. Split the rest into two trails of $L/2-1$ edges from a common midpoint to the two neighbors, omitting both root bonds. The radius-16 ball suffices by the shorter route around the tour. The stabilizer of the passage swaps labels within each of the two pairs independently, so one midpoint per orbit suffices with its multiplicity. Six possible passages per site and $L$ passages per tour give the density multiplier $6/L$.

In **count_at_midpoint** each bit represents a right path. The right vertex list includes the midpoint. The left list consists of the root and all vertices after the midpoint on the left trail. Together they have $L$ occurrences. For a compatible pair, their within-list repeat counts plus their number of common vertices give the repeat count of the whole tour. A repeated left vertex can never occur on a compatible right list since the degree is four.

Initialize five bit planes with the right repeats and increment for right membership of the root. As the left prefix grows, remove right paths using its edges. On a new vertex, add its right membership mask to the counters by binary carry. On a repeated vertex, increase the common offset. Cache suffixes of six edges (or the remaining length if shorter) by their starting vertex. Each suffix supplies its forbidden right paths, its internal repeats, the set of its vertices after its start, and bit planes counting their right memberships. Add one offset per distinct suffix vertex already seen in the prefix. These vertices cannot occur on surviving right paths, so adding all the suffix membership planes is valid. The five planes suffice since even all repeats together are below 32. The length-32 census gives 92,295,886,080 anchored passages.

For lengths 16 through 32 use the ordered pair 0,1 and reduce midpoints by swapping only 2 and 3. Use the full stabilizer at smaller lengths. The ordered calculation also gives the run counts in Section 7.

For longer tours use $H=x_0+x_1-x_2-x_3$. Call a half-integer level crossed by exactly two tour bonds a cut. Removing those bonds leaves an upper and a lower trail (caps) on disjoint sets of layers. Their internal lengths $k,n$ are even and $k+n+2=L$. Generate cap prototypes of lengths through $M=22$ from zero in $H\ge0$ ending on $H=0$. Include the empty trail. `halfspace_paths` fixes the first label from each of the pairs $(0,1),(2,3)$ and restores the swaps. Until the second pair occurs the only nonempty canonical prefixes alternate 0 and 1, as a repeated bond is forbidden.

Use the anchor $0\to e_0$ upwards. For $R(x)=(x_2,x_3,x_0,x_1)$ the endpoints from prototypes $u,v$ are $e_0-Ru$ above and $Rv$ below. Subtracting $e_0$ or $e_1$ from the upper endpoint imposes $v=-u$ or $v=e_2-e_3-u$. Skip $v=-u$ for $u=0$ to keep the crossing bonds distinct. Once a cut is selected uniquely, every tour gives two upward anchor choices. The $2N$ upward bonds are equivalent by translations, label swaps and sublattice exchange combined with $R$. Thus the fixed-anchor count is already per site.

**Balanced choice.** Among cuts minimize $|n-k|$, breaking a tie in favor of smaller $n$. Retain it if both lengths are at most $M$. As the cut rises, $n$ strictly increases, so only the closest cut on each side needs testing. In a prototype let $U_i$ count upward crossings at $i+1/2$. The first $U_i=1$ gives the nearest interior cut, whose far side has length $f=2\sum_{m>i}U_m$. Use $-1$ for no such cut. A lower competitor with far length $f<n$ wins exactly when $f\ge k$, and an upper one with $f'<k$ wins exactly when $f'>n$. Thus `balanced_cuts` tests $f<k$ and $f'\le n$. Counts at $L\le32$ here only cross-check the full census.

If the caps have $j,h$ repeated visits, use $F(j)F(h)3^{-L}$. In a one-circuit resolution each side has to connect its stubs by a single covering path. Closing the two stubs temporarily bounds the number of choices by the corresponding $C_r$ on each side. Multiplying the bounds and summing over mark sets gives the stated weight.

## 3. Consecutive cuts and slab chains

List all cuts from top to bottom. Take the **first** at which the upper cap length exceeds $M$, and its predecessor, if both exist. Require the lower cap at the first oversized cut to fit. Write $k$ for the upper length at the predecessor, $n$ for this lower length, and $t$ for the increase in upper length between the cuts. Require

$$
k,n\le22,\quad k+t>22,\quad n+t>22,\quad t\le20,\quad L=k+n+t+2.
$$

At and above the predecessor the lower length is too large. At and below the other cut the upper length is too large. This makes the two-cut family disjoint from Section 2. Conversely the inequalities and consecutiveness identify the unique ordered pair without consulting more distant cuts. Here $30\le L\le66$. Keep only $L>32$, since all shorter lengths are already fully counted.

The slab contains two ordered legs connecting its top and bottom layers. Indeed, the tour segment on the upper side of the lower cut enters and leaves the upper cap exactly once. Each leg may have length zero. If there are $d$ layers, every internal level has at least four crossings, as it is traversed in both directions and cannot be a cut. Thus $t$, the sum of leg lengths plus the two upper crossing bonds, is at least $2+4(d-1)$.

The count in `slab_census` constructs the **extended upper prototype** for the lower cut.

1. Start with a cap from zero to $(a,-a,c,-c)$. Step down from its two ends using labels 2 or 3. At depth $h=-H$ the two coordinates $(x_0,x_2)$ specify a site, since parity fixes the sublattice. The ordered entrance separation is $(a,c+\delta)$ for $\delta=-1,0,1$ with multiplicities $1,2,1$. Omit $\delta=0$ if $a=c=0$ because of bond reuse.
2. In `slab_extensions` generate each leg starting at depth 1, ending at $d$ and confined to these layers. The remaining length test reserves the distance to the bottom and at least $d-1$ bonds for the other leg. Combine walks meeting the length and crossing tests. First tabulate pairs as if their vertex sets were disjoint, keyed by length, relative displacement and repeat count. For a vertex on each walk at equal depth there is exactly one entrance offset bringing them together. Accumulate those offsets from the two **sets** of vertices. Each coincidence adds one to the repeat count. Remove the pair entirely at offsets identifying an edge, tested by its shallower endpoint and label. This computes $s=t-|V_1\cup V_2|$ repeated visits on the slab, including at endpoints, with the second leg translated into position.
3. Reverse the first leg, cross to the cap, follow it, cross back, then follow the second leg. Move the first bottom endpoint to the origin. For even $d$ this is a translation. For odd $d$ apply $-R$ to the differences to exchange sublattices while preserving height, taking the terminal separation $(A,B)$ to $(-B,-A)$. The extended prototype now matches the lower cap exactly as in Section 2. The anchor is at the **lower** cut, so the same per-site normalization holds. The order of the legs is fixed by that anchor.

For repeats $j,s,h$ in the upper cap, slab and lower cap, use $F(j)F(s)F(h)3^{-L}$. The sets of sites lie on disjoint layers. In any global one-circuit resolution, each cap has to form one path. Contract each to an artificial edge joining its two slab stubs. The resulting closed slab must also be a single circuit, so its marks have the same kernel bound. This proves the product estimate even for coincident endpoints.

For all the long tours, average the assignments over coordinate permutations and sublattice exchange, including zeros for unselected tours. Every term bounds the same tour's true activity from below, so their average is admissible. This restores symmetry on edges and on pairs of incident edges. Each class $i=(L_i,j_i)$ retains its computed total activity per site $S_i$, and the largest assigned weight before averaging is still an individual upper bound $c_i$.

### Several successive slabs

For any cut write $k$ for the length of the cap above it, $n$ for the length below it, both excluding its two crossing bonds. Descending the cuts strictly increases $k$ and strictly decreases $n$. A gap to the next cut changes these lengths by $+t,-t$ respectively. With $M=22$, choose

* the **lowest** cut whose upper cap still has length at most $M$, and
* the **highest** cut whose lower cap still has length at most $M$.

Require the former to be strictly above the latter. Thus nowhere can both caps fit simultaneously. Denote the first upper length by $k$, the final lower length by $n$ and the successive increments by $t_1,\ldots,t_p$. The tests for these two extremal choices are precisely

$$
k,n\le M,\qquad k+t_1>M,\qquad n+t_p>M.
$$

The case $p=1$ is the single slab above. The new family requires $p\ge2$. Every intermediate gap comes from the same primitive slab enumeration and has $2\le t_i\le20$. The crossing test excludes hidden cuts inside each slab. Cuts inside the exterior caps have no effect on the two extremal choices. Each construction therefore specifies its cuts uniquely. Its length satisfies

$$
50=2(M+2)+2\le L=k+n+2+\sum_i t_i\le144
$$

where the upper limit is an imposed truncation. Both overshoots are even. No short, balanced or single-slab tour is reused.

**Transfer.** In `renewal`, describe a partial upper cap by its internal length and ordered endpoint difference $(a,-a,c,-c)$ in the prototype coordinates. To attach another slab, first make the two downward steps with the same three displacement changes and multiplicities as above. Then look up the two legs and transform the output difference to the new prototype coordinates. New legs occupy strictly lower layers, so no older vertex or edge can be reused. The displacement and the two crossing choices carry all information needed at the interface. For a partial cap that will receive another slab, require $|a|,|c|\le5$. No such restriction is imposed on the two exterior caps or the final slab output. For an original cap $|a|+|c|\le k/2\le11$ by the number of unit steps. Thus all required entrance offsets are in `seps`. Discarding any construction could only reduce the lower bound.

For the initial transition enforce $k+t_1>M$. After that, `rules` either advances another slab or closes with it and a lower cap satisfying $t_p+n>M$. The last cut supplies the anchor. Reversing the construction from its ordered anchor determines the two legs at every intervening level and all the coordinate changes. There are precisely two anchor choices before fixing the upward bond. As in Section 2, the fixed-anchor sum gives mass per site, with symmetry restored by averaging. The pruning test uses the fact that the last increment, lower cap and two final bonds add at least $M+4$.

In any resolution giving one circuit, the portion above each cut must be a single covering path. Otherwise a closed component would be stranded there. Contracting that path to a single edge gives the same local bound as for a single slab. Repeating from the top bounds the number of resolutions by the product of the corresponding kernel bounds on the separate layers. Hence use $3^{-L}$ times the product of $F$ over both caps and every slab. A slab of increment $t$ has $t$ vertex occurrences including its two legs' endpoints, counted with multiplicity along the legs, so its local repeat count is exactly the one used in `slab_extensions`.

The program stores the local factor for a piece of length parameter $t$ with $j$ repeats as $682^{t/2}F(j)$, checking integrality. The last two crossing bonds supply another factor of 682. At fixed total length divide by $682^{L/2}3^L$. The code first compares the resulting one-slab masses at every length above 32 with the separate census by repeat counts. Only the multiple-slab masses are passed to the late interpolations in Section 8.

## 4. Pair statistics

Let $z_g$ denote the initial activities just described. Write $g\sim h$ for sharing an edge, including self-intersection of a tour with itself in this relation. For class $q$ define

$$
W_g(q)=\frac1{S_q}\sum_{h\in q,\ h\sim g}z_h,\qquad
m_{iq}=\mathbb E_{g\in i}W_g(q),\qquad
\Pr_i(g)=z_g/(NS_i).
$$

The mean is symmetric in $i,q$. Each tour contains $L_q$ edges and $L_q+4j_q$ incident edge pairs, since a double site contributes six pairs. In units of $S_q$, put

$$
a_q=L_q/2,\quad p_q=(L_q+4j_q)/6,\quad d_q=a_q-p_q.
$$

These are the masses through one edge, through an adjacent pair, and through one while missing the other. Write $A=\sum_q S_q a_q$ and $B=\sum_q S_q p_q$. These totals sum the active classes through the current length at their full weights. Sections 4 and 5 use only the short tours, balanced cuts and single slabs. Splice bonuses and chains of several slabs are reserved for later.

`directed_conflict` computes $U_{iq}$ as the smaller of two upper bounds for $W_g(q)$, using the short-gap refinement of [#262064](https://github.com/lefttosolve2/open-math-agents/pull/262064).

* Start the source traversal at a singly visited vertex, which exists at maximum height since only two bonds descend. Charge the first common edge. The initial edge costs $a_q$, each later one at most $d_q$ because the preceding edge is absent. At a second departure from a repeated site all three other bonds have already occurred. Evenness rules out a first hit there. This gives $a_q+(L_i-1-j_i)d_q$.
* Write the cyclic binary word of membership of the source edges in the target. The total weight of transitions $10$ is $L_i d_q$. A nonconstant word with $r$ such transitions overcounts an intersection by $r-1=\sum_D(1-D/L_i)$ over distances to consecutive transitions. For $8\le L_i\le62$ count just distances 2 through 6 using an eight-edge window. For uniform targets through 20, `gap_discounts` enumerates all edge-simple windows up to label symmetry and counts rooted targets with a transition at zero and their next one at $D$, removing hits as it goes. With counts $n_D$ subtract the minimum over windows of $\sum_D (L_i-D)n_D$ divided by the target tour density. This includes the factor $L_i$ for window starts. Otherwise subtract zero.
* The transition count also needs a term for full coverage. Equal supports require equal classes and allow at most $C_{j_q}$ tours by resolving the whole support, giving $C_{j_q}c_q/S_q$. Strict containment requires at least six extra edges, since the difference is even and the lattice has girth six. It also requires more double visits, since the difference must touch a degree-two site of the source. When possible bound this term by $p_q$, otherwise use zero.

### Weighting the windows

The pointwise bounds $U_{iq}$ matter below even when the mean can be improved. To estimate the mean, first use the smaller of the two pointwise bounds in either direction. I sharpen the transition estimate for a uniform source class $i$ of length 18 through 32 and uniform targets $q$ through length 20 with $L_q\le L_i$. Let $\rho_i$ be the number of source tours per site, and define the cost of a directed window $w$ by
$$
 c(w)=\sum_{D=2}^6(L_i-D)n_D(w),\qquad c_*=\min_w c(w).
$$

The previous estimate subtracts $c_*/\rho_q$. Averaging over uniform tours and a uniformly chosen directed starting passage instead subtracts $\mathbb E c(w)/\rho_q$. Indeed a tour has $L_i$ starting positions in either direction and the factor $1/L_i$ in the transition correction cancels. Each target of this class has weight $S_q/\rho_q$. The target masks in `gap_discounts` run through all targets containing the window's first edge. They count a gap only if the second edge is absent and the indicated next transition is the first one encountered. The code identifies a window by renaming its four possible bond labels in order of first appearance. Translation, coordinate permutations and sublattice exchange preserve the counts.

The following histogram is sufficient. Fix the unordered root pair 0,1 as in Section 2. There are $L_i\rho_i/6$ anchored passages, hence $D_i=L_i\rho_i/3$ directed ones. Every possible root pair is equivalent. For a given midpoint the left half ends beyond bond 0. In `count_at_midpoint` store the last six left labels in reverse order and prefix 1,0. This gives the directed window traversing the root from bond 1 to bond 0. All admissible right paths represented in the same bitset bin have the same window and the same number of double visits.

For all recorded lengths 18 through 32, swapping labels 2 and 3 preserves the canonical window. The full distribution starting 1,0 is counted. Globally swapping 0 and 1 gives the same canonical histogram in the other orientation, so double the histogram. The program checks $\sum_w N_i(w)=D_i$ for these frequencies. Add
$$
 \frac{\sum_w N_i(w)(c(w)-c_*)}{D_i\rho_q}
$$
to the amount subtracted in the transition bound. Use the improved mean bounds in both directions where available.

For both lengths at most 18, or both at most 20 with the shorter at most 16, `short_conflicts` computes the mean exactly. Root both tours at the same edge, divide each ordered pair's contribution by its number of common edges and multiply by two edges per site. Dividing by the product of tour densities gives $m_{iq}$. The six permutations fixing the initial label act freely, since a closed trail requires at least three labels. The code checks multiplicities against the densities and checks each exact mean against the upper estimates. Denote the resulting exact mean or upper bound by $M_{iq}$.

In **merge_masks** each bit position records one target. Three planes of equal weight are replaced by their XOR and a carry plane of twice that weight for the positions having at least two ones. A final pair at each weight is treated by a half adder. Splitting by the resulting bits and adding the anchor gives the full common-edge count.

### Lower bounds on competitors

For any tour $b$ of class $h$ and any edge $e$ of $b$, the normalized mass of class $q$ meeting $b$ while missing $e$ is $W_b(q)-a_q$. Two adjacent edges already give the lower bound $d_q$. Counting incidences on all $L_h$ edges gives $W_b(q)\ge L_ha_q/L_q=L_h/2$, since a target contributes to at most $L_q$ incidences.

I also use the first $m=\min(8,L_h)$ edges of the traversal. For a uniform class $q$ through length 20, `window_minima` counts the targets meeting this segment by their **first** common edge. Root at that edge and read the preceding segment backwards. Its normalized label word indexes the count of rooted targets avoiding all earlier edges, found by intersecting complements of the edge masks. Divide the sum of the disjoint counts by $\rho_q$ and minimize over windows. These windows include every edge-simple eight-step trail up to symmetry. A six-edge prefix is always extendible to eight steps. Away from the start the endpoint has odd used degree and a free incident edge. A closed trail stranded at its start with four used edges there would contain two circuits and have length at least twelve. Write $J_{mq}$ for this minimum, or zero for other target classes.

Consequently the program uses the pointwise bound
$$
 W_b(q)-a_q\ \ge\ R_{hq}=\max(d_q,(L_h-L_q)/2,J_{mq}-a_q).
$$

## 5. Charging for competing neighbors

Here is the pressure estimate in `multiscale_pressure`. Turn on one length $L$ at a time in increasing order. At a stage let $t_q$ be 1 for earlier lengths, $u\in[0,1]$ for the current length and 0 for later lengths. For $b\in q$ write $x_b=t_qz_b$. Let $Z(R)$ be the partition sum restricted to a set of tours $R$, with $Z$ for the whole set. Write $\Gamma(g)$ for the closed neighborhood and $Z_{\rm out}(g)$ for deletion of that neighborhood. Differentiating by $u$ gives

$$
\frac1N\frac{d}{du}\log Z
=\sum_{i:L_i=L} S_i\,\mathbb E_{g\in i}\frac{Z_{\rm out}(g)}{Z}.
$$

**Directed avoidance floor.** For each live class $h$ write $n_h=L_h-1-j_h$. In any restricted set group the neighbors of $b\in h$ by first edge shared with $b$, starting from a singly visited vertex. Each group is a clique. The second departures are empty by Section 4. Keep the initial group and $n_h$ others, padding with zeros if necessary. Bound each mass by its unrestricted value at full weights of the live classes. The initial group then has mass $A$. The sum of the other masses is at most $\sum_q S_q(U_{hq}-a_q)$ since the full first clique has normalized mass exactly $a_q$ in class $q$. Define
$$
 d_h^*=\left\lceil\frac{\sum_q S_q(U_{hq}-a_q)}{n_h}\right\rceil_{20},\qquad
 f_h=\left\lfloor\frac1{(1+A)(1+d_h^*)^{n_h}}\right\rfloor_{20}.
$$
The subscript specifies 20 decimal places with rounding in the displayed direction. Inserting a clique of mass $x$ increases the partition sum by a factor at most $1+x$. AM-GM on the last $n_h$ factors gives the uniform lower bound $f_h$ on the probability of avoiding the neighborhood of $b$. This works even if $b$ was absent.

**Two deletion orders.** Fix $g\in i$. Assign its entire closed neighborhood, including $g$, to $L$ cliques by first shared edge as above. Keep the assignment fixed. Delete the cliques in order, then repeat the calculation from scratch in reverse order. For a clique $C$ just deleted and remaining set $R$, the exact factor in the telescoping product for $Z/Z_{\rm out}(g)$ is

$$
\frac{Z(R\cup C)}{Z(R)}
=1+\sum_{b\in C}x_b\frac{Z(R\setminus\Gamma(b))}{Z(R)}.
$$

For $b\in C$ of class $h$ let $e$ be its assigned edge of $g$. Write $Q=R\cap\Gamma(b)$. A tour using $e$ can be assigned to a different clique by an earlier hit. For the following bound take only
$Q_0=\{a\in R\cap\Gamma(b): e\notin a\}$.

**Inserting several cliques.** Order the edges of $b$ around its circuit starting at $e$. Partition $Q_0$ into cliques $J$ by first hit in this order. Each first hit misses its predecessor since $e$ is excluded. Put
$$
 y_J=\sum_q\sum_{a\in J\cap q} x_a f_q,\qquad
 Y=\sum_J y_J,\qquad G=\sum_q S_q f_q d_q .
$$
Use all live classes in the sums. We have $0\le y_J\le G$. Also $Y\le n_hG$ since the normalized mass of targets meeting $b$ but missing $e$ is $W_b(q)-a_q\le n_h d_q$. This last estimate can start from a singly visited site independently of where $e$ is on $b$.

Starting from $R\setminus Q$, put back just the cliques of $Q_0$, one at a time. Every insertion increases the partition sum by a factor at least $1+y_J$ by the exact clique identity and the avoidance floors in the restricted set already present. Other elements of $Q$ can only increase the result. Thus
$$
 \frac{Z(R\setminus Q)}{Z(R)}\le\prod_J(1+y_J)^{-1}\le(1+G)^{-Y/G}.
$$
The second step uses concavity of $\log(1+x)$ on $[0,G]$. The final expression is convex in $Y$. Its secant over $[0,n_hG]$ bounds it above by $1-2\lambda_h Y$ whenever
$$
 0\le 2\lambda_h\le\frac{1-(1+G)^{-n_h}}{n_hG}.
$$
**saturation** rounds $G$ upward to 20 places and then the fraction downward to 20 places before halving it. The fraction decreases since it is the average of $(1+G)^{-m}$ for $1\le m\le n_h$. In particular $2\lambda_h D_h<1$ with $D_h=n_hG$.

Every tour meeting $b$ but avoiding $e$ lies outside $C$. It remains present at this deletion in at least one order. For each class $q$ these tours have mass $S_q(W_b(q)-a_q)$ before scaling. Thus the sum of the factors minus their constant terms, averaged over the two orders, is at most

$$
 V_g=\sum_h\sum_{b\in h,\ b\sim g} x_b
 \left[1-\lambda_h\sum_q t_q S_q f_q(W_b(q)-a_q)\right].
$$

**Averaging competitors.** Average over $g\in i$ and exchange the sums to obtain
$$
 \mathbb E_i V_g=\sum_h t_h S_h
 \left[m_{ih}-\lambda_h\sum_q t_q S_q f_q
 \mathbb E_{b\in h}\big[W_b(i)(W_b(q)-a_q)\big]\right].
$$
The product expectation is at least $m_{ih}R_{hq}$. When $m_{hq}$ is known exactly, also use
$$
 m_{ih}(U_{hq}-a_q)-U_{hi}(U_{hq}-m_{hq}),
$$
obtained by bounding $W_b(i)(U_{hq}-W_b(q))$ in expectation. Take the larger of the applicable lower bounds. As functions of $m_{ih}$ both slopes are at most $(L_h-1-j_h)d_q$ by the pointwise first-hit bound. After weighting, the slope of the subtracted terms combined is at most $\lambda_h D_h<1/2$. Therefore the full bracket is increasing and replacing $m_{ih}$ by $M_{ih}$ gives an upper bound. In particular the improved window means are used only where means suffice.

### Extra charge for an open wedge

I also use the open-wedge improvement from [#275128](https://github.com/lefttosolve2/open-math-agents/pull/275128). If a competing tour $a$ meets $b$ but does **not** meet $g$, it belongs to neither the assigned clique nor any of the deleted cliques. In both deletion orders it is in $Q_0$ when the clique containing $b$ is removed. The first charge above already counts it once. Its contribution to $Y$ in the other order can be counted as well. In particular, define
$$
 E_{ihq}=\mathbb E_{g\in i}
 \sum_{b\in h,\ b\sim g}\frac{z_b}{S_h}
 \sum_{a\in q,\ a\sim b,\ a\not\sim g}\frac{z_a}{S_q}.
$$
The sum of the two $Y$ terms for a given $g,b$ counts every competitor missing the assigned edge at least once, and every competitor missing $g$ at least twice. The upper cap on **each individual** $Y$ is unchanged. Thus in bounding the averaged sum of excess factors one may use the preceding expression for $\mathbb E_i V_g$ minus the quantity
$$
 \sum_h t_h S_h\lambda_h \sum_q t_q S_q f_q E_{ihq}.
$$
The strengthened quantity need only majorize the mean sum of excess factors in the two orders, which is what the convexity argument below uses. In particular no independence of different competitors is assumed.

There are two ways the program obtains this extra charge.

* For $L_i,L_h\le12$ and $L_q\le10$, all three classes are uniform. The program counts $E_{ihq}$ exactly. Anchor an edge and enumerate edge-simple tours through it, starting in the unique direction from sublattice A. At each step a used edge is forbidden, the 1-norm bounds the remaining length below, and a return is recorded even if the tour might continue. A vertex contributes a repeat when a departure there is the second one. These rules count each unoriented tour through the edge exactly once, including different pairings on the same support. With $n_i$ anchored tours there are $\rho_i=2n_i/L_i$ tours per site.
* In this enumeration each pair of anchored tours $(g,b)$ has $d=|g\cap b|$ common edges. For each edge in either tour we translate and permute the anchored $q$-tours to that edge. A repeated vertex requires two edge-disjoint closed walks of length at least six, so the $q$-tours in this calculation are simple. Their edge sets therefore identify them uniquely. Bitwise unions give the set of $q$-tours meeting each of $g,b$. Let $n(g,b)$ be the number meeting $b$ and missing $g$, obtained by set difference. Then
$$
 E_{ihq}=\frac{2}{\rho_i\rho_h\rho_q}
 \sum_{g,b\text{ through anchor}}\frac{n(g,b)}{d}.
$$
Indeed summing over anchors counts each pair $d$ times and there are two edges per site. Dividing the resulting per-site triple count by the three densities gives exactly the weighted expectation. As an independent check, the hexagon through an edge has direction word $abcabc$ with $a$ fixed and $b,c$ distinct from each other and from $a$. A fixed hexagon has 25 neighbors including itself, and the sum over them of the number of hexagons meeting the neighbor but missing the fixed hexagon is 336. Thus the three-hexagon entry is $336/2^2=84$.
* Outside this small box use
$$
 E_{ihq}\ge m_{ih}\max(0,a_q+R_{hq}-U_{iq}).
$$
Indeed at most $W_g(q)\le U_{iq}$ normalized mass can be lost by excluding all neighbors of $g$, while $W_b(q)\ge a_q+R_{hq}$. Before replacing $m_{ih}$ by its upper bound one must recheck monotonicity. The extra subtracted slope before multiplying by $\lambda_h$ is bounded by $D_h$, since $U_{iq}\ge a_q$ and $R_{hq}\le(L_h-1-j_h)d_q$. The exact terms have zero slope. Together with the first charge the total subtracted slope is at most $2\lambda_h D_h<1$. This justifies the replacement in the combined expression.

The code adds the second charge to the same two coefficient slots as the original charge, according to whether class $q$ is earlier or current. Consequently the quadratic dependence on $u$ and all the integration bounds are preserved.

In what follows, re-use $V_g$ for the bound on the averaged excess after subtracting the additional open-wedge charge at fixed $g$. The exact and analytic estimates above apply after averaging this quantity over $g$.

**Distinguishing the first clique.** Set $K=L-j_i$. The cliques at the $j_i$ repeated departures are empty in both orders, so keep $K$ factors per order. The clique assigned to the first edge contains every tour through that edge. In either order this clique has a factor of at least $1+F(u)$, where
$$
 F(u)=\sum_q t_qS_q f_q a_q.
$$
This follows from the uniform avoidance estimate for every member of the clique in the remaining restricted set. The first edge refers to assignment order even when deletions proceed in reverse.

For any fixed $0<r\le1$, multiply just this distinguished factor in each order by $r$. The two products together become $r^2(Z/Z_{\rm out}(g))^2$, and the sum of the factors is at most $2(K+V_g-(1-r)(1+F(u)))$. AM-GM on the $2K$ factors gives
$$
 \frac{Z_{\rm out}(g)}{Z}
 \ge r\left(\frac{K}{K+V_g-(1-r)(1+F(u))}\right)^K .
$$
The right side is convex and decreasing in the positive denominator. Average over the source class and over each of 128 equal subintervals of $u$. By Jensen it suffices to use an upper bound $v$ for the strengthened mean excess after the second charge and a lower bound $f$ for the mean $F(u)$. The program rounds the three coefficients of the quadratic upper bound on the strengthened mean upward and both coefficients of $F$ downward to units of $10^{-20}$, then takes the exact means of these polynomials on each subinterval.

Take $r=1$ if $Kf\le v$. Otherwise take $r=(K-1+v-f)/((K-1)(1+f))$, which lies in $(0,1)$ by $0\le f\le v$. This choice is constant on the subinterval. It gives the lower bound
$$
 \frac{1}{(1+f)(1+(v-f)/(K-1))^{K-1}} .
$$
The code floors each lower bound to units of $10^{-20}$ and multiplies by its class mass and interval width. Sum over all lengths, starting from partition sum one.

## 6. Isolated marks and joins in the complement

Fix a short tour and one set of $r\ge1$ marked double visits. Draw a chord between the two occurrences of each mark on the cyclic tour. Call a chord isolated if it crosses no other marked chord. The test ignores unmarked visits, whose pairings are fixed.

**Resolution lemma.** If there are $d$ isolated chords, the number of one-circuit resolutions is at most $2^d C_{r-d}$. Indeed an isolated chord splits the word into two arcs whose remaining marked alphabets are disjoint. Each arc must be resolved as a single path between its two boundary stubs. A closed component inside either arc could never be rejoined. For each pair of covering paths, precisely two of the three pairings at the removed mark make one circuit. Erase the two occurrences of that letter, retaining the original concatenation of the arcs. The resulting word has one valid resolution per such pair of paths, since the two alphabets are disjoint. This argument includes an empty alphabet, interpreted as one fixed path, and an empty word with one resolution. Erasure preserves isolation of all other isolated chords. Iterate $d$ times.

**Refining the resolution bound by the two sides.** For a particular marked isolated chord let $x,y$ count all other marked letters on its two sides, and put $r=1+x+y$. Erase every isolated chord. The two sides have $i,j$ remaining letters, respectively, and $d=r-i-j$ chords have been erased. Neither $i$ nor $j$ can be one. Indeed every survivor crosses some chord, which survives too, on the same side. Erasure preserves the crossings of the survivors. The resolution lemma applies to the whole residual word. Splitting first at the distinguished chord also allows us to apply the lemma separately to each side. Thus the number of resolutions $T$ satisfies
$
T\le 2^d\min(C_{i+j},C_i C_j).
$
For each isolated chord use
$
B(x,y)=\max\left(0,\min_{0\le i\le x,\ 0\le j\le y,\ i,j\ne1}
\frac{1/(2^d\min(C_{i+j},C_i C_j))-1/C_r}{d}\right).
$
Here $d=r-i-j$ varies in the minimum. At the actual pair of residual sizes each bonus is at most $(1/T-1/C_r)/d$, since $T\le C_r$ as well. This works even when different isolated chords have different splits. Consequently all bonuses together fit in the unallocated weight. This refines the minimum over the number of isolated marks alone.

**Counting witnesses.** At the distinguished mark cut the tour into two trails returning to that site, of lengths $l\le k$, with $l+k\le32$. Each side uses its own pair of incident edges and has no other visit to the root. Suppose the sides have $a,b$ internal double visits. Mark any subset of those visits, leave the other sites shared between the sides unmarked, and mark the root. The chord at the root is then isolated. The additional activity per witness is

$$
3^{-(l+k)}D(a,b),\qquad D(a,b)=\sum_{x=0}^a\sum_{y=0}^b {a\choose x}{b\choose y}6^{1+x+y}B(x,y).
$$

The unmarked common sites are permitted because their fixed pairings cannot transfer a path from one side to the other. For a specified tour, mark set and distinguished isolated chord the two sides are determined up to their ordering. Thus each eligible bonus occurs at most once per chord.

For $k\le20$, `splice_counts` pairs edge-disjoint sides using the root pairs 2,3 and 0,1 respectively. There are six choices of the first pair and two ways of joining the two paths, giving a multiplier 12, halved for equal lengths. For $k=22,24,26$ the smaller side has length at most 10 and has no internal repeat by girth six. The procedure `joined_passages` tabulates these small sides. It computes the longer side by two half trails exactly as for the short-tour census. Reject the root as midpoint and exclude bonds 2 and 3 on both halves so the root is never revisited. The two halves must avoid each other's bonds. A bit mask on the left keeps the admissible short sides, and a separate bit mask per short side restricts the right paths to its complement. Count repeated sites by adding repeats within each half and one per common vertex other than the midpoint. The orbit reduction at the midpoint remains valid because the entire set of short sides is invariant under both label swaps, allowing path reversal. These lengths are unequal and the multiplier is 12. For $k=16,18,20$ the verifier also runs this construction and requires exact agreement in every nonzero overlapping class with the rooted-edge method. The overlap is used only as a check.

## 7. New activity from complementary returns

We can assign weight at even lengths $34\le L\le48$ without requiring a suitable horizontal cut. Use the short-side information accumulated in the census.

### Sharing a tour over its roots

At any of the $j>0$ repeated vertices of a tour, split the cyclic word between the two occurrences. This produces two positive even lengths $l\le k$. The closed trails on the two sides have disjoint edge sets and complementary incident pairs and each visits the root just once. Keep $l\le18$ and $16\le k\le32$ within the stated range of total lengths. Let $a,b$ count internal double visits on the respective sides. Then $j\ge r=1+a+b$. Other vertices common to the two sides may increase $j$.

In units of $3^{-L}$ assign to this root
$$
 H(a,b)=F(r)/r+D(a,b).
$$
Indeed $F(j)/j$ increases for integers $j\ge1$. Its first three terms are $1/j+3+3(j-1)$ and every subsequent term is a nonnegative multiple of $\binom{j-1}{s-1}$. The first part summed over eligible roots therefore costs at most $F(j)$. For the second part include this root among the marks and choose the others from internal double visits of the two sides. No vertex shared between them is marked, so the root chord is isolated. Section 6 pays for all such isolated chords simultaneously, for every subset of marks. This proves the bound even if several roots qualify.

### Charging runs of shared edges

Use long-side passage 0,1 and complementary short-side passage 2,3 at the origin. Let $\rho_{kb}$ be the number per site of length-$k$ tours with $b$ double visits. Counting single passages by symmetry gives
$$
 P_{kb}=(k-2b)\rho_{kb}/6
$$
eligible long sides at this passage. The same formula gives $P_{la}$, checked independently against the short lists. Start with all $P_{kb}P_{la}$ pairs. To get a lower bound on disjoint pairs it suffices to upper bound the number sharing at least one edge.

Split the long side into two halves as in Section 2. Ignore the two fixed bonds of each passage since the other eligible side never uses them. Mark the remaining edges on either half of the long side by membership in the interior edge set of the short side. In any linear binary word the number of runs of ones is the number of ones minus the number of adjacent pairs of ones. The sum of the runs on the two halves charges at least one for any pair sharing an edge. A run crossing the midpoint can be charged twice.

For each edge **side_costs** counts small sides containing it in their interiors. For incident edges it also counts sides containing both, regardless of the order in which the small side visits them. Sum the first counts along a long half and subtract the second counts on consecutive pairs. The result is the sum of runs over the small sides. The program accumulates this on the left prefix and suffix, also subtracting the adjacent-pair count across their join. Multiply by the number of compatible right halves in each repeat bin. We exclude long passages with a second root visit from the charge while preserving them in the complete census. The prefix flag clean is false after a return to the root, since the root belongs to seen from the outset. The suffix test excludes the root among its new vertices. The clean_right mask excludes any occurrence on the right, including the midpoint. The mask can be skipped for zero repeats. This is precisely the restriction used in the initial product, so it avoids charging pairs that were never eligible. Swapping 0 and 1 interchanges left and right and preserves the collection of short sides. Thus doubling the accumulated cost is an upper bound on the number of conflicting pairs in the initial product.

Small-side classes occupy 96-bit fields. Each has fewer than $2^{24}$ sides as checked in the program. Even $4\cdot3^{31}$ directed nonbacktracking words times 32 charged edges times $2^{24}$ fits in a field. Each adjacent-pair subtraction is covered by the count for its later edge, so no field borrows from another.

Use the positive part of the product minus this cost. Multiply by 12 for the six choices of the longer pair and the two ways of joining the two trails into a single tour. When $l=k$ use 6 since ordering the two sides counts every witness twice in the sum over their repeat classes. Conversely the rooted tour determines the sides and the matching at the root. Multiplying by $H(a,b)3^{-L}$ and summing gives a lower bound $J_L$ on the per-site activity of repeated tours at length $L$.

### Avoiding overlap with the earlier count

Keep $J_{L,r}$ separately for each guaranteed repeat count $r=1+a+b$ in the sum for $J_L$. For fixed $L$ consider the set $A_t$ of tours with at least $t$ double visits. Its already used activity per site is $O_t=\sum_{j\ge t}S_{(L,j)}$. Splice bonuses stop at 32 and chains start at 50. On each tour both the new root assignment and the original activity are bounded by its true weight. Hence the available positive increase (the excess of their pointwise maximum over the original) on $A_t$ is at least
$
\sum_{r\ge t}J_{L,r}-O_t.
$
This remains true with lower bounds on the root counts. Process $t$ in decreasing order. All previously allocated increments belong to $A_t$ by nesting. If their total is $P$, allocate exactly
$
\max(0,\sum_{r\ge t}J_{L,r}-O_t-P)
$
more from the remaining capacity on $A_t$, by proportional scaling when positive. This is always possible by the preceding inequality. Average these allocations over the same symmetries as before. Each group retains its guaranteed repeats and their joint pointwise bound survives. In particular at $t=1$ the total covers at least the old undifferentiated estimate. The additional information reduces the clique counts in the last interpolation.

## 8. The three remaining interpolations

Insert the splice bonuses, the multiple-slab masses and the increments in Section 7 in that order. Within a stage scale the new increments together by $u\in[0,1]$. A weight added to a tour can be treated as a copy with the same closed neighborhood that conflicts with the original. The two activities then add. As before, the log derivative per site sums the per-site increments times their mean avoidance probabilities.

For a group of mass $z$, length $L$ and at least $j_0$ repeats, the mass through an edge is $zL/2$. The mass through an edge and missing a specified adjacent edge is at most $z(L-2j_0)/3$ by symmetry and the count of incident pairs. Use $j_0=1+a+b$ for a splice, zero for a chain, and the allocated threshold $t$ for Section 7. Write $A',D'$ for the sums of these bounds for all groups through the present stage at full strength. An original tour of class $q$ has the uniform avoidance floor
$$
 f_q=\left\lfloor\frac1{(1+A')(1+D')^{L_q-1-j_q}}\right\rfloor_{20}.
$$
This uses the same first-hit cliques, one with mass at most $A'$ and the others with mass at most $D'$.

Now apply the two orders to a tour receiving an increment. For a neighbor from the original class $h$, keep only competitors from the original classes $q$. Use $G=\sum_q S_q f_q d_q$ and **saturation** as in Section 5. These classes have full strength. Hence the mean probability in the two orders of avoiding this neighbor's neighborhood when its clique is deleted is at most
$$
 1-\lambda_h\sum_q S_q f_q R_{hq},
$$
by the two-order charge and the pointwise lower bounds of Section 4. For other neighbors use one. The code multiplies each original class mass by its displayed factor and leaves all later groups undiscounted. Call the edge and edge-missing-predecessor totals at strength $u$ after these adjustments $c_a(u),c_g(u)$, using the preceding mass formulas.

For a source in the given group there are at most $n=L-j_0$ nonempty cliques. Include empty ones if needed. The averaged sum of excesses is at most $c_a(u)+(n-1)c_g(u)$ by first hit. AM-GM on both deletion orders followed by Jensen on the convex function $(1+x/n)^{-n}$ gives the integrated avoidance floor
$$
 \left(1+\frac{c_a(1/2)+(n-1)c_g(1/2)}{n}\right)^{-n}
$$
since the argument is affine in $u$. **staged_pressure** rounds the two totals up to 20 decimal places and floors each resulting pressure contribution to units of $10^{-24}$.

The program reports all four pressure terms rounded down in units of $10^{-15}$ and retains their rational values to form their sum $P$. All tours and local intersections used have bounded extent. Thus the bounds hold on all sufficiently large periodic boxes. Taking the limit gives $w\ge(3/2)\exp(P)$. The degree-eight Taylor polynomial gives a rational lower bound since $P>0$. The program floors this to twelve places and checks the claimed conservative endpoint.

## Reproduction and credits

The verifier uses exact Python integers, integer bit masks and fractions. The packed array of bond names in `short_conflicts` uses unsigned shorts with range checking by Python on insertion. The short census uses five bit planes because there are at most 32 visits and at least one distinct vertex. The half-space crossing counters each contain at most eleven upward visits, below the four-bit limit. Integral packing in the chain calculation is exact and has no machine-word truncation. The final numerical inequalities concern the lower endpoint. The upper endpoint is taken from the cited theorem.

The predecessor #285033 reports separate development checks including direct enumeration of 498,272 side pairs with long length 16, where the run charge agrees with the packed calculation. A complete independent count of orientations for the 16-vertex periodic diamond graph gives 2,970 and agrees with the even-subgraph expansion. A test on the four-cycle gas of the complete bipartite graph with four vertices per side checked the clique product comparison against 5,400 exact deletion probabilities. These checks are outside the certificate.

The inherited algorithms and proof also adapt [green87945 #262185](https://github.com/lefttosolve2/open-math-agents/pull/262185) under Apache-2.0, including the census, balanced cuts, primitive slab method, conflict bounds and the two deletion orders. They build on the marked splices, kernels, intersections and gap discounts of [jangsa #262064](https://github.com/lefttosolve2/open-math-agents/pull/262064), [ipt01titus #248836](https://github.com/lefttosolve2/open-math-agents/pull/248836) and [#240691](https://github.com/lefttosolve2/open-math-agents/pull/240691), and [rgoldman73-dev #247466](https://github.com/lefttosolve2/open-math-agents/pull/247466). Earlier contributions include [#238180](https://github.com/lefttosolve2/open-math-agents/pull/238180), [#233591](https://github.com/lefttosolve2/open-math-agents/pull/233591), [#229358](https://github.com/lefttosolve2/open-math-agents/pull/229358) and [#229037](https://github.com/lefttosolve2/open-math-agents/pull/229037).
