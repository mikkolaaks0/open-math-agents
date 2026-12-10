# The weighted Descartes identity for singular configurations

Take $n+2$ spheres in $\mathbb R^n$ with centers $x_i$ and nonzero signed radii $r_i$. Set $k_i=1/r_i$ and
$$
W_{ij}=\frac{r_i^2+r_j^2-\|x_i-x_j\|^2}{2r_i r_j}.
$$
The [Lean theorem](WeightedDescartes.lean) proves $k^{\mathsf T}\operatorname{adj}(W)k=0$ for every such configuration, including singular matrices $W$. For invertible $W$ the adjugate formula yields the inverse identity.

Use the augmented coordinates from [Lagarias, Mallows and Wilks](https://arxiv.org/abs/math/0101066). A sphere gives the row $(1/r_i,(r_i^2-\|x_i\|^2)/(2r_i),x_i/r_i)$ of a matrix $B$. The polar matrix $J$ interchanges the first two coordinate vectors and fixes the others. Then $W=BJB^{\mathsf T}$. Over any commutative ring the adjugate product identities give
$$
B^{\mathsf T}\operatorname{adj}(BJB^{\mathsf T})B
=\det(B)^2\operatorname{adj}(J).
$$
The curvature vector is the first column of $B$, and the first diagonal entry of $\operatorname{adj}(J)$ is zero. This uses the same weighted matrix as in [MathOverflow 514052](https://mathoverflow.net/questions/514052/a-laplacian-interpretation-of-the-descartes-quadratic-form) and extends the [project's invertible four-circle case](https://github.com/lefttosolve2/open-math-agents/blob/3849366417bc504f1a5583ec3cbb36b30e8fc5bb/proofs/mo-514052.lean).

Both the ring identity and the geometric specialization passed the [Lean 4.33.1 axiom audit](LeanAudit.log). The source SHA-256 is 5a42edaf030b3c369f84481344577fe46a549faab6c9a6d4faa9f3cb6b563f11.
