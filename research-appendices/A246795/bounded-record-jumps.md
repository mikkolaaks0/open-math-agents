# Bounded jumps among the record values of A246776

For $j\ge2$ write $g_j=p_{j+1}-p_j$, $w_j=p_j^{1+1/j}-p_j$ and $c_j=\lfloor w_j\rfloor-g_j$. The raw sequence here is A246776. The formalized convention for A246779 starts taking its strict record values at $j=2$, so the record list begins $0,1,4,6,\ldots$. Denote the successive record values by $v_1<v_2<\cdots$. Firoozbakht conjectured $v_i=i+17$ for $i>22$. [OEIS A246779](https://oeis.org/A246779) · [Project statement and prior reduction by @NOELOO6](https://lefttosolve.com/p/oeis-a246779)

**Theorem.** There is an absolute integer $D\ge2$ such that

1. $\max_{2\le i<j}c_i=(\log p_j)^2-\log p_j+O(1)$ as $j\to\infty$.
2. Every sufficiently late strict record $c_j$ has $g_j\le D$.
3. Every sufficiently late record increment satisfies $1\le v_{i+1}-v_i\le D-1$.

In particular there are infinitely many strict record values, the record sequence grows linearly up to constant factors, and all its late records use outgoing prime gaps in a fixed finite set. The OEIS formula would give jumps of exactly one after its specified initial index.

**Proof.** Set $F(L)=L^2-L-1$. The unconditional prime-counting expansion gives $w_i=F(\log p_i)+o(1)$ as $i\to\infty$, as in width-plateaus.md. Alweiss and Luo prove that for each fixed $\delta\in[0.525,1]$ there are integers $k,D>0$ such that $[x-h,x]$ contains $\gg_k h/(\log x)^k$ pairs of consecutive primes differing by at most $D$, for $x$ sufficiently large and $x^\delta\le h\le x$. Apply this with $\delta=3/5$, $x=p_j-1$ and $h=x^\delta$. The lower bound tends to infinity, so choose one pair $r=p_i$, $p_{i+1}$ in that interval. Both primes precede $p_j$ strictly and $g_i\le D$. [Alweiss and Luo, *Bounded gaps between primes in short intervals*, Corollary 1.2](https://arxiv.org/pdf/1707.05437#page=4)

Writing $L=\log p_j$, one has $\log r=L+O(p_j^{-2/5})$. As $F'(t)=2t-1$, it follows that $w_i=F(L)+o(1)$. The previous prefix maximum $H_j=\max_{2\le i<j}c_i$ therefore satisfies

$$H_j\ge F(L)-1-D-o(1).$$

For the upper bound, $g_i\ge2$ for all $i\ge2$, and the errors $w_i-F(\log p_i)$ tend to zero. Given $\epsilon>0$, all sufficiently large $i<j$ satisfy $c_i\le F(\log p_i)-2+\epsilon\le F(L)-2+\epsilon$ by eventual monotonicity of $F$. The finitely many earlier values obey the same bound once $j$ is large. Thus $H_j\le F(L)-2+o(1)$. This proves the first assertion and implies infinitely many records.

If $c_j$ is a strict record, then $c_j\ge H_j+1$ by integrality. Combining the lower bound with $c_j\le F(L)-g_j+o(1)$ gives $g_j\le D+o(1)$. Thus $g_j\le D$ for all sufficiently late records. Moreover,

$$c_j-H_j\le D+1-g_j+o(1)\le D-1+o(1).$$

The difference on the left is a positive integer and $D-1$ is fixed, giving the asserted upper bound. Summing the upper and lower bounds on the successive record increments yields $v_i\asymp i$.

With the same notation the proof actually yields $g_j+(c_j-H_j)\le D+1$ eventually at every new record. The jump and the outgoing gap therefore have a shared integer upper bound.
