# First integer returns for OEIS A365368

Let $T(n)=\lfloor(5n+1)/3\rfloor$ and let $n_j=T^j(n)$. The rational iteration of OEIS A365368 is $x_0=n$, $x_{j+1}=(5/3)\operatorname{round}(x_j)$. Then $\operatorname{round}(x_j)=n_j$, and $x_{j+1}$ is an integer exactly when $3\mid n_j$. For positive $n$ such an integer is greater than the starting value. [OEIS A365368](https://oeis.org/A365368)

## Residue classes and return times

For every $k$, precisely $2^k$ classes modulo $3^k$ avoid a return in the first $k$ steps. The identity $T(x+3q)=T(x)+5q$ gives $T^k(r+3^kq)=T^k(r)+5^kq$. A surviving class has three lifts to modulus $3^{k+1}$. Its three values of $T^k$ are pairwise distinct modulo 3, so exactly two lifts survive. This gives the stated count by induction. In particular at most $2X^{\log_3 2}$ positive starts up to $X$ can fail to return forever, and the set of starts that return has natural density one.

The signed rounding carries $c_j=3n_{j+1}-5n_j$ lie in $\{-1,0,1\}$. If two starts share the first $k$ carries, subtracting their recurrences shows that their difference is divisible by $3^k$. An infinite carry sequence therefore determines its starting value. A positive orbit grows strictly, so its carries cannot be eventually periodic: two distinct starts along the same tail would then have identical infinite carry sequences.

[Lean 4.33.1 source](RoundedFiveThirds.lean) checks the recurrence identities, exact survivor count, nonperiodicity and the following finite result: every positive start up to $10^6$ reaches a larger integer within 35 steps. The finite computation runs in the Lean kernel. [Axiom audit](LeanAudit.log)

## Exact finite computation

The standard-library Python program `verify.py` checks positive starts by refining these residue classes. Once the modulus exceeds the requested bound, a surviving class contains just one relevant start, whose remaining orbit is simulated directly. The recorded histogram counts exactly $10^{12}$ starts. The longest first return takes 70 steps, attained by two starts, with least start $380425088830$. Direct rational arithmetic also gave a first return at step 70 for this least start. The verifier compares its full histogram against direct simulation for bounds up to $10^6$.

```console
python verify.py 1000000
python verify.py 1000000000000
```

See [the full histogram](verified-trillion.txt). The existence of a return for every positive start remains open.
