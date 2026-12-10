# Weighted cross-pair certificates for larger consecutive thresholds

The [integer checker](weighted-comparisons-check.py) uses the geometry and positive moment inequalities in [the preceding certificates](comparisons-to-31.md). This note explains the additional estimates used for larger sizes. For each completed row in the [parameter table](weighted-parameters.tsv) it proves $p(n-2)<2q\le p(n)$. The positive integers counted in the table are proof-tree diagnostics, not assumptions. The cutoff and competitor parameters are exact fractions. The checker verifies the competitor with rational outward bounds of denominator $10^{14}$.

**Signs.** All absolute values $z,w,v$ in the earlier notes remain positive-coordinate magnitudes. Split the verification according to whether the exceptional perpendicular coordinate has the same or the opposite sign as the total perpendicular component of $S$. In the first branch $|Y|=|v-w|$; in the second $|Y|=v+w$. Thus the interval arithmetic gives a lower bound $Y_l$ and an upper bound $Y_h$ separately in each branch. The respective upper bounds on $e\cdot S$ use $(1-r)z+vw$ and $(1-r)z-vw$, both also truncated above by $s$. A zero coordinate belongs to either branch. In the previous variance and coordinate estimates we may now replace the bounds $ (v-w)_+\le |Y|\le v+w$ by these tighter ones.

**Weighted cross-pair estimate.** As before, the $M=n-1$ nonexceptional vectors are split equally by principal-coordinate signs whenever the alternative estimate is used. Write $T=\sum_{\rm cross}t_{ij}$, including both orders, and $R_0=\max(0,1+s^2-2\rho)\le2T$. If $R_0>0$, use the weights $t_{ij}/T$ on the positive cross terms. Jensen's inequality for the convex function $t^{q-1}$ gives
$$
 \sum_{\rm cross}2(t_{ij}^q-t_{ij})
 \ge 2T\left[\left(\frac{\sum_{\rm cross}t_{ij}^2}{T}\right)^{q-1}-1\right].
$$
Consequently one may take $U$ in the cross-pair **aggregate** bound (10) as small as $4\sum_{\rm cross}t_{ij}^2/R_0$, retaining the older pointwise choices whenever better. The baseline tangent correction from the preceding note requires only an aggregate cross-pair inequality, so it remains valid.

For an opposite-sign pair one has the exact identity
$$
 4t_{ij}
 =(|x_i|-|x_j|)^2+(y_i+y_j)^2
 =(y_i+y_j)^2\{1+(y_i-y_j)^2/(|x_i|+|x_j|)^2\}.
$$
If $Y_{\max}<1$ bounds all remaining $|y_j|$, the expression in braces is at most $1/(1-Y_{\max}^2)$. Hence
$$
 16(1-Y_{\max}^2)^2\sum_{\rm cross}t_{ij}^2
 \le\sum_{\rm cross}(y_i+y_j)^4.
$$
To bound the right side write $m=Y/M$, $a_i=y_i-m$, $V=\sum a_i^2$. There are $M^2/2$ ordered cross pairs. For $h_{ij}=a_i+a_j$ on these pairs,
$$
 \sum h_{ij}=0,\qquad
 \sum h_{ij}^2\le MV,\qquad |h_{ij}|\le\sqrt{2V}.
$$
Indeed the two group sums of the deviations are opposites, so the cross-product correction to $MV$ is nonpositive. Expand $(2m+h_{ij})^4$, take absolute values for the cubic term, and put $b=2|m|$. This yields
$$
 \sum_{\rm cross}(y_i+y_j)^4
 \le \frac{M^2}{2}b^4+6 b^2 M V+4b\sqrt{2V}MV+2MV^2.
$$
All operations on the right involve nonnegative quantities and round upward in the checker. The integer expression named $\mathtt{num}$, divided by $2D^4$, is its upper bound. The checker then rounds $4\sum t_{ij}^2/R_0$ upward to a multiple of $1/D$.

**Accurate logarithm.** For a positive upper bound $U$ on either twice the maximal cross term or twice its $t$-weighted average, the logarithm entering the coefficient is $\log(2/U)$. If needed, enlarge $U$ to $1/D$. Choose $k$ so $1\le 2^k U\le2$ and compute a lower bound from
$$
 \log(2/U)=k\log 2 + 2\sum_{j\ge0}
 \frac{1}{2j+1}\left(\frac{2-2^k U}{2+2^k U}\right)^{2j+1}.
$$
Every term is nonnegative, and the argument of the series is at most $1/3$. For $\log 2$, use the same series with argument $1/3$. Positive partial sums rounded downward give a rigorous lower bound. The previous exponential estimate $e^\ell-1\ge\ell+\ell^2/2$ now retains useful precision even for very small cross terms. For all remaining operations and finite-cover checks, see the [four-variable checker description](further-comparisons.md).
