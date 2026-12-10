# Consecutive comparisons from 75 to 99 vectors

The [integer checker](variance-comparisons-check.py) and [thirteen rows of exact parameters](variance-parameters.tsv) extend the preceding [weighted certificates](weighted-comparisons.md) to all odd sizes from 75 through 99 inclusive. For each row they prove $p(n-2)<2q\le p(n)$. The only additional geometric inequality is given here.

Use the principal sign groups of the $M=n-1$ nonexceptional vectors whenever the alternative estimate is active. Each group has $k=M/2$ elements. Write $P,Q$ for the corresponding vector sums, $V=\sum_{\rm rest}(y_i-m)^2$ for the centered perpendicular variance and $\sigma_i=\pm1$ for the principal sign. The cross mass satisfies the exact identity
$$
 2T=|S-e|^2+(k^2-|P|^2)+(k^2-|Q|^2).
$$
The last two terms are $k$ times the total within-group spatial variance, since all the vectors are unit. They are at least $k$ times the within-group variance of their perpendicular coordinates. Their sum is therefore at least
$$
 kV-\tfrac12\left(\sum_{\rm rest}\sigma_i y_i\right)^2.
$$
Indeed equal group sizes give group means $m\pm(\sum\sigma_i y_i)/M$. By the principal-axis identity and the sign-rounding error,
$$
 |\sum_{\rm rest}\sigma_i y_i|
 \le |\sum_{\rm rest}x_i y_i|+Y_{\max}\sum_{\rm rest}(1-|x_i|)
 \le(1-r)v+Y_{\max}u .
$$
We may thus add $\max(0,[MV-((1-r)v+Y_{\max}u)^2]/2)$ to the earlier lower bound $R_0$ for $2T$. The interval implementation rounds $V$ down and the absolute sign sum up. It uses the improved bound in the denominator of the weighted Jensen estimate. The final tangent correction still uses the earlier lower bound $R_0$. All other inequalities and rounding rules are those of the preceding note.
