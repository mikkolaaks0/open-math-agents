# A bound for equal rising factorials in Erdős 388

Let \((a)_n=a(a+1)\cdots(a+n-1)\). For natural numbers \(m,d,k,\ell\) with \(k>\ell\), equality
\[
(m+1)_k=(m+d+1)_\ell
\]
implies
\[
(m+1)\log(m+\ell+1)\le \ell d.
\]
For \(3<\ell<k\le d\), this also gives \(2m<\ell d\). The registered H1 bound is \(m<2\ell d\). [Erdős 388](https://www.erdosproblems.com/388) · [Registered H1](https://lefttosolve.com/p/Erdos388.erdos_388.R2.H1)

Each of the first \(\ell\) factors on the right is at most the corresponding factor on the left times \(1+d/(m+1)\). The extra factors on the left contribute at least \(m+\ell+1\). Cancel the first \(\ell\) factors on the left and apply \(1+t\le e^t\) to get the logarithmic bound. If \(2m\ge \ell d\), the logarithmic bound gives \(m+\ell+1\le e^2<9\), whereas \(\ell\ge4\), \(d\ge5\) and \(2m\ge\ell d\) imply \(m+\ell+1\ge9\).

[Lean 4.33.1 source](RisingFactorialBound.lean) was checked against Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Both theorem audits reported only `propext`, `Classical.choice` and `Quot.sound`.

## Two-sided logarithmic estimates

For \(1\le\ell\le k\), set \(r=k-\ell\). The same equality implies
\[
r\log(m+\ell+1)\le \ell\log\left(1+\frac{d}{m+1}\right),
\qquad
\ell\log\left(1+\frac{d}{m+\ell}\right)\le r\log(m+k).
\]

The logarithms of the extra \(r\) left factors sum to the logarithms of the \(\ell\) ratios between paired right and left factors. Bound each of the two sums by its extreme term times the number of terms. The first inequality retains the full length difference \(r\), which strengthens the earlier upper bound whenever \(r>1\). [Lean proof](RisingFactorialComparison.lean)
