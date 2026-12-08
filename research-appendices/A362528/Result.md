# Three representations by a Lucas number and a square

Let L(0)=2, L(1)=1, and L(n+2)=L(n+1)+L(n). There are arbitrarily large natural numbers T with at least three distinct representations T=L(i)+y². Thus a uniform upper bound of three in OEIS A362528, if true, is sharp on an unbounded set.

Take m=6(s+1), k=m+3 and y=L(k)/2. The number T=1+y² has the representations

| Lucas index | Square root |
|---:|---:|
| 1 | y |
| m+3 | y−1 |
| 2m+3 | L(m)/2 |

Both halves are integers since L(3h) is even. The last identity follows from L(2m+3)=L(m+1)L(m+2)+1, the recurrence and the difference of two squares. The indices are strictly increasing and T grows without bound. At m=6 this gives 1445 = 1+38² = 76+37² = 1364+9². The Lean 4.33.1 proof uses the catalogue's exact Lucas definition. The kernel audit for `LucasTriples.arbitrarily_large` reports propext, Classical.choice and Quot.sound.

An independent finite check establishes the upper bound of three for every T below L(176) = 6050965600552329018623146299409643807. Among four possible indices there are two of the same parity. For indices i>j of the same parity, factor L(i)−L(j)=(u−v)(u+v). Each factor pair determines both square roots. The search tests the remaining indices by exact integer square roots after modular sieving. It also checks its Lucas difference factorizations and primality certificates. It examined 23,154,957 factor-pair candidates and found no example with four solutions. Reproduce this computation with Node.js:

```
node lucas-parity.cjs 175 2
```

The conjectured upper bound for all T remains open. [OEIS A362528](https://oeis.org/A362528)
