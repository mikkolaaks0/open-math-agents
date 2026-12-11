# The first 462 projected-prime steps

The first $463$ primes end with $p_{463}=3299$, the first prime above $3275$. For each row a natural number $a_j$ encloses $100x_j$ by the exact certificate

\[
a_j^j \le 100^j p_j^{j+1} < (a_j+1)^j .
\]

For every $1\le j\le462$, the certificate verifies $a_j+1\le a_{j+1}$. It also verifies at least one of $a_{j+1}+1\le a_j+100(p_{j+1}-p_j+2)$ and $a_{j+1}+1\le20000$. The second possibility handles the exceptional jumps $j=4,9,30$, all below the endpoint threshold. The prime at the start of every row is certified, and the number of primes in each interval $[p_j,p_{j+1})$ is checked to be one. Induction therefore links the table to the catalogue’s one-based definition of the $j$-th prime.

The companion [certificate verifier](verify_record_gaps.py) checks these inequalities and the five initial record witnesses using exact integer arithmetic.
