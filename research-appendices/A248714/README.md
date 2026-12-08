# The first 50 values of OEIS A248714

For each index from 1 through 50, the distance from the square of the primorial to the first prime strictly greater than that square plus one is prime. The accompanying certificates also establish the exact distances. The largest distance in this interval is 739 at index 35. The assertion for every positive index remains open. [OEIS A248714](https://oeis.org/A248714)

Run the following command in this directory with Python 3.9 or later. Verification uses only the standard library.

```console
python verify.py
```

`certificates.json` contains the 50 offsets in index order, elliptic curve steps for the prime candidates, and Lucas certificates for the ends of the elliptic chains. `verification.txt` records the successful run. `manifest.json` gives the file sizes and SHA-256 digests.

The verifier constructs each primorial by trial division. For every integer strictly between its square plus one and the claimed prime, it verifies a compositeness witness. It checks primality of each small offset directly.

For a large prime candidate `N`, an elliptic certificate supplies a finite point and a prime child `q`. Every division in the scalar multiplication uses an inverse modulo `N`. The nonsingular curve and all successful operations therefore reduce modulo every prime divisor `r` of `N`. The point has order `q` over that field. Since the curve has at most `2r+1` points, `q > 2 floor(sqrt(N)) + 1` excludes every prime divisor at most the square root of `N`. The verifier checks the children recursively. At the ends of the chains it verifies Lucas certificates using complete factorizations of `p−1` and witnesses of order `p−1`. PARI/GP generated the original elliptic certificates. [PARI/GP `primecert`](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Arithmetic_functions.html#primecert)

This appendix records independent integer-arithmetic verification. The formal project tracks the finite Lean step separately. [Left to Solve reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a248714.R1.lean)
