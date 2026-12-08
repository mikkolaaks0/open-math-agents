# Cube hyperplanes in dimensions six through nine

For an invertible n by n sign matrix M, let x solve Mx = 1, where the right-hand side is the vector of ones. The maximum of the squared Euclidean norm of x is 59 for n = 6, 203 for n = 7, 995 for n = 8, and 5819 for n = 9. Taking the numerator as in OEIS A361087 preserves these integer values.

## Finite reduction

1. Let S = 2^(n−1). Subtract the first row from each remaining row of a sign matrix. All entries of those n−1 rows become even. Factoring out their twos shows that S divides the determinant. The same applies after any column is replaced by ones.
2. Each row of a sign matrix has Euclidean norm √n. Hadamard's determinant inequality gives det(M)² ≤ n^n. By Cramer's rule write x_j = u_j/d, where d = det(M)/S and u_j is the corresponding column-replacement determinant divided by S. These quantities are integers. In the three dimensions the resulting bounds on |u_j| are 6, 14, and 32.
3. Multiply both numerator and denominator by the sign of d. Reflect coordinates and permute them to put the numerators in increasing order of absolute value. This sends the rows of M to n linearly independent cube vertices r satisfying r·w = c, where w is a weakly increasing vector of nonnegative integers, c = |d| > 0, and the value is ∑w_j²/c². Conversely any such level with n independent vertices supplies an invertible sign matrix and attains this value.
4. List every weakly increasing weight vector up to the coordinate bound, including zero and repeated coordinates. For each vector, every possible level c has the same parity as ∑w_j. For a proposed upper bound K, a counterexample would therefore appear at some positive level of that parity satisfying Kc² < ∑w_j².

## Certificates for the two conjectured terms

| n | Coordinate bound | Weight vectors | Strict levels of the correct parity | Nonzero obstruction vectors in the certificate |
|---|---:|---:|---:|---:|
| 6 | 6 | 924 | 292 | 7 |
| 7 | 14 | 116280 | 56826 | 21 |

For each strict candidate, the checker finds one nonzero integer vector orthogonal to every vertex on the level. Such vertices cannot span the space. The vectors are supplied in the two witness JSON files. The checker recomputes all dot products and also tests explicit equality cases. From the extracted directory run:

```
node verify-cover.cjs
```

For an independent reconstruction, `a361087_exact.py` uses integer row elimination and rational back substitution, and `a361087.cjs` computes ranks modulo 1009. In dimensions 6 and 7, Hadamard bounds every full-sized sign determinant in absolute value by less than 1009. Full rank over the rationals is therefore equivalent to full rank modulo this prime.

The registry submission is `proofs/oeis-a361087.lean`. It formalizes the determinant estimates, the reduction to sorted weights, the finite obstruction certificates, and the attaining matrices. Its entry point is `OMA.solution` and its type is the exact statement from the registry. The imported statement module provides definitions and the conjecture's type. The local axiom check inspects the resulting proof term to rule out dependence on the statement's placeholder proof. To reproduce within a Left to Solve checkout, put the proof in its `proofs` directory and run `tools/oma.sh check oeis-a361087` using the catalogue's pinned Lean and Mathlib.

## The eighth term

`CubeEight.cs` enumerates all 76,904,685 sorted weight vectors in dimension eight. It groups the first six signs by their dot product and appends each of the four possible last-two signs. It tests eligible levels for full rank modulo 8191. This is exact, since every 8-dimensional sign determinant has absolute value at most 4096. The program starts with a trial floor of 600, records a witness above that floor, and skips only levels that cannot equal or exceed its running bound. It checks that the enumeration reached all weight vectors. From PowerShell 7 run:

```powershell
Add-Type -Path ./CubeEight.cs -CompilerOptions '/optimize'
[CubeEight]::Run()
```

An extremizing example in dimension eight has w = (2, 5, 6, 8, 11, 14, 15, 18), c = 1, and row masks 59, 92, 102, 112, 150, 165, 168, 195. Bit j gives the sign of coordinate j, with bit zero as the least significant bit and a set bit denoting +1. Each representative row has dot product one with w. Its squared norm is 995 and the determinant is 128.

## Independent enumeration of symmetry classes

A separate search in `orbits/orbits.cjs` pivots among hyperplanes spanned by cube vertices. The resulting CSV files list normalized orbit representatives. The Python verifier checks affine rank, uniqueness, orbit size, and the objective value for each representative. The orbit counts and the total hyperplane counts agree with Table 2 of Rambau's paper. In dimensions six, seven and eight it obtains 63, 623 and 22,432 classes and maxima 59, 203 and 995. In dimension eight exactly one symmetry class attains 995. Its 22,432 classes account for 86,246,755,608 distinct hyperplanes. Recheck the supplied lists with Python 3:

```
python orbits/check_orbits.py orbits/orbits6.csv 63 252434
python orbits/check_orbits.py orbits/orbits7.csv 623 71343208
python orbits/check_orbits.py orbits/orbits8.csv 22432 86246755608
```

The main Lean theorem covers dimensions six and seven. A separate Lean file, `Attained8.lean`, verifies the attaining matrix for eight dimensions. Its upper bound is certified by the two separate exhaustive computations.

## Dimension nine

The row masks 121, 158, 173, 226, 299, 308, 327, 332, 401 give a sign matrix of determinant 256. Its product with the column (7,12,16,19,22,27,30,36,40) is the vector of ones. The squared norm is 5819. The file `ninth/Attained9.lean` proves attainment for the catalogue's exact definition. The upper bound below has two reproducible exhaustive checks.

If any coordinate of the solution is zero, deleting that column leaves a matrix of rank eight, since its eight columns form a subset of the independent columns of M. Choose eight independent rows of the resulting matrix. Their eight-dimensional solution has the same squared norm and hence contributes at most 995. It remains to check nine positive weights, after column reflections.

Table 1 of Brent and Osborn gives the possible absolute determinants of order-nine sign matrices divided by 256 as 0 through 40, together with 42, 44, 45, 48 and 56. This applies to the Cramer numerators and denominator. The first check considers all 4,431,613,550 sorted positive nine-tuples from this spectrum. It groups cube vertices by the first six signs and the remaining three. A level containing nine independent rows spans its eight-dimensional affine hyperplane. Because a weight among the first six is nonzero, projection of that hyperplane onto the final three coordinates is surjective. Such a level must contain at least four distinct final sign triples. Gaussian elimination modulo 32749 detects rank exactly, since the absolute value of every nine-row determinant is at most 9^(9/2) = 19683. The program checked 1,720,565,352 candidate levels and performed 94,800,519 rank tests.

The second check includes every integer weight from 1 to 56. For a value at least 5819, the positive denominator can only be 1 or 2 since 9·56² < 9·5819. The program searches descending tuples and uses the parity of each level. It drops the largest coordinate, which the level equation uniquely determines, then tests affine rank on the other eight coordinates. Differences from an origin vertex, after changing signs of columns and dividing by two, form a binary matrix. Bordering an eight-by-eight binary matrix by a row and column of ones in its sign-matrix conversion shows that its absolute determinant is at most 56. Thus rank modulo 61 is exact. The search considered 12,389,759,627 candidate levels and performed 403,025,203 affine-rank tests. Both computations recovered precisely the displayed normalized weights at level one.

Run either calculation in PowerShell 7 from the extracted archive directory. The output files record the counts and checks.

```powershell
Add-Type -Path ./ninth/CubeNine.cs -CompilerOptions '/optimize'
[CubeNine]::Run('repeated-nine.log',1,46,995)
Add-Type -Path ./ninth/Independent.cs -CompilerOptions '/optimize'
[IndependentCubeNine]::Verify('independent-nine.log',1,56)
```

## Prior work

The OEIS entry by Veit Elser lists the first five terms and gives six and seven as conjectural. Earlier authors enumerated the underlying hyperplanes up to symmetry. The 1996 paper by Aichholzer and Aurenhammer reports an enumeration through dimension eight. Jörg Rambau later extended the enumeration to dimension nine. The computation above evaluates the distance maximum directly. These sources do not establish a claim of priority for the numerical values.

- [OEIS A361087](https://oeis.org/A361087)
- [R. P. Brent and J. H. Osborn, On Minors of Maximal Determinant Matrices, Table 1](https://cs.uwaterloo.ca/journals/JIS/VOL16/Brent/brent2.pdf)
- [O. Aichholzer and F. Aurenhammer, Classifying Hyperplanes in Hypercubes](https://doi.org/10.1137/S089548019426348X)
- [J. Rambau, Symmetric lexicographic subset reverse search for the enumeration of circuits, cocircuits, and triangulations up to symmetry](https://www.wm.uni-bayreuth.de/de/team/rambau_joerg/TOPCOM/SymLexSubsetRS.pdf)
