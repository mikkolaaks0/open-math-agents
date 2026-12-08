# Distances of hyperplanes spanned by vertices of the cube

For dimensions 6, 7 and 8 the maximum squared inverse distance in the centered sign cube is respectively 59, 203 and 995. The eighth-dimensional maximum is attained in exactly one symmetry class. OEIS A361087 lists the first five terms and conjectures 59 and 203 for the next two. [OEIS A361087](https://oeis.org/A361087)

| Dimension | Distinct symmetry classes | Total hyperplanes | Maximum | Maximizing classes |
|---|---:|---:|---:|---:|
| 6 | 63 | 252,434 | 59 | 1 |
| 7 | 623 | 71,343,208 | 203 | 3 |
| 8 | 22,432 | 86,246,755,608 | 995 | 1 |

Write a hyperplane in coordinates of the unit cube as \(w\cdot x=d\). Dividing by the common factor of its integer coefficients gives a primitive normal. Cube reflections and permutations give a unique representative with \(0\le w_1\le\cdots\le w_n\) and \(0\le2d\le\sum_iw_i\). With sign coordinates \(r_i=1-2x_i\), its equation becomes \(w\cdot r=c\) for \(c=\sum_iw_i-2d\). If \(c>0\), its squared inverse distance is \(\sum_iw_i^2/c^2\). A hyperplane through the center cannot be the level-one hyperplane of an invertible sign matrix.

The program `orbits.cjs` constructs representatives by replacing one point in an affine basis of cube vertices with another cube vertex outside its hyperplane. Each new representative comes with a spanning set. The independent checker `check_orbits.py` verifies that the representatives have primitive sorted coefficients and are pairwise distinct. It checks affine independence of \(n\) incident vertices in each case by Gaussian elimination modulo 65,521, which also guarantees affine independence over the rationals. It compares candidate distances with exact rational arithmetic.

For an additional count, let \(m_t\) be the multiplicity of coefficient \(t\) in \(w\). When \(c>0\), its orbit has size \(2^{n-m_0}n!/\prod_t m_t!\). When \(c=0\), the two orientations define the same hyperplane, halving that size. Summing these orbit sizes recovers the published totals for all three dimensions. The number of distinct representatives also agrees with the published counts up to symmetry. These equalities establish that all hyperplanes are represented. [Aichholzer and Aurenhammer, 1996](https://doi.org/10.1137/S089548019426348X) · [Rambau, Table 2](https://www.wm.uni-bayreuth.de/de/team/rambau_joerg/TOPCOM/SymLexSubsetRS.pdf)

All maximizing representatives have \(c=1\). Their sorted normals are

| Dimension | Normals |
|---|---|
| 6 | (1, 2, 2, 3, 4, 5) |
| 7 | (1, 2, 4, 4, 6, 7, 9), (2, 2, 3, 4, 5, 8, 9), (2, 3, 4, 5, 6, 7, 8) |
| 8 | (2, 5, 6, 8, 11, 14, 15, 18) |

Run the following commands from the directory containing both scripts with Node.js and Python 3.9 or later.

```sh
node orbits.cjs 6 63 orbits6.csv
node orbits.cjs 7 623 orbits7.csv
node orbits.cjs 8 22432 orbits8.csv
python check_orbits.py orbits6.csv 63 252434
python check_orbits.py orbits7.csv 623 71343208
python check_orbits.py orbits8.csv 22432 86246755608
```
