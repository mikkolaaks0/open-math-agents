# Record multiplicities for Heron areas

For an integer-sided triangle with sides in nondecreasing order, let A be sixteen times the squared area. Let f(A) count distinct triples of sides. At a record, f(A) is strictly greater than f(B) at every smaller B. The OEIS entry lists 19 records and gives three further records as conjectures. [OEIS A331012](https://oeis.org/A331012)

The next records are (226195200, 42), (230630400, 52) and (372556800, 55), where each pair gives A and f(A). The two independent programs here give the same list of 39 records through 10¹². Both count 461,234,523 triangles with 347,034,897 distinct positive A. The last record in this range is (481343385600, 183).

For the first computation, write x≤y≤z for the three positive numbers b+c−a, a+c−b and a+b−c in increasing order. They have equal parity, and every such triple determines exactly one ordered triangle. Its Heron product is xy·z·(x+y+z). With x,y fixed, an inclusive upper bound B determines the largest z by solving a quadratic. The code derives it from the integer square root, whose rounding is corrected by exact integer comparisons. The computation treats disjoint area intervals, sorts the generated values in each, then counts equal entries.

For the second computation, write the sorted sides as (a,b,b+d) with b≥a and 0≤d<a. Then A=(a²−d²)((2b+d)²−a²). For each pair a,d, this is a strictly increasing quadratic progression in b. Its first term is at least (2a−1)·3a², so only finitely many pairs need examining. Merging these progressions with a minimum heap produces all values in sorted order.

Reproduce both results in PowerShell 7 with the files in this directory.

```powershell
Add-Type -Path ./HeronGaps.cs -CompilerOptions '/optimize'
[HeronGaps]::Records(1000000000000,1000000000,'gaps.csv')
Add-Type -Path ./HeronStream.cs -CompilerOptions '/optimize'
[HeronStream]::Records(1000000000000,'sides.csv')
```

The Lean sources formalize the catalogue's triangle count, its bijection with bounded parameters, the multiplicities at the first 22 proposed record positions, and their ranking conditional on the intervening upper bounds. The CSV files provide independent exhaustive checks of those intervening bounds and of seventeen subsequent records. Formalization of the global upper bound is in progress.
