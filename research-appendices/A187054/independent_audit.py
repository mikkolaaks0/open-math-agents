from collections import Counter
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "powerful"))
from neighbors import similarity_planes

D = (1, 1, 5)
residues = list(product(range(5), repeat=2))
normals = residues[1:]
orbits = {}
for a, b in residues:
    key = tuple(sorted(min(c, 5-c) for c in (a,b)))
    orbits.setdefault(key, []).append((a,b))
sizes = []
for u, v in normals:
    sizes.append(sum(len(orb) for orb in orbits.values()
                     if any((a*u+b*v-1)%5 == 0 for a,b in orb)))
print("orbit sizes", {k: len(s) for k,s in orbits.items()}, "coverages", Counter(sizes))

for p in (11,13,17,19,23,29,31,37,41,43,47):
    matrices = list(similarity_planes(p).values())
    for cols in matrices:
        for i,j in product(range(3),repeat=2):
            assert sum(D[k]*cols[i][k]*cols[j][k] for k in range(3)) == (p*p*D[i] if i==j else 0)
    assert all(any((a[2]*u+b[2]*v+c[2])%5 == 0 for a,b,c in matrices) for u,v in normals)
    print(p,len(matrices))

for e, triple in ((7,(27,27,289)), (15,(8,243,484)), (23,(1,1,1125)),
                  (31,(25,125,1369)), (87,(4,27,4232)), (111,(4,27,5408)),
                  (119,(8,1323,4500))):
    assert 49*e == sum(triple)
    for t in triple:
        for p in range(2,t+1):
            if t%p == 0 and all(p%k for k in range(2,p)):
                assert t%(p*p)==0
