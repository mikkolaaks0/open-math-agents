from hashlib import sha256
from itertools import accumulate
import json
from pathlib import Path

src=Path(__file__).with_name("cycle2124.json")
pre, cycle=json.loads(src.read_text())
assert not pre and all(x in (-1,1) for x in cycle)
state=(0,)*7
coeffs=[]
for v in cycle:
    state=tuple(accumulate((state[0]+v,)+state[1:]))
    coeffs.append(state[-1])
assert state==(0,)*7
period=next(k for k in range(1,len(cycle)+1) if len(cycle)%k==0 and
            cycle == cycle[:k]*(len(cycle)//k))
print("length",len(cycle),"least period",period,"range",min(coeffs),max(coeffs))
for b in (min(coeffs),max(coeffs)):
    print(b,[i for i,v in enumerate(coeffs) if v==b])
q=coeffs
for _ in range(7):
    q=[q[0]]+[y-x for x,y in zip(q,q[1:])]
assert q==cycle
print("SHA-256 signs as ASCII +/-",sha256(''.join('+' if v==1 else '-' for v in cycle).encode()).hexdigest())
