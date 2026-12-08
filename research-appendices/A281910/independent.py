"""Independent finite checks for the exact seventh cumulative-sum bound."""
from pathlib import Path
from math import comb
import hashlib
import json

root=Path(__file__).resolve().parent
prefix, signs=json.loads((root/"cycle2124.json").read_text())
assert not prefix and all(v in (-1,1) for v in signs)
def advance(state,s):
    result=[]
    for old in state:
        s+=old
        result.append(s)
    return tuple(result)

origin=(0,)*7
state=origin
seen=[]
for s in signs*2:
    state=advance(state,s)
    seen.append(state[-1])
    if len(seen)%len(signs)==0:
        assert state==origin
assert len(signs)==1664 and min(seen)==-1948 and max(seen)==2124
assert seen[:1664]==seen[1664:]
assert all(sum(comb(7,j)*(-1)**j*seen[t-j] for j in range(min(t,7)+1))==signs[t%1664] for t in range(len(seen)))

# For an infinite bounded extension, the top coordinate after t further signs
# must lie between the all-minus and all-plus extensions. The recurrence is
# coordinatewise monotone. If even these extremes miss the permitted interval,
# we can discard the present state. Retaining extra states would also be sound.
limit=2123
probes={1,2,3,4,6,8,12,16,20,24,32,48}
def consistent(state):
    if abs(state[-1])>limit:
        return False
    low=high=state
    for t in range(1,49):
        low=advance(low,-1)
        high=advance(high,1)
        if t in probes and (high[-1]<-limit or low[-1]>limit):
            return False
    return True

states={origin}
widths=[1]
depth=0
while states:
    depth+=1
    signs_allowed=(1,) if depth==1 else (-1,1)
    fresh={advance(st,s) for st in states for s in signs_allowed}
    states={st for st in fresh if consistent(st)}
    widths.append(len(states))
    assert depth<=150
assert depth==106 and widths[-2]==1
hexadecimal=f"{sum((s==1)<<i for i,s in enumerate(signs)):0416x}"
digest=hashlib.sha256(bytes(1 if s==1 else 0 for s in signs)).hexdigest()
print("period",len(signs),"extrema",min(seen),max(seen),"return",state)
print("lower-bound empty at depth", depth, "largest frontier",max(widths))
print("certificate (bit i=1 denotes sign +1):",hexadecimal)
print("SHA256 (one byte per sign, +=1 and -=0):",digest)
