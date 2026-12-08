"""Replay both finite certificates for A281910 with integer arithmetic."""
from itertools import accumulate
from math import comb
from pathlib import Path
import json

def advance(state, sign):
    return tuple(accumulate((state[0]+sign,) + state[1:]))

zero_state = (0,)*7
prelude, period = json.loads(Path(__file__).with_name("cycle2124.json").read_text())
assert not prelude and all(s in (-1, 1) for s in period)
state = zero_state
outputs = []
for sign in period:
    state = advance(state, sign)
    outputs.append(state[-1])
assert state == zero_state
assert min(outputs) == -1948 and max(outputs) == 2124

bound = 2123
lookaheads = (1, 2, 3, 4, 6, 8, 12, 16, 20, 24, 32, 48)
def survives(state):
    if abs(state[-1]) > bound:
        return False
    for t in lookaheads:
        drift = sum(comb(t+j-1,j)*state[6-j] for j in range(7))
        reach = comb(t+6,7)
        if abs(drift) > bound + reach:
            return False
    return True

frontier = {zero_state}
visited_count = 1
for depth in range(1,107):
    frontier = {s for old in frontier for sign in (1,-1)
                if survives(s := advance(old,sign))}
    visited_count += len(frontier)
    if not frontier:
        break
assert depth == 106 and not frontier and visited_count == 1961
print(f"period length {len(period)}, output {min(outputs)}..{max(outputs)}")
print(f"lower bound: {visited_count} surviving nodes, empty frontier at depth {depth}")
