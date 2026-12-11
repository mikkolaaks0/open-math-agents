# Firoozbakht’s prime records and integer widths

- [The predecessor criterion](record-predecessor.md) proves that A246795 is positive at a record prime exactly when the preceding prime satisfies Firoozbakht's inequality. It verifies the criterion for all 84 noninitial entries in the cited 85-record table. The general positivity conjecture remains open.
- [Elementary proof of the predecessor criterion](record-crossing-unconditional.md) uses Chebyshev’s bound and exact integer certificates in place of a short-interval prime theorem.
- [Integer-width records](integer-widths.md) gives a shorter proof of the known formula $a(n)=n+5$ for every $n\ge16$ in A246780 and proves that A246778 omits exactly the six nonnegative values 0, 1, 5, 7, 10 and 20.
- [Counting equal widths](width-plateaus.md) gives a two-term asymptotic formula for the multiplicity and longest consecutive run of each integer width in A246778.
- [Record sequence extensions](record-margins.md) gives terms 76–85 for A246794, A246795, A246796 and A246777. The [width checker](record-widths.py) also gives terms 76–85 of A246789 and checks strict increases of the real width along the 85 listed record starts.
- [Separation of real record widths](record-widths.md) gives sufficient conditions for the strict increase tested in A246789 and bounds the prime-index jump required by any sufficiently late counterexample.
- [Bounds on integer record jumps](bounded-record-jumps.md) shows that the eventual increments of A246779 are bounded by an absolute constant and that its late records use an outgoing prime gap from a fixed finite set.
- [Counting witnesses by a translated interval](translated-windows.md) bounds the difference by one at every prime at least $10^9$ and gives an exact equality criterion and its exceptional-set bound.
- [The Lean reduction](PredecessorReduction.lean) proves the count-window and first-crossing steps for the exact A246795 statement. The [axiom audit](LeanAudit.log) records the standard axioms used. [Submission #256022](https://github.com/lefttosolve2/open-math-agents/pull/256022)

Run `python verify_record_gaps.py`, `python verify_local_gaps.py`, `python record-margins.py`, `python record-widths.py`, `python integer-widths.py`, and `python translated-windows.py` from this directory. The programs use exact arithmetic and the supplied certificates. The data source for the record starts is the [A002386 table](https://oeis.org/A002386/b002386.txt).
