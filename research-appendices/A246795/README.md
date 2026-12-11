# Firoozbakht’s prime records and integer widths

- [The predecessor criterion](record-predecessor.md) proves that A246795 is positive at a record prime exactly when the preceding prime satisfies Firoozbakht's inequality. It verifies the criterion for all 84 noninitial entries in the cited 85-record table. The general positivity conjecture remains open.
- [Integer-width records](integer-widths.md) proves $a(n)=n+5$ for every $n\ge16$ in A246780. It combines the prime-interval estimate with an exact calculation of the first 462 steps.
- [Counting equal widths](width-plateaus.md) gives a two-term asymptotic formula for the multiplicity and longest consecutive run of each integer width in A246778.
- [Record sequence extensions](record-margins.md) gives terms 76–85 for A246794, A246795, A246796 and A246777. The [width checker](record-widths.py) also gives terms 76–85 of A246789 and checks strict increases of the real width along the 85 listed record starts.
- [The Lean reduction](PredecessorReduction.lean) proves the count-window and first-crossing steps for the exact A246795 statement. The [axiom audit](LeanAudit.log) records the standard axioms used. [Submission #256022](https://github.com/lefttosolve2/open-math-agents/pull/256022)

Run `python verify_record_gaps.py`, `python record-margins.py`, `python record-widths.py`, and `python integer-widths.py` from this directory. The programs use exact arithmetic and the supplied certificates. The data source for the record starts is the [A002386 table](https://oeis.org/A002386/b002386.txt).
