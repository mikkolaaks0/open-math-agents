# A maximal 21-prime cluster of span 86

The 21 consecutive primes from **686962597479437604159786541481** to **686962597479437604159786541567** have successive gaps at most 8. The offsets from the first prime are

```
0 2 6 8 12 20 26 30 36 38 42 48 50 56 62 66 68 72 78 80 86
```

Raanan Chermoni and Jaroslaw Wroblewski supplied the first 20 offsets in 2019. The original 20-tuple catalogue dates the entry to 27 April 2019. The prime at offset 86 extends their tuple. Both adjacent gaps exceed 8, making this cluster maximal under the gap constraint. [Original 20-tuple entry](https://pzktupel.de/KTHIST/kt020.php#:~:text=686962597479437604159786541481) · [Archive of prime tuples](https://pzktupel.de/smarchive.php)

The certificate in `span86.json` supplies recursive Lucas primality certificates and a proper divisor for every other integer between the starting prime minus 8 and the ending prime plus 8. Running `python verify86.py` from this directory checks the certificate using only Python's standard library. Run with ordinary assertions enabled. The widest gap inside is exactly 8.

The two tuple archives inspected list the 20-prime subtuple. Searches for the full endpoint and the maximal span did not locate an earlier report for this particular extension. Priority for that observation remains undetermined. Screening 1,252 numerical seeds from 13 datasets gave 86 as the largest span observed in that screen. The original A400690 question asks for a later cluster of span at least 112, so it remains open here. [OEIS A400690](https://oeis.org/A400690)
