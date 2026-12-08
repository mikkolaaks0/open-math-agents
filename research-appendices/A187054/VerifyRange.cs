using System;
using System.Collections.Generic;
using System.Numerics;

public static class SquareFullRange
{
    public static void Check(int limit)
    {
        if (limit < 1000 || limit > 1000000000) throw new ArgumentOutOfRangeException();
        // Enumerate a^2 b^3 with b squarefree; every square-full integer has this unique form.
        var numbers = new List<int>();
        for (long b=1; b*b*b<=limit; b++) {
            bool squareFree=true;
            for (long d=2; d*d<=b; d++) if (b%(d*d)==0) { squareFree=false; break; }
            if (!squareFree) continue;
            long cube=b*b*b;
            for (long a=1; a*a*cube<=limit; a++) numbers.Add((int)(a*a*cube));
        }
        numbers.Sort();
        int[] values = numbers.ToArray();
        for (int i=1; i<values.Length; i++) if (values[i-1]>=values[i]) throw new Exception("duplicate");
        var pair = new ulong[limit/64+1];
        for (int i=0; i<values.Length; i++) {
            int a=values[i];
            if (a>limit/2) break;
            for (int j=i; j<values.Length; j++) {
                int sum=a+values[j];
                if (sum>limit) break;
                pair[sum>>6] |= 1UL << (sum & 63);
            }
        }
        var missing = new List<int>();
        int maxThird=0;
        for (int word=0; word<pair.Length; word++) {
            int start=64*word;
            ulong uncovered=~0UL;
            if (limit-start<63) uncovered=(1UL << (limit-start+1))-1;
            if (word==0) uncovered &= ~1UL; // positive integers only
            foreach (int c in values) {
                int k=word-(c>>6), shift=c&63;
                if (k<0) break;
                ulong shifted=pair[k]<<shift;
                if (shift!=0 && k>0) shifted |= pair[k-1]>>(64-shift);
                ulong next=uncovered & ~shifted;
                if (next!=uncovered && c>maxThird) maxThird=c;
                uncovered=next;
                if (uncovered==0) break;
            }
            while (uncovered!=0) {
                missing.Add(start+BitOperations.TrailingZeroCount(uncovered));
                uncovered &= uncovered-1;
            }
        }
        string result=string.Join(",",missing);
        if (result!="1,2,4,5,7,8,15,23,31,87,111,119") throw new Exception("exceptions: " + result);
        Console.WriteLine($"Checked all positive n <= {limit}; {values.Length} square-full numbers; largest third summand needed by the sweep {maxThird}; exceptions {result}");
    }
}
