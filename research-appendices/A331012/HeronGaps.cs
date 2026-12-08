using System;
using System.Collections.Generic;
using System.IO;

public static class HeronGaps {
    static long FloorRoot(long n) {
        long root=(long)Math.Sqrt(n);
        while ((root+1)*(root+1)<=n) root++;
        while (root*root>n) root--;
        return root;
    }

    // Bounds z in x*y*z*(x+y+z) <= limit by solving the quadratic in z.
    static long ZMax(long limit,long xy,long sum) =>
        (FloorRoot(sum*sum+4*(limit/xy))-sum)/2;

    public static void Records(long bound,long width,string path) {
        if (bound<1 || bound>10000000000000L || width<1) throw new ArgumentOutOfRangeException();
        using var output=new StreamWriter(path);
        output.AutoFlush=true;
        long total=0, distinct=0;
        int record=0;
        var values=new List<long>();
        for (long low=0;low<bound;low+=width) {
            long high=Math.Min(low+width,bound);
            values.Clear();
            for (long x=1;3*x*x*x*x<=high;x++) {
                for (long y=x; x*y*y*(x+2*y)<=high; y+=2) {
                    long xy=x*y,sum=x+y;
                    long last=ZMax(high,xy,sum);
                    long first=Math.Max(y,ZMax(low,xy,sum)+1);
                    if ((first-y)%2!=0) first++;
                    for (long z=first;z<=last;z+=2)
                        values.Add(xy*z*(sum+z));
                }
            }
            total+=values.Count;
            values.Sort();
            int i=0;
            while (i<values.Count) {
                long area=values[i];
                int begin=i++;
                while (i<values.Count && values[i]==area) i++;
                distinct++;
                int representations=i-begin;
                if (representations>record) {
                    record=representations;
                    output.WriteLine($"{area},{record}");
                }
            }
        }
        output.WriteLine($"# limit {bound}, triangles {total}, distinct {distinct}");
    }
}
