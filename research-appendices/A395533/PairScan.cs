using System;
using System.Diagnostics;
using System.Threading.Tasks;

public class PairScan {
    const int Block = 1 << 19;

    static long Sqrt(long n) {
        long r = (long)Math.Sqrt(n);
        while ((r+1)*(r+1) <= n) r++;
        while (r*r > n) r--;
        return r;
    }

    static void Mark(long lo, long hi, bool[] values) {
        for (long power = 1; power <= hi; power *= 2) {
            long highOdd = hi / power;
            long lowOdd = (lo + power - 1) / power;
            long ratio = 2 * power;
            long a = Sqrt(lowOdd / ratio);
            if ((a & 1) == 0) a++;
            for (; a*a <= highOdd; a += 2) {
                long first = Math.Max(a, (lowOdd + a - 1) / a);
                if ((first & 1) == 0) first++;
                long last = Math.Min(highOdd / a, ratio*a - 1);
                if (first > last) continue;
                long jump = 2*power*a;
                long offset = power*a*first-lo;
                long final = power*a*last-lo;
                if (jump >= Block) {
                    values[(int)offset] = true;
                } else {
                    int step = (int)jump;
                    for (int p = (int)offset; p <= (int)final; p += step) values[p] = true;
                }
            }
        }
    }

    static bool LiteralWidth(long n) {
        int sum = 0;
        for (long j=1; j*(j+1)/2<=n; j++)
            if ((j&1)==1) { if(n%j==0) sum++; }
            else { if((n-j/2)%j==0) sum--; }
        return sum!=0;
    }

    class Result {
        public int left, right, count;
        public long[] first = new long[100];
        public long total;
    }

    static Result ScanBlock(int ix,long stop, int verify) {
        long lo=1+(long)ix*Block;
        long hi=Math.Min(stop, lo+Block-1);
        int count=(int)(hi-lo+1);
        bool[] values=new bool[count];
        Mark(lo,hi,values);
        Result r=new Result();
        r.count=count;
        while(r.left<count && values[r.left]) r.left++;
        int run=0;
        for(int i=0;i<count;i++) {
            if(lo+i<=verify && values[i]!=LiteralWidth(lo+i))
                throw new Exception("Mismatch at "+(lo+i));
            if(values[i]) {run++;r.total++;continue;}
            if(run>0 && i-run>0 && r.first[run]==0) r.first[run]=lo+i-run;
            run=0;
        }
        r.right=run;
        return r;
    }

    public static void Run(long stop, int workers, int verify) {
        Stopwatch clock=Stopwatch.StartNew();
        int blocks=(int)((stop+Block-1)/Block);
        long[] first=new long[100];
        int open=0;
        long total=0;
        for(int batch=0;batch<blocks;batch+=256) {
            int count=Math.Min(256,blocks-batch);
            long previousEnd=(long)batch*Block;
            Result[] rs=new Result[count];
            Parallel.For(0,count,new ParallelOptions {MaxDegreeOfParallelism=workers},
                i=>rs[i]=ScanBlock(batch+i,stop,verify));
            for(int i=0;i<count;i++){
                Result r=rs[i];
                long lo=1+(long)(batch+i)*Block;
                total+=r.total;
                if(r.left==r.count) {open+=r.count;continue;}
                int joined=open+r.left;
                if(joined>0 && first[joined]==0)first[joined]=lo-open;
                for(int j=1;j<first.Length;j++) if(first[j]==0)first[j]=r.first[j];
                open=r.right;
            }
            if(batch%2048==0) Console.WriteLine("through={0} marked={1} elapsed={2:F2}",
               Math.Min(stop,(long)(batch+count)*Block),total,clock.Elapsed.TotalSeconds);
            if(previousEnd<5591723874L && (long)(batch+count)*Block>=5591723874L)
                Console.WriteLine("checkpoint through={0} first13={1} first14={2} elapsed={3:F2}",
                    Math.Min(stop,(long)(batch+count)*Block),first[13],first[14],clock.Elapsed.TotalSeconds);
        }
        for(int j=1;j<first.Length;j++)if(first[j]!=0)Console.WriteLine("first({0})={1}",j,first[j]);
        Console.WriteLine("stop={0} marked={1} trailing={2} verified={3} elapsed={4:F2}",stop,total,open,verify,clock.Elapsed.TotalSeconds);
    }
}
