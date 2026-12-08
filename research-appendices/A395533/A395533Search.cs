using System;

public static class A395533Search
{
    public static void Run(long stop)
    {
        const int block = 65536;
        int run = 0;
        long[] first = new long[128];
        int[] widths = new int[block];
        int[] next = new int[(int)Math.Sqrt(2 * stop) + 2];
        int active = 0;
        var clock = System.Diagnostics.Stopwatch.StartNew();
        for (long lo = 1; lo <= stop; lo += block)
        {
            int length = (int)Math.Min(block, stop - lo + 1);
            long high = lo + length - 1;
            Array.Clear(widths, 0, length);
            while ((long)(active + 1) * (active + 2) / 2 <= high)
            {
                active++;
                next[active] = (int)((long)active * (active + 1) / 2 - lo);
            }
            for (int j = 1; j <= active; j++)
            {
                int i = next[j];
                if ((j & 1) == 1)
                    for (; i < length; i += j) widths[i]++;
                else
                    for (; i < length; i += j) widths[i]--;
                next[j] = i - length;
            }
            for (int i = 0; i < length; i++)
            {
                if (widths[i] != 0) { run++; continue; }
                if (run > 0 && first[run] == 0)
                {
                    first[run] = lo + i - run;
                    Console.WriteLine("a({0}) = {1} [{2:F1}s]", run, first[run], clock.Elapsed.TotalSeconds);
                }
                run = 0;
            }
        }
        Console.WriteLine("Scanned through {0} in {1:F1}s", stop, clock.Elapsed.TotalSeconds);
    }
}
