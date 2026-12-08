using System;
using System.Collections.Generic;
using System.Numerics;

public sealed class CubeEight
{
    // With eight sign rows Hadamard gives |det| <= 4096, below this prime.
    const int P = 8191, Bound = 32, Offset = 193;
    readonly int[] weight = new int[8];
    readonly byte[,] entries = new byte[387,64];
    readonly int[] sizes = new int[387], inverse = new int[P];
    readonly int[,] basis = new int[8,8];
    readonly bool[] used = new bool[8];
    readonly int[] row = new int[8], chosen = new int[8], sums = new int[64];
    readonly int[] buckets = new int[4];
    long vectors, levels, rankTests;
    // Pruning below this floor is valid only when an attaining example at or above it is found.
    int bestNorm = 600, bestLevel = 1, attainers;
    int[] witnessWeight, witnessMasks;

    public static void Run()
    {
        var s = new CubeEight();
        s.inverse[1] = 1;
        for (int k=2; k<P; k++) s.inverse[k] = P - (P/k*s.inverse[P%k])%P;
        s.Enumerate(0,0,0,0);
        if (s.witnessWeight == null || s.vectors != 76904685L) throw new Exception("No verified maximum or incomplete scan");
        Console.WriteLine($"COMPLETE vectors={s.vectors} levels={s.levels} rankTests={s.rankTests} equalityCases={s.attainers}");
        Console.WriteLine($"maximum={s.bestNorm}/{s.bestLevel*s.bestLevel} w={string.Join(",",s.witnessWeight)} c={s.bestLevel} masks={string.Join(",",s.witnessMasks)}");
    }
    void Enumerate(int i, int lo, int sum, int norm)
    {
        if (i==6) { Sweep(lo,sum,norm); return; }
        for (int k=lo; k<=Bound; k++) {
            weight[i]=k;
            Enumerate(i+1,k,sum+k,norm+k*k);
        }
    }
    void Sweep(int lo, int sum, int norm)
    {
        Array.Clear(sizes,0,sizes.Length);
        sums[0]=-sum;
        for (int r=0; r<64; r++) {
            if (r!=0) sums[r]=sums[r&(r-1)]+2*weight[BitOperations.TrailingZeroCount((uint)r)];
            int b=sums[r]+Offset;
            entries[b,sizes[b]++]=(byte)r;
        }
        for (int a=lo; a<=Bound; a++) for (int b=a; b<=Bound; b++) {
            vectors++;
            int q=norm+a*a+b*b;
            for (int c=((sum+a+b)%2==0?2:1); bestNorm*c*c<=q*bestLevel*bestLevel; c+=2) {
                levels++;
                buckets[0]=c+a+b+Offset; buckets[1]=c-a+b+Offset;
                buckets[2]=c+a-b+Offset; buckets[3]=c-a-b+Offset;
                if (sizes[buckets[0]]+sizes[buckets[1]]+sizes[buckets[2]]+sizes[buckets[3]]<8) continue;
                rankTests++;
                if (!FullRank()) continue;
                if (q*bestLevel*bestLevel > bestNorm*c*c) {
                    bestNorm=q; bestLevel=c; attainers=0;
                    Console.WriteLine($"improved to {q}/{c*c} after {vectors} vectors");
                }
                attainers++;
                weight[6]=a; weight[7]=b;
                witnessWeight=(int[])weight.Clone(); witnessMasks=(int[])chosen.Clone();
            }
        }
    }
    bool FullRank()
    {
        Array.Clear(used,0,8);
        int rank=0;
        for (int t=0;t<4;t++) for (int k=0;k<sizes[buckets[t]];k++) {
            int mask=entries[buckets[t],k]+64*t;
            for(int j=0;j<8;j++) row[j]=(mask&(1<<j))==0 ? P-1 : 1;
            for(int j=0;j<8;j++) {
                int x=row[j];
                if(x==0) continue;
                if(!used[j]) {
                    used[j]=true;
                    for(int l=j+1;l<8;l++) basis[j,l]=(row[l]*inverse[x])%P;
                    chosen[rank++]=mask;
                    break;
                }
                for(int l=j+1;l<8;l++) {
                    int val=(row[l]-x*basis[j,l])%P;
                    row[l]=val<0?val+P:val;
                }
            }
            if(rank==8) return true;
        }
        return false;
    }
}
