using System;
using System.IO;
using System.Linq;
using System.Numerics;

public sealed class CubeNine
{
    // Table 1 in Brent and Osborn, On Minors of Maximal Determinant Matrices.
    // These are all possible absolute values of a 9x9 sign determinant divided by 256.
    static readonly int[] Spectrum = Enumerable.Range(0,41).Concat(new[]{42,44,45,48,56}).ToArray();
    const int Prime=32749, Offset=337, N=9;
    readonly int[] w=new int[N], subset=new int[64], counts=new int[2*Offset+1];
    readonly byte[] rowsBySum=new byte[(2*Offset+1)*64];
    readonly int[] buckets=new int[8], pivots=new int[81], row=new int[N], selected=new int[N];
    readonly int[] inverses=new int[Prime];
    readonly TextWriter output;
    readonly int floor;
    long vectors, levels, rankTests, equals;
    int best, winningLevel, lastWitnessLevel;
    int[] winningWeights, winningRows;
    CubeNine(int lower, TextWriter log) {
        floor=best=lower; winningLevel=1; output=log;
        for (int d=2;d*d<=Prime;d++) if (Prime%d==0) throw new Exception("modulus is composite");
        inverses[1]=1;
        for (int i=2;i<Prime;i++) inverses[i]=Prime-Prime/i*inverses[Prime%i]%Prime;
    }
    static long Choose(int n,int k) {
        long a=1; for (int i=1;i<=k;i++) a=a*(n+1-i)/i; return a;
    }
    public static void Run(string filename,int lo,int hi,int lower) {
        if (lo<0 || hi>Spectrum.Length || lo>=hi || lower<995) throw new ArgumentOutOfRangeException();
        using var file=new StreamWriter(filename);
        file.AutoFlush=true;
        var s=new CubeNine(lower,file);
        for(int i=lo;i<hi;i++) {
            long old=s.vectors; int x=Spectrum[i]; s.w[0]=x;
            s.Enumerate(1,i,x,x*x);
            if (s.vectors-old!=Choose(Spectrum.Length-i+7,8)) throw new Exception("incomplete rank block");
            file.WriteLine($"smallest weight {x}; vectors {s.vectors}; incumbent {s.best}/{s.winningLevel*s.winningLevel}");
        }
        file.WriteLine($"COMPLETE index range [{lo},{hi}); vectors {s.vectors}; levels {s.levels}; rank tests {s.rankTests}; floor {s.floor}; equal cases {s.equals}");
        if (s.winningWeights!=null) file.WriteLine($"attained {s.best}/{s.winningLevel*s.winningLevel} weights={string.Join(",",s.winningWeights)} level={s.lastWitnessLevel} masks={string.Join(",",s.winningRows)}");
    }
    void Enumerate(int j,int lo,int sum,int norm) {
        if(j==6) { Sweep(lo,sum,norm); return; }
        for(int i=lo;i<Spectrum.Length;i++) {
            int x=Spectrum[i]; w[j]=x; Enumerate(j+1,i,sum+x,norm+x*x);
        }
    }
    void Sweep(int lo,int sum,int norm) {
        Array.Clear(counts,Offset-sum,2*sum+1);
        // Clear values outside the active range by testing bounds at query time.
        subset[0]=-sum;
        for(int mask=0;mask<64;mask++) {
            if(mask!=0) subset[mask]=subset[mask&(mask-1)]+2*w[BitOperations.TrailingZeroCount((uint)mask)];
            int i=subset[mask]+Offset;
            rowsBySum[(i<<6)+counts[i]++]=(byte)mask;
        }
        for(int ia=lo;ia<Spectrum.Length;ia++) {
            int a=Spectrum[ia];
            for(int ib=ia;ib<Spectrum.Length;ib++) {
                int b=Spectrum[ib], baseNorm=norm+a*a+b*b, pre=sum+a+b;
                for(int ik=ib;ik<Spectrum.Length;ik++) {
                    int k=Spectrum[ik], q=baseNorm+k*k; vectors++;
                    for(int c=((pre+k)%2==0?2:1); best*c*c<=q*winningLevel*winningLevel; c+=2) {
                        levels++;
                        int t=c+a+b+k;
                        buckets[0]=t;              buckets[1]=t-2*a;
                        buckets[2]=t-2*b;          buckets[3]=t-2*(a+b);
                        buckets[4]=t-2*k;          buckets[5]=t-2*(a+k);
                        buckets[6]=t-2*(b+k);      buckets[7]=t-2*(a+b+k);
                        int count=0, nonempty=0;
                        for(int h=0;h<8;h++) {
                            int v=buckets[h], index=(v < -sum || v>sum)?-1:Offset+v;
                            buckets[h]=index;
                            if(index>=0) { int size=counts[index]; count+=size; if(size>0) nonempty++; }
                        }
                        if(count<9 || (sum>0 && nonempty<4)) continue;
                        rankTests++;
                        if(!FullRank()) continue;
                        bool improved=q*winningLevel*winningLevel>best*c*c;
                        if(improved) { best=q; winningLevel=c; equals=0; }
                        equals++; lastWitnessLevel=c; w[6]=a;w[7]=b;w[8]=k;
                        winningWeights=(int[])w.Clone(); winningRows=(int[])selected.Clone();
                        if(improved || equals==1) output.WriteLine($"witness {q}/{c*c} w={string.Join(",",w)} c={c} masks={string.Join(",",selected)} vectors={vectors}");
                    }
                }
            }
        }
    }
    bool FullRank() {
        Array.Clear(pivots,0,pivots.Length);
        int rank=0;
        for(int h=0;h<8;h++) {
            int index=buckets[h];
            if(index<0) continue;
            for(int s=0;s<counts[index];s++) {
                int mask=rowsBySum[(index<<6)+s]+(h<<6);
                for(int j=0;j<N;j++) row[j]=(mask&(1<<j))==0?Prime-1:1;
                for(int j=0;j<N;j++) {
                    int x=row[j]; if(x==0) continue;
                    int offset=N*j;
                    if(pivots[offset+j]==0) {
                        pivots[offset+j]=1;
                        for(int l=j+1;l<N;l++) pivots[offset+l]=row[l]*inverses[x]%Prime;
                        selected[rank++]=mask; break;
                    }
                    for(int l=j+1;l<N;l++) {
                        int val=(row[l]-x*pivots[offset+l])%Prime;
                        row[l]=val<0?val+Prime:val;
                    }
                }
                if(rank==N) return true;
            }
        }
        return false;
    }
}
