using System;
using System.IO;
using System.Numerics;

public sealed class IndependentCubeNine
{
    const int Bound=56, Target=5819, Center=450, Mod=61;
    readonly int[] w=new int[9], sums=new int[64], count=new int[2*Center+1];
    readonly byte[] points=new byte[(2*Center+1)*64];
    readonly int[] pairSizes=new int[2*Bound+1], basis=new int[64], row=new int[8], selected=new int[9], inv=new int[Mod];
    readonly TextWriter log;
    long tests, exactRanks, attained;
    IndependentCubeNine(TextWriter output) {
        log=output; for(int i=1;i<Mod;i++) for(int j=1;j<Mod;j++) if(i*j%Mod==1) { inv[i]=j;break; }
        for(int i=1;i<Mod;i++) if(inv[i]==0) throw new Exception("nonprime modulus");
    }
    public static void Verify(string path,int firstMax,int lastMax) {
        using var output=new StreamWriter(path);
        output.AutoFlush=true;
        var x=new IndependentCubeNine(output);
        for(int max=firstMax;max<=lastMax;max++) {
            x.w[0]=max; x.Partial(1,max,max,max*max);
            output.WriteLine($"max={max}; eligible levels={x.tests}; affine-rank tests={x.exactRanks}; attainers={x.attained}");
        }
        output.WriteLine($"COMPLETE largest-coordinate interval [{firstMax},{lastMax}]; global comparison value {Target}");
    }
    void Partial(int pos,int upper,int sum,int squares) {
        if(squares+(9-pos)*upper*upper<Target) return;
        if(pos==6) { LastThree(upper,sum,squares); return; }
        for(int a=1;a<=upper;a++) {
            w[pos]=a; Partial(pos+1,a,sum+a,squares+a*a);
        }
    }
    void LastThree(int upper,int sum,int squares) {
        Array.Clear(count,Center-sum,2*sum+1);
        sums[0]=-sum;
        for(int i=0;i<64;i++) {
            if(i>0) sums[i]=sums[i & (i-1)]+2*w[BitOperations.TrailingZeroCount((uint)i)];
            int s=Center+sums[i];
            points[s*64+count[s]++]=(byte)i;
        }
        for(int seventh=1;seventh<=upper;seventh++) {
            int seven=squares+seventh*seventh;
            for(int c=1;c<=2;c++) {
                int cutoff=Target*c*c;
                if(seven+2*seventh*seventh<cutoff) continue;
                int parity=(sum+seventh+c)&1;
                for(int d=parity; d<=2*seventh;d+=2) {
                    int low=Center+c-d, high=Center+c+d;
                    // All four queries are within the fixed-size array. Outside the active
                    // first-six range the histogram is zero except for stale data, masked here.
                    pairSizes[d]=Size(low+seventh,sum)+Size(low-seventh,sum)+
                                 Size(high+seventh,sum)+Size(high-seventh,sum);
                }
                for(int b=1;b<=seventh;b++) {
                    if(seven+2*b*b<cutoff) continue;
                    for(int a=((parity^(b&1))==1?1:2);a<=b;a+=2) {
                        int q=seven+a*a+b*b;
                        if(q<cutoff) continue;
                        tests++;
                        if(pairSizes[a+b]+pairSizes[b-a]<9) continue;
                        exactRanks++;
                        if(!Spans(seventh,b,a,c,sum)) continue;
                        if(q!=cutoff) throw new Exception($"counterexample norm {q} at c={c}");
                        attained++; w[6]=seventh;w[7]=b;w[8]=a;
                        log.WriteLine($"equality w={string.Join(",",w)} c={c} projected basis masks={string.Join(",",selected)}");
                    }
                }
            }
        }
    }
    int Size(int key,int sum) => key<Center-sum || key>Center+sum ? 0:count[key];
    bool Spans(int u,int v,int wlast,int c,int sum) {
        Array.Clear(basis,0,64);
        int origin=-1,rank=0;
        for(int h=0;h<8;h++) {
            int key=Center+c+((h&1)==0?u:-u)+((h&2)==0?v:-v)+((h&4)==0?wlast:-wlast);
            int size=Size(key,sum);
            for(int j=0;j<size;j++) {
                int mask=points[key*64+j]+(h<<6);
                if(origin<0) {selected[0]=origin=mask;continue;}
                int differences=(origin^mask)>>1;
                for(int i=0;i<8;i++) row[i]=(differences>>i)&1;
                for(int i=0;i<8;i++) {
                    int x=row[i];if(x==0) continue;
                    int off=8*i;
                    if(basis[off+i]==0) {
                        for(int k=i;k<8;k++) basis[off+k]=row[k]*inv[x]%Mod;
                        selected[++rank]=mask;break;
                    }
                    for(int k=i+1;k<8;k++) row[k]=(row[k]+(Mod-x)*basis[off+k])%Mod;
                }
                if(rank==8) return true;
            }
        }
        return false;
    }
}
