using System;
using System.Collections.Generic;
using System.IO;

public static class HeronStream
{
    struct Progression {
        public long area, difference, increment;
    }
    public static void Records(long limit, string path) {
        if(limit<3 || limit>10000000000000L) throw new ArgumentOutOfRangeException();
        var initial=new List<Progression>();
        // a is the shortest side, (a,b,b+d) is the ordered triple. Heron's
        // expression is (a^2-d^2)*((2b+d)^2-a^2); the first b equals a.
        for(long a=1; 3*a*a*(2*a-1)<=limit; a++) for(long d=0;d<a;d++) {
            long factor=a*a-d*d, twice=2*a+d;
            long area=factor*(twice*twice-a*a);
            if(area<=limit) initial.Add(new Progression{
                area=area,difference=4*factor*(twice+1),increment=8*factor});
        }
        initial.Sort((p,q)=>p.area.CompareTo(q.area));
        var heap=initial.ToArray();
        int active=heap.Length, max=0, count=0;
        long value=-1, triangles=0, distinct=0;
        using var file=new StreamWriter(path); file.AutoFlush=true;
        void Done() {
            if(count>max) { max=count; file.WriteLine($"{value},{count}"); }
        }
        while(active>0) {
            var p=heap[0];
            if(p.area!=value) {Done(); value=p.area;count=0;distinct++;}
            count++;triangles++;
            p.area+=p.difference;p.difference+=p.increment;
            if(p.area>limit) p=heap[--active];
            if(active==0) break;
            int i=0;
            while(2*i+1<active) {
                int child=2*i+1;
                if(child+1<active && heap[child+1].area<heap[child].area) child++;
                if(p.area<=heap[child].area) break;
                heap[i]=heap[child]; i=child;
            }
            heap[i]=p;
        }
        Done();
        file.WriteLine($"# limit {limit}, triangles {triangles}, distinct {distinct}, streams {heap.Length}");
    }
}
