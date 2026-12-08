// Each new hyperplane retains n-1 basis vertices and adds one outside vertex.
// Canonical representatives have primitive sorted nonnegative 0/1 coefficients.
const fs = require('node:fs');
const [n, target] = process.argv.slice(2,4).map(Number);
const filename=process.argv[4], N=1<<n, widths=Array(n).fill(0);
const planes=[], known=new Set(), height=new Int32Array(N), other=new Int32Array(N);
const basis=new Int16Array(n), second=new Int32Array(n), normal=new Int32Array(n);
const col=new Int32Array(n), temp=new Int32Array(n*n), work=new Int32Array(n*n);
const sorted=new Int32Array(n), bit=new Int8Array(N), prev=new Int16Array(N);
const order=Array.from({length:N},(_,i)=>i);
let generator=32527;
function rand(k) { generator=(Math.imul(generator,1664525)+1013904223)>>>0; return generator%k; }
for(let m=1;m<N;m++){prev[m]=m&(m-1);bit[m]=31-Math.clz32(m^prev[m]);}
function gcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b){const r=a%b;a=b;b=r;}return a;}
function add(v,d) {
  let sum=0,g=0;
  for(let j=0;j<n;j++) {
    let x=v[j];if(x<0){d-=x;x=-x;}
    sorted[j]=x;sum+=x;g=gcd(g,x);
  }
  if(!g || d%g || d<0 || d>sum)throw Error('invalid hyperplane');
  d=Math.min(d,sum-d)/g;
  sorted.sort();
  // Base 40 fits 8 weights and the offset into the exactly represented range.
  let key=d;
  for(let j=0;j<n;j++) {
    const x=sorted[j]/g;
    if(x>=40)throw Error('coordinate bound exceeded');
    key=key*40+x;
  }
  if(!Number.isSafeInteger(key))throw Error('key overflow');
  if(!known.has(key)){ known.add(key);planes.push(key); }
}
function decode(key) {
  for(let j=n-1;j>=0;j--){widths[j]=key%40;key=Math.floor(key/40);}
  return key;
}
function selectBasis(){
  work.fill(0);let rank=0;
  for(const m of order){
    if(height[m])continue;
    for(let j=0;j<n-1;j++)col[j]=(m>>j)&1;col[n-1]=1;
    for(let p=0;p<n;p++){
      if(!col[p])continue;
      const base=p*n, den=work[base+p];
      if(!den){for(let j=p;j<n;j++)work[base+j]=col[j];basis[rank++]=m;break;}
      const mul=col[p];let g=0;
      for(let j=p;j<n;j++){col[j]=den*col[j]-mul*work[base+j];g=gcd(g,col[j]);}
      if(g>1)for(let j=p+1;j<n;j++)col[j]/=g;
    }
    if(rank===n) return;
  }
  throw Error('rank');
}
function cofactor(row,col) {
  const size=n-1;
  let idx=0;
  for(let i=0;i<n;i++)if(i!==row)
    for(let j=0;j<n;j++)if(j!==col)
      temp[idx++]=j===n-1?1:(basis[i]>>j)&1;
  let last=1,sgn=(row+col)%2?-1:1;
  for(let j=0;j<size-1;j++) {
    let p=j;while(p<size&&!temp[p*size+j])p++;
    if(p===size)return 0;
    if(p!==j){
      for(let k=j;k<size;k++){
        const v=temp[p*size+k];temp[p*size+k]=temp[j*size+k];temp[j*size+k]=v;
      }
      sgn=-sgn;
    }
    const pivot=temp[j*size+j];
    for(let i=j+1;i<size;i++)for(let k=j+1;k<size;k++){
      const t=(temp[i*size+k]*pivot-temp[i*size+j]*temp[j*size+k])/last;
      if(!Number.isInteger(t))throw Error('inexact Bareiss division');
      temp[i*size+k]=t;
    }
    last=pivot;
  }
  return sgn*temp[size*size-1];
}
function expand(key) {
  const d=decode(key);height[0]=-d;
  for(let m=1;m<N;m++)height[m]=height[prev[m]]+widths[bit[m]];
  selectBasis();
  for(let i=0;i<n;i++){
    for(let j=0;j<n-1;j++)second[j]=cofactor(i,j);
    second[n-1]=0;
    const c=cofactor(i,n-1);other[0]=c;
    for(let m=1;m<N;m++)other[m]=other[prev[m]]+second[bit[m]];
    if(!other[basis[i]])throw Error('invalid cofactor');
    const slopes=new Set();
    for(let m=0;m<N;m++){
      const y=height[m],z=other[m];
      if(!y)continue;
      // Distinct pivot vertices can produce the same plane in this pencil.
      const g=gcd(y,z)*(y>0?1:-1), sy=y/g, sz=z/g;
      if(Math.abs(sz)>4095 || sy>4095)throw Error('slope overflow');
      const slope=sy*8192+sz;
      if(slopes.has(slope))continue;
      slopes.add(slope);
      for(let j=0;j<n;j++)normal[j]=sz*widths[j]-sy*second[j];
      add(normal,sz*d+sy*c);
    }
  }
}
normal[n-1]=1;add(normal,0);
// Seed all sparse or low-coefficient normal directions as well. A plane is added
// only if a full projected affine basis is found among the vertices it contains.
function seed(at,lo){
  if(at<n){for(let x=lo;x<=5;x++){widths[at]=x;seed(at+1,x);}return;}
  if(widths.reduce(gcd,0)!==1)return;
  const values=new Int32Array(N);
  for(let m=1;m<N;m++)values[m]=values[prev[m]]+widths[bit[m]];
  for(let d=0;2*d<=values[N-1];d++){
    let count=0;
    for(let m=0;m<N;m++){height[m]=values[m]-d;if(!height[m])count++;}
    if(count<n)continue;
    try{selectBasis();}catch{continue;}
    add(widths,d);
  }
}
seed(0,0);
for(let sweep=0;sweep<30&&planes.length<target;sweep++){
  for(let k=N-1;k>0;k--){const i=rand(k+1);[order[k],order[i]]=[order[i],order[k]];}
  for(let k=0;k<planes.length&&planes.length<target;k++)expand(planes[k]);
  console.log('dimension',n,'sweep',sweep,'classes',planes.length);
}
if(planes.length!==target)throw Error('published count not attained');
fs.writeFileSync(filename,planes.map(key=>{const d=decode(key);return widths.join(',')+';'+d;}).join('\n')+'\n');
