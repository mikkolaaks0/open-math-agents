// Searches every difference of same-parity Lucas numbers up to the chosen index.
// All final square tests and factorizations use exact, unbounded integers.
const crypto = require('node:crypto');
const cutoff = Number(process.argv[2] || 100);
const first = Number(process.argv[3] || 2);
const lucas = [2n, 1n];
const fib = [0n, 1n];
while (lucas.length <= 2*cutoff+3) {
  lucas.push(lucas.at(-1)+lucas.at(-2));
  fib.push(fib.at(-1)+fib.at(-2));
}
const primes = [];
const sieve = new Uint8Array(20001);
for (let p=2; p<sieve.length; ++p) {
  if(sieve[p]) continue;
  primes.push(BigInt(p));
  for (let q=p*p;q<sieve.length;q+=p) sieve[q]=1;
}
const primeMemo = new Map(primes.map(p=>[p,true]));
const factorMemo = new Map([[1n,[]]]);
function gcd(a,b) {while (b) [a,b]=[b,a%b]; return a<0n?-a:a;}
function powMod(a,k,p) {
  let u=1n;
  while(k) {if(k&1n)u=u*a%p; a=a*a%p; k>>=1n;}
  return u;
}
function prime(n) {
  if (primeMemo.has(n)) return primeMemo.get(n);
  if(n<2n || !crypto.checkPrimeSync(n,{checks:3})) {primeMemo.set(n,false);return false;}
  // The probabilistic filter only rejects candidates. Every accepted prime is
  // certified by the factorization of n-1 and the Lucas primality criterion.
  for(const q of new Set(factor(n-1n))) {
    let found=false;
    for(let a=2n;a<n;++a) {
      if(powMod(a,n-1n,n)!==1n) {primeMemo.set(n,false);return false;}
      if(gcd(powMod(a,(n-1n)/q,n)-1n,n)===1n) {found=true;break;}
    }
    if(!found) {primeMemo.set(n,false);return false;}
  }
  primeMemo.set(n,true); return true;
}
function split(n) {
  if(prime(n)) return [n];
  for(let c=1n;;++c) {
    let x=2n,y=x,d=1n;
    while(d===1n) {
      x=(x*x+c)%n;
      y=(y*y+c)%n;
      y=(y*y+c)%n;
      d=gcd(x-y,n);
    }
    if(d!==n) return [...factor(d),...factor(n/d)];
  }
}
function factor(a) {
  if(factorMemo.has(a)) return factorMemo.get(a);
  let n=a;const f=[];
  for(const p of primes) {
    if(p*p>n)break;
    while(n%p===0n) {f.push(p);n/=p;}
  }
  if(n>1n) f.push(...split(n));
  if(f.reduce((a,b)=>a*b,1n)!==a)throw Error('factorization');
  factorMemo.set(a,f);return f;
}
function roots(n) {
  if(n<0n)return null;
  if(n<2n)return n;
  let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));
  for(;;) {const y=(x+n/x)/2n;if(y>=x)return x*x===n?x:null;x=y;}
}
const masks = [64,63,65,187,437,899,1517,2021].map(mod=>{
  const squares=new Uint8Array(mod);
  for(let z=0;z<mod;++z)squares[z*z%mod]=1;
  const bigMod=BigInt(mod);
  const tables=Array(mod).fill(0n);
  for(let j=0;j<lucas.length;++j) {
    const residue=Number(lucas[j]%bigMod), bit=1n<<BigInt(j);
    for(let k=0;k<mod;++k) if(squares[(k+mod-residue)%mod]) tables[k]|=bit;
  }
  return [bigMod,tables];
});
let pairs=0,candidates=0,checked=0;
const triples=new Map();
for(let i=first;i<=cutoff;++i) {
  for(let j=i%2; j<i; j+=2) {
    const diff=lucas[i]-lucas[j];
    if(diff%4n===2n) continue;
    const u=(i+j)/2, v=(i-j)/2;
    const fs=v%2 ? [...factor(lucas[u]),...factor(lucas[v])] :
      [5n,...factor(fib[u]),...factor(fib[v])];
    if(fs.reduce((a,b)=>a*b,1n)!==diff)throw Error('Lucas identity');
    ++pairs;
    fs.sort((a,b)=>a<b?-1:a>b?1:0);
    const ds=[1n];
    for(let p=0;p<fs.length;) {
      const q=fs[p],last=ds.length;let power=q;
      while(p<fs.length && fs[p]===q) {
        for(let h=0;h<last;++h) ds.push(ds[h]*power);
        ++p; power*=q;
      }
    }
    const existing=(1n<<BigInt(i))|(1n<<BigInt(j));
    for(const d of ds) {
      const e=diff/d;
      if(d>e || (e-d)%2n) continue;
      ++candidates;
      const y=(e-d)/2n, k=lucas[i]+y*y;
      if(k>=lucas.at(-1))throw Error('Lucas index limit');
      let left=~existing;
      for(const [mod,table] of masks) {
        left &= table[Number(k%mod)];
        if(!left) break;
      }
      if(!left)continue;
      const indices=[i,j];
      while(left) {
        const bit=left&-left;
        const h=bit.toString(2).length-1;
        left^=bit;
        ++checked;
        if(roots(k-lucas[h])!==null) indices.push(h);
      }
      if(indices.length>2) triples.set(k,indices.sort((a,b)=>a-b));
      if(indices.length>=4) {
        console.log(JSON.stringify({k:k.toString(),solutions:indices.map(i=>[i,roots(k-lucas[i]).toString()])}));
        process.exit(0);
      }
    }
  }
  if(i%25===0) console.error(JSON.stringify({i,pairs,candidates,checked,triples:triples.size}));
}
const largest=[...triples.keys()].reduce((a,b)=>a>b?a:b,0n);
if(process.argv[4]==='show') {
  for(const [k,ii] of [...triples].sort((a,b)=>a[0]<b[0]?-1:1)) {
    console.log(JSON.stringify([k.toString(),ii,ii.map(i=>roots(k-lucas[i]).toString())]));
  }
}
console.log(JSON.stringify({first,cutoff,pairs,candidates,checked,triples:triples.size,largestTriple:largest.toString(),indices:triples.get(largest),guaranteedBelow:lucas[cutoff+1].toString()}));
