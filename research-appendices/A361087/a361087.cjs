// Exhaustive upper-bound and attaining-matrix certificates for centered cube sections.
const fs=require('node:fs');
const path=require('node:path');
const prime=1009;
const inverse=Array(prime).fill(0);
for(let i=1;i<prime;i++) for(let j=1;j<prime;j++) if(i*j%prime===1) {inverse[i]=j;break;}
function rank(rows,n) {
  const bases=Array(n).fill(null), chosen=[];
  for(const mask of rows) {
    const row=Array.from({length:n},(_,j)=>(mask>>j&1)?1:prime-1);
    for(let j=0;j<n;j++) if(row[j]) {
      if(bases[j]===null) {
        const inv=inverse[row[j]];
        bases[j]=row.map(x=>x*inv%prime);
        chosen.push(mask);
        break;
      }
      const coef=row[j];
      for(let k=j;k<n;k++) row[k]=((row[k]-coef*bases[j][k])%prime+prime)%prime;
    }
    if(chosen.length===n) break;
  }
  return chosen;
}
function certify(n,maxCoordinate,threshold) {
  const normal=Array(n).fill(0);
  const total=2**n;
  const sums=new Int16Array(total);
  const bit=Array.from({length:total},(_,m)=>m?31-Math.clz32(m&(-m)):0);
  const counts={vectors:0,instancesAtOrAbove:0,instancesStrictlyAbove:0,tooFewRowsStrict:0,rankDeficientStrict:0};
  const equalities=[];
  function visit() {
    counts.vectors++;
    const norm=normal.reduce((s,x)=>s+x*x,0), l1=normal.reduce((s,x)=>s+x,0);
    if(norm<threshold) return;
    sums[0]=-l1;
    for(let mask=1;mask<total;mask++) sums[mask]=sums[mask&(mask-1)]+2*normal[bit[mask]];
    for(let c=(l1%2||2);threshold*c*c<=norm;c+=2) {
      const strict=threshold*c*c<norm;
      counts.instancesAtOrAbove++;
      if(strict)counts.instancesStrictlyAbove++;
      const rows=[];
      for(let m=0;m<total;m++) if(sums[m]===c)rows.push(m);
      if(rows.length<n) {if(strict)counts.tooFewRowsStrict++;continue;}
      const chosen=rank(rows,n);
      if(chosen.length<n) {if(strict)counts.rankDeficientStrict++;continue;}
      if(strict) throw new Error('counterexample '+JSON.stringify({normal,c,norm,chosen}));
      equalities.push({normal:normal.slice(),c,norm,independentRowMasks:chosen,totalRows:rows.length});
    }
  }
  function enumerate(i,start) {
    if(i===n){visit();return;}
    for(let x=start;x<=maxCoordinate;x++){normal[i]=x;enumerate(i+1,x);}
  }
  enumerate(0,0);
  if(counts.tooFewRowsStrict+counts.rankDeficientStrict!==counts.instancesStrictlyAbove || !equalities.length)
    throw new Error('incomplete enumeration or no attaining example');
  return {n,maxCoordinate,threshold,counts,equalities};
}
const reports=[certify(6,6,59),certify(7,14,203)];
fs.writeFileSync(path.join(__dirname,'a361087-result.json'),JSON.stringify(reports,null,2)+'\n');
console.log(JSON.stringify(reports));
