/* Finds the place on the inner road from one single picture: the red-roofed booth, both edges of the road against the grass, the hedge island and the
   two gate pillars, compared with the measured map (roadmap.json). No page code in here.
   Map: x east, y up, z south, metres. R: camera to tracker frame, row by row (camera: x right, y up, looks along -z).
   Pose: [x, z, y of the eye, turn from tracker to map, small tilt up, small lean, small change of the focal length] */
function RoadLib(){
const D=Math.PI/180,cl=(v,a,b)=>v<a?a:v>b?b:v,wrap=a=>{a=(a+Math.PI)%(2*Math.PI);return(a<0?a+2*Math.PI:a)-Math.PI};
/* grass and leaves high, asphalt, concrete and white walls about 0, the red roof below 0. Brightness falls out, so shade does not matter much */
function green(d,w,h,k=1){const n=w*h,a=new Float32Array(n),b=new Float32Array(n),r=Math.max(1,Math.round(k*1.25)-(k<1.4?0:0)),m=1/(2*r+1);for(let i=0,j=0;i<n;i++,j+=4){const r=d[j],g=d[j+1],q=d[j+2];a[i]=(2*g-r-q)/(r+g+q+30)}
  for(let y=0;y<h;y++){const o=y*w;let t=a[o]*(r+1);for(let x=1;x<=r;x++)t+=a[o+Math.min(w-1,x)];for(let x=0;x<w;x++){b[o+x]=t*m;t+=a[o+Math.min(w-1,x+r+1)]-a[o+Math.max(0,x-r)]}}
  const t=new Float32Array(w);for(let x=0;x<w;x++){t[x]=b[x]*(r+1);for(let y=1;y<=r;y++)t[x]+=b[Math.min(h-1,y)*w+x]}for(let y=0;y<h;y++){const o=y*w,u=Math.min(h-1,y+r+1)*w,v=Math.max(0,y-r)*w;for(let x=0;x<w;x++){a[o+x]=t[x]*m;t[x]+=b[u+x]-b[v+x]}}return{g:a,w,h}}
const at=(I,x,y)=>{x-=.5;y-=.5;if(!(x>=0&&y>=0&&x<=I.w-1.01&&y<=I.h-1.01))return NaN;const i=x|0,j=y|0,a=x-i,b=y-j,k=j*I.w+i,g=I.g;return(g[k]*(1-a)+g[k+1]*a)*(1-b)+(g[k+I.w]*(1-a)+g[k+I.w+1]*a)*b};
/* the roof measured exactly: a soft triangle is fitted to the red area. box: [left, right, eaves y, top y] from findRoof. Returns left tip, right tip, top and the misfit */
function roof(d,w,h,box){const W=box[1]-box[0],y0=box[3],y1=box[2],H=y1-y0+1,xc=(box[0]+box[1])/2,X0=Math.max(0,Math.floor(box[0]-W*.4-3)),X1=Math.min(w,Math.ceil(box[1]+W*.4+3)),Y0=Math.max(0,Math.floor(y0-H*.6-2)),Y1=Math.min(h,Math.ceil(y1+H*.45+4)),nw=X1-X0,nh=Y1-Y0,st=Math.max(1,Math.floor(nw/70)),G=[];
  const rd=(x,y)=>{const j=(y*w+x)*4,r=d[j],g=d[j+1],b=d[j+2];return(r-Math.max(g,b))/(r+g+b+30)},c=[];for(let y=Math.round(y0+H*.45);y<=y0+H*.85;y++)for(let x=Math.round(xc-W*.2);x<=xc+W*.2;x++)c.push(rd(x,y));if(c.length<4)return null;c.sort((a,b)=>a-b);const m=c[Math.floor(c.length*.55)];if(m<.05)return null;
  for(let y=Y0;y+st<=Y1;y+=st)for(let x=X0;x+st<=X1;x+=st){let s=0;for(let a=0;a<st;a++)for(let b=0;b<st;b++)s+=rd(x+b,y+a);G.push([x+st/2,y+st/2,cl(s/st/st/m,0,1.05)])}
  // [left x, right x, eaves y in the middle, slope of the eaves, top x, top y]
  let q=[box[0]-W*.05,box[1]+W*.05,y1+1,0,xc,y0-H*.12];const sg=z=>1/(1+Math.exp(-cl(z,-30,30)));
  const mod=(q,sf)=>{const lx=q[0],rx=q[1],cx=(lx+rx)/2,ly=q[2]+q[3]*(lx-cx),ry=q[2]+q[3]*(rx-cx),e=(ax,ay,bx,by)=>{const dx=bx-ax,dy=by-ay,l=Math.hypot(dx,dy)||1;return(x,y)=>((x-ax)*dy-(y-ay)*dx)/l},a=e(lx,ly,q[4],q[5]),b=e(q[4],q[5],rx,ry),c=e(rx,ry,lx,ly);return(x,y)=>sg(-a(x,y)/sf)*sg(-b(x,y)/sf)*sg(-c(x,y)/sf)};
  let err=1;const dl=[.05,.05,.05,.004,.05,.05];for(let it=0;it<16;it++){const sf=(it<5?1.3:.75)*Math.max(1,st*.8),f0=mod(q,sf),F=dl.map((e,i)=>{const p=q.slice();p[i]+=e;return mod(p,sf)}),A=dl.map(()=>new Array(6).fill(0)),b=new Array(6).fill(0);let s=0,n=0;for(const g of G){const v=f0(g[0],g[1]),r=g[2]-v,J=F.map((f,i)=>(f(g[0],g[1])-v)/dl[i]),k=1/(1+(r/.35)**2);s+=k*r*r;n+=k;for(let i=0;i<6;i++){b[i]+=k*J[i]*r;for(let j=0;j<6;j++)A[i][j]+=k*J[i]*J[j]}}
    err=Math.sqrt(s/n);const lm=it<8?.05:.004;for(let i=0;i<6;i++)A[i][i]+=lm*A[i][i]+1e-5;A[3][3]+=60;b[3]-=60*q[3];const t=solve(A,b,6);if(!t||t.some(v=>v!==v))return null;const mx=Math.max(...t.map((v,i)=>i===3?0:Math.abs(v))),k=Math.min(1,W*.2/Math.max(mx,1e-6));for(let i=0;i<6;i++)q[i]+=t[i]*k}
  const n=q[1]-q[0],cx=(q[0]+q[1])/2,T=q[2]-q[5];if(!(n>W*.8&&n<W*1.75+5&&T>n*.16&&T<n*.75&&Math.abs(q[3])<.3&&Math.abs(q[4]-cx)<n*.22&&err<.27))return null;return{l:[q[0],q[2]+q[3]*(q[0]-cx)],r:[q[1],q[2]+q[3]*(q[1]-cx)],t:[q[4],q[5]],err}}
/* the view for one pose: map point -> [px, py, depth] */
function view(C,p){const c=Math.cos(p[3]),s=Math.sin(p[3]),R=C.R,ca=Math.cos(p[4]),sa=Math.sin(p[4]),cb=Math.cos(p[5]),sb=Math.sin(p[5]),m=[0,1,2].map(k=>[R[k]*c-R[6+k]*s,R[3+k],R[k]*s+R[6+k]*c]);
  const r0=[0,1,2].map(j=>cb*m[0][j]+sb*m[1][j]),r1=[0,1,2].map(j=>-sb*m[0][j]+cb*m[1][j]),y1=[0,1,2].map(j=>ca*r1[j]+sa*m[2][j]),z1=[0,1,2].map(j=>-sa*r1[j]+ca*m[2][j]),X=p[0],Z=p[1],Y=p[2],f=C.f*(1+(p[6]||0)),hw=C.w/2,hh=C.h/2;
  const a0=r0[0],a1=r0[1],a2=r0[2],b0=y1[0],b1=y1[1],b2=y1[2],c0=z1[0],c1=z1[1],c2=z1[2];return(x,y,z)=>{const a=x-X,b=y-Y,e=z-Z,q=-(c0*a+c1*b+c2*e);return q<.5?null:[hw+f*(a0*a+a1*b+a2*e)/q,hh-f*(b0*a+b1*b+b2*e)/q,q]}}
/* map lines: a point every metre with the side where the grass is, and three places on each side of the line */
const AW=[.35,.8,1.5];
function prep(M){const hs=M.hs,u=M.dir,L=M.lines.map(l=>{const P=[];for(let i=0;i+1<l.p.length;i++){const A=l.p[i],B=l.p[i+1],d=Math.hypot(B[0]-A[0],B[2]-A[2]),n=Math.max(1,Math.round(d/.5)),nx=-(B[2]-A[2])/d*l.g,nz=(B[0]-A[0])/d*l.g;for(let k=0;k<n;k++){const t=k/n,x=A[0]+(B[0]-A[0])*t,z=A[2]+(B[2]-A[2])*t,s=(x-M.o[0])*u[0]+(z-M.o[1])*u[1];P.push([x,A[1]+(B[1]-A[1])*t,z,nx,nz,l.k==='right'?cl((s+3)/6,.35,1):l.k==='isl'?.8:1])}}return{k:l.k,P,ring:!!l.ring}});
  /* small corrections of the coarse survey heights along the road, found by the joint fit */
  const dh=(x,z)=>{const a=(x-M.o[0])*u[0]+(z-M.o[1])*u[1],o=(x-M.o[0])*u[2]+(z-M.o[1])*u[3];if(o<-9||o>18||a<-62||a>76)return 0;let i=0;while(i<hs.length-2&&a>hs[i+1][0])i++;const t=cl((a-hs[i][0])/(hs[i+1][0]-hs[i][0]),0,1),e=Math.min(cl((o+9)/5,0,1),cl((18-o)/5,0,1))*Math.min(cl((a+62)/15,0,1),cl((76-a)/15,0,1));return(hs[i][1]+(hs[i+1][1]-hs[i][1])*t+M.hc*cl(o-3.5,-8,8))*e};return{...M,L,dh}}
/* how well one pose fits, tolerant: compares strips of the ground beside the lines, measured in metres, and the pillars */
function score(C,I,M,p,full){const v=view(C,p),no=C.no;let sum=0;const n=M.L.map(()=>[0,0,0]);for(let li=0;li<M.L.length;li++){const l=M.L[li],st=full?1:2;let last=null;for(let i=0;i<l.P.length;i+=st){const q=l.P[i],dx=p[0]-q[0],dz=p[1]-q[2];if(l.ring&&dx*q[3]+dz*q[4]>-.12*Math.hypot(dx,dz))continue;const b=v(q[0],q[1],q[2]);if(!b||b[2]>75||b[0]<4||b[1]<4||b[0]>C.w-4||b[1]>C.h-4||no&&no(b[0],b[1])){last=null;continue}
      let a=0,c=0,k=0,m=0;for(const w of AW){const g=v(q[0]+q[3]*w,q[1],q[2]+q[4]*w),h=v(q[0]-q[3]*w,q[1],q[2]-q[4]*w);if(g&&h){const e=at(I,g[0],g[1]),f=at(I,h[0],h[1]);if(e===e&&!(no&&no(g[0],g[1]))){a+=Math.min(e,.22);k++}if(f===f&&!(no&&no(h[0],h[1]))){c+=Math.min(f,.22);m++}}}if(!k||!m){last=b;continue}
      const step=last?Math.min(1,Math.hypot(b[0]-last[0],b[1]-last[1])/(5*st*C.k)):.5,d=a/k-c/m,e=cl((d-.03)*20,-1,1.5)*q[5]*step*st;last=b;sum+=e;const t=n[li];t[0]+=step*st;t[1]+=e;if(d>.045)t[2]+=step*st}}
  let br=0;const B=[];for(const z of M.bars){const e=bar(C,I,v,z,z===M.bars[0]);B.push(e);if(e!=null)br+=cl((e-.025)*60,-3,5)}return{v:sum+br,br,B,n}}
/* a pillar: grey between green. two: green expected on both sides, else only on its left */
function bar(C,I,v,b,two){const A=v(b[0],b[1],b[2]),T=v(b[0],b[3],b[2]);if(!A||!T)return null;const hw=b[4]*C.f/A[2],e=Math.max(1.6*C.k,hw*.45);if(A[0]<hw+e*2||A[0]>C.w-hw-e*2||T[1]<4||A[1]>C.h-4)return null;let s=0,n=0;for(let k=0;k<7;k++){const t=.2+.68*k/6,x=A[0]+(T[0]-A[0])*t,y=A[1]+(T[1]-A[1])*t;if(C.no&&(C.no(x,y)||C.no(x-hw-e,y)||C.no(x+hw+e,y)))continue;const m=(at(I,x,y)+at(I,x-hw*.5,y)+at(I,x+hw*.5,y))/3,l=Math.min(.2,(at(I,x-hw-e,y)+at(I,x-hw-2*e,y))/2),r=Math.min(.2,(at(I,x+hw+e,y)+at(I,x+hw+2*e,y))/2);s+=(two?(l+r)/2:l)-Math.max(-.02,m);n++}return n>3?s/n:null}
function solve(A,b,n){const m=A.map((r,i)=>[...r,b[i]]);for(let i=0;i<n;i++){let k=i;for(let j=i+1;j<n;j++)if(Math.abs(m[j][i])>Math.abs(m[k][i]))k=j;[m[i],m[k]]=[m[k],m[i]];if(Math.abs(m[i][i])<1e-12)return null;for(let j=0;j<n;j++)if(j!==i){const q=m[j][i]/m[i][i];if(q)for(let c=i;c<=n;c++)m[j][c]-=q*m[i][c]}}return m.map((r,i)=>r[n]/r[i])}
function inv(A,n){const o=[];for(let i=0;i<n;i++){const e=new Array(n).fill(0);e[i]=1;const c=solve(A,e,n);if(!c)return null;o.push(c)}return o[0].map((_,i)=>o.map(r=>r[i]))}
function info(N,pr){const a=[0,1,3],b=[2,4,5,6],k=[1,1,30],m=N.map(r=>r.slice());for(const i of a)if(pr.s[i])m[i][i]-=1/pr.s[i]**2;const B=inv(b.map(i=>b.map(j=>m[i][j])),4);if(!B)return null;return a.map((i,p)=>a.map((j,q)=>{let v=m[i][j];for(let e=0;e<4;e++)for(let f=0;f<4;f++)v-=m[i][b[e]]*B[e][f]*m[b[f]][j];return v/k[p]/k[q]}))}
const NP=7,H_=[.02,.02,.01,2e-4,2e-4,2e-4,1e-3];
/* where the roof tips are for one pose */
function ends(M,p,v){const B=M.booth,dx=B.x-p[0],dz=B.z-p[1],d=Math.hypot(dx,dz),s=B.r/d,k=B.r*Math.sqrt(1-s*s),ox=-B.r*s*dx/d,oz=-B.r*s*dz/d,l=v(B.x+ox+dz/d*k,B.e,B.z+oz-dx/d*k),r=v(B.x+ox-dz/d*k,B.e,B.z+oz+dx/d*k),t=v(B.x,B.t,B.z);return l&&r&&t?[l[0],l[1],r[0],r[1],t[0],t[1]]:null}
/* least squares on where the edges really are in the picture. T: measured roof [lx,ly,rx,ry,tx,ty]. pr: values and spreads that are known before */
function refine(C,I,M,p0,T,pr,its){let p=p0.slice(),N=null,rms=9,used=0;const k1=C.k,seen=M.L.map(()=>[0,0]);let bars=0;
  for(let it=0;it<its;it++){const A=[...Array(NP)].map(()=>new Array(NP).fill(0)),b=new Array(NP).fill(0),V=[p,...H_.map((e,i)=>{const q=p.slice();q[i]+=e;return q})].map(q=>view(C,q)),wide=it<2?1:it<5?.6:.38;let rr=0,rn=0;used=0;bars=0;for(const q of seen)q[0]=q[1]=0;
    const put=(J,r,w)=>{for(let i=0;i<NP;i++){b[i]+=w*J[i]*r;for(let j=0;j<NP;j++)A[i][j]+=w*J[i]*J[j]}};
    M.L.forEach((l,li)=>{let last=null;for(const q of l.P){const dx=p[0]-q[0],dz=p[1]-q[2];if(l.ring&&dx*q[3]+dz*q[4]>-.12*Math.hypot(dx,dz))continue;const c=V[0](q[0],q[1],q[2]);if(!c||c[2]>75||c[0]<8||c[1]<8||c[0]>C.w-8||c[1]>C.h-8)continue;if(last&&Math.hypot(c[0]-last[0],c[1]-last[1])<4*k1)continue;last=c;if(C.no&&C.no(c[0],c[1]))continue;
        const n2=V[0](q[0]+q[3]*.3,q[1],q[2]+q[4]*.3),t2=V[0](q[0]-q[4]*.3,q[1],q[2]+q[3]*.3);if(!n2||!t2)continue;let tx=t2[0]-c[0],ty=t2[1]-c[1],tl=Math.hypot(tx,ty);if(tl<1e-3)continue;tx/=tl;ty/=tl;let nx=-ty,ny=tx,pm=((n2[0]-c[0])*nx+(n2[1]-c[1])*ny)/.3;if(pm<0){nx=-nx;ny=-ny;pm=-pm}
        // pm: pixels per metre across the line. u: size of the step filter
        const u=Math.max(1.3*k1,.22*pm),rg=Math.max(3.2*k1,1.1*pm)*wide+k1,st=u/3,m=Math.ceil(rg/st),S=[];for(let i=-m-9;i<=m+9;i++){const o=i*st;S.push(at(I,c[0]+nx*o,c[1]+ny*o))}
        let bs=.035,bi=null;const D_=[];for(let i=-m;i<=m;i++){const j=i+m+9,g=(S[j+3]+S[j+6]+S[j+9]-S[j-3]-S[j-6]-S[j-9])/3,e=g-.02*Math.abs(i*st)/rg;D_.push(g);if(e>bs){bs=e;bi=i}}seen[li][0]++;if(bi==null)continue;let bo=bi*st;{const j=bi+m,a=D_[j-1],e=D_[j+1],g=D_[j];if(a===a&&e===e&&a<g&&e<g)bo+=st*.5*(a-e)/(a-2*g+e)}if(C.no&&C.no(c[0]+nx*bo,c[1]+ny*bo))continue;
        const U=V.map(v=>v(q[0],q[1],q[2]));if(U.some(e=>!e))continue;const J=H_.map((e,i)=>((U[i+1][0]-U[0][0])*nx+(U[i+1][1]-U[0][1])*ny)/e),sg=Math.hypot(1.5*k1,.22*pm),w=q[5]*Math.min(1,bs/.1)/(sg*sg)/(1+(bo/sg/1.8)**2)*.3;put(J,bo,w);rr+=w*(bo/sg)**2*sg*sg;rn+=w*sg*sg;used++;if(Math.abs(bo)<2.2*sg)seen[li][1]++}});
    // pillars: middle of the grey bar
    M.bars.forEach((z,zi)=>{const a=V[0](z[0],z[1]+(z[3]-z[1])*.5,z[2]);if(!a)return;const hw=z[4]*C.f/a[2],vt=(z[3]-z[1])*C.f/a[2],e=Math.max(1.6*k1,hw*.45),rg=(it<3?7:3.5)*k1;if(a[0]<hw+e*2+rg||a[0]>C.w-hw-e*2-rg)return;let bs=.03,bo=null;const st=.4*k1;for(let o=-rg;o<=rg+.01;o+=st){let s=0,n=0;for(const t of[-.3,-.17,-.04,.09,.22,.33]){const y=a[1]+t*vt,x=a[0]+o;if(C.no&&C.no(x+hw+e,y))continue;const l=Math.min(.2,(at(I,x-hw-e,y)+at(I,x-hw-2*e,y))/2),r=Math.min(.2,(at(I,x+hw+e,y)+at(I,x+hw+2*e,y))/2),m=(at(I,x,y)+at(I,x-hw*.6,y)+at(I,x+hw*.6,y))/3;s+=(zi?l:(l+r)/2)-Math.max(-.02,m);n++}s=n>3?s/n:-1;s-=.0025*Math.abs(o)/k1;if(s>bs){bs=s;bo=o}}
      if(bo==null)return;const U=V.map(v=>v(z[0],z[1]+(z[3]-z[1])*.5,z[2])),J=H_.map((e,i)=>(U[i+1][0]-U[0][0])/e),sg=(zi?2.2:1.2)*k1;put(J,bo,1/sg**2/(1+(bo/sg/2.5)**2));bars+=zi?.5:1;used++});
    // the red roof
    if(T){const E=V.map((v,i)=>{const q=p.slice();if(i)q[i-1]+=H_[i-1];return ends(M,q,v)});if(E.every(e=>e))for(const[i,s]of[[0,1.3],[1,1.8],[2,1.3],[3,1.8],[4,1.2],[5,1.8]]){const J=H_.map((e,j)=>(E[j+1][i]-E[0][i])/e),r=T[i]-E[0][i],g=s*k1;put(J,cl(r,-14*k1,14*k1),1/g/g/(1+(r/g/4)**2))}}
    for(let i=0;i<NP;i++)if(pr.s[i]){A[i][i]+=1/pr.s[i]**2;b[i]+=(pr.v[i]-p[i])/pr.s[i]**2}
    for(let i=0;i<NP;i++)A[i][i]+=1e-6;const d=solve(A,b,NP);if(!d||d.some(e=>e!==e))return null;const m=Math.min(1,2.5/Math.max(.01,Math.hypot(d[0],d[1])));for(let i=0;i<NP;i++)p[i]+=d[i]*m;N=A;rms=Math.sqrt(rr/Math.max(1e-9,rn));if(it>5&&Math.hypot(d[0],d[1])<.01)break}
  return{p,N,rms,used,seen:seen.map(q=>q.slice()),bars}}
/* which lines were really seen */
function judge(w,M){const C6=w.C,u=M.dir;w.sx=Math.sqrt(Math.max(0,C6[0][0]+C6[1][1]));w.sy=Math.sqrt(Math.max(0,C6[3][3]));w.s=(w.p[0]-M.o[0])*u[0]+(w.p[1]-M.o[1])*u[1];w.o=(w.p[0]-M.o[0])*u[2]+(w.p[1]-M.o[1])*u[3];const f=w.e.n,sh=i=>f[i][0]?f[i][2]/f[i][0]:0;w.left=sh(0);w.right=sh(1);w.isl=sh(2);w.nl=f[0][0];w.nr=f[1][0];w.ni=f[2][0];w.L=w.nl>4&&w.left>.6;w.R=w.nr>4&&w.right>.6;w.P=w.e.B[0]!=null&&w.e.B[0]>.05;
  // an edge that must be in the picture but is not there speaks against the place
  w.bad=w.nl>6&&w.left<.35||w.nr>6&&w.right<.35}
/* C.tl: tilt and lean of the camera against the sensors, learned from earlier pictures, and their spread */
/* the place is nearly known already (p0, spreads s of x, z, turn): only the exact step, the booth need not be in the picture */
function near(I,C,T,M,land,p0,s,eye){C.k=C.k||Math.max(1,C.f/457);T=T&&T.l?[...T.l,...T.r,...T.t]:T;const ground=(x,z)=>land(x,z)+M.dh(x,z),tl=C.tl||[0,0,.8*D],pr={v:[p0[0],p0[1],p0[2],p0[3],tl[0],tl[1],0],s:[s[0],s[1],eye||.1,s[2],tl[2],tl[2],Math.min(.02,C.sf||.012)]};let q=null,qe=null,qv=-1e9,qr=0;
  // the edges can be mistaken for one another when the turn is off: from several turns, the one that fits the picture best
  for(const k of[0,-1.7,1.7,-.85,.85]){const a=refine(C,I,M,[p0[0],p0[1],p0[2],p0[3]+k*s[2],tl[0],tl[1],0],T,pr,9);if(!a)continue;const e=score(C,I,M,a.p,true),E=T?ends(M,a.p,view(C,a.p)):null,re=E?Math.sqrt(E.reduce((s,v,i)=>s+(v-T[i])**2,0)/6)/C.k:T?99:0,v=e.v-.8*([0,1,3].reduce((t,i)=>t+((a.p[i]-pr.v[i])/pr.s[i])**2,0)+((a.p[4]-tl[0])/pr.s[4])**2+((a.p[5]-tl[1])/pr.s[5])**2)-1.5*Math.max(0,re-1.5)**2;if(v>qv){qv=v;q=a;qe=e;qr=re}}
  if(!q)return null;const C6=inv(q.N,NP);if(!C6)return null;const w={...q,pr,C:C6,e:qe,re:qr,h:q.p[2]-ground(q.p[0],q.p[1])};w.v=w.e.v;judge(w,M);w.L3=info(w.N,pr);
  const m=w.seen.reduce((a,b)=>[a[0]+b[0],a[1]+b[1]],[0,0]);w.share=m[0]?m[1]/m[0]:0;w.edges=m[1];w.dx=Math.hypot(q.p[0]-p0[0],q.p[1]-p0[1]);w.dy=Math.abs(wrap(q.p[3]-p0[3]));
  w.ok=!w.bad&&!!w.L3&&w.re<3&&(w.L||w.R)&&w.edges>=10&&w.share>.6&&w.dx<2.6*Math.max(s[0],.3)&&w.dy<2.6*Math.max(s[2],.4*D)&&w.v>8;return w}
/* I: greenness picture. C: {R,f,w,h}. T: roof tips and top from roof(). land: height of the ground. Returns the pose and how sure it is, or null */
function find(I,C,T,M,land,eye,opt={}){const a=find1(I,C,T,M,land,eye,opt);if(a&&a.ok&&Math.abs(a.h-eye)<.3||opt.eyes||opt.only)return a;const b=find1(I,C,T,M,land,eye,{...opt,eyes:[eye-.45,eye-.95]});return b&&b.ok&&b.v>(a?a.v:0)+(a&&a.ok?1:6)?b:a}
function find1(I,C,T,M,land,eye,opt){C.k=C.k||Math.max(1,C.f/457);const ground=(x,z)=>land(x,z)+M.dh(x,z),B=M.booth,ray=(x,y)=>{const a=(x-C.w/2)/C.f,b=-(y-C.h/2)/C.f,n=Math.hypot(a,b,1),R=C.R;return[(R[0]*a+R[1]*b-R[2])/n,(R[3]*a+R[4]*b-R[5])/n,(R[6]*a+R[7]*b-R[8])/n]},l=ray(...T.l),r=ray(...T.r),hz=d=>Math.atan2(d[0],-d[2]),aw=Math.abs(wrap(hz(r)-hz(l))),d0=B.r/Math.sin(aw/2),az=hz(l)+wrap(hz(r)-hz(l))/2,el=Math.asin((l[1]+r[1])/2);
  if(!(d0>12&&d0<105))return null;const u=M.dir,b0=[(B.x-M.o[0])*u[0]+(B.z-M.o[1])*u[1],(B.x-M.o[0])*u[2]+(B.z-M.o[1])*u[3]],t_=[...T.l,...T.r,...T.t],out=[];
  const pose=(s,o,ey)=>{const x=M.o[0]+u[0]*s+u[2]*o,z=M.o[1]+u[1]*s+u[3]*o,y=ground(x,z)+ey,dx=B.x-x,dz=B.z-z,d=Math.hypot(dx,dz);return[x,z,y,wrap(Math.atan2(dx,-dz)-az),cl(Math.atan2(B.e-y,d)-el,-1.6*D,1.6*D),0,0]};
  for(const ey of opt.eyes||[eye]){const best=[];for(let o=-7;o<=18;o+=.5)for(let k=-5;k<=5;k++){const d=d0*(1+k*.025),q=d*d-(o-b0[1])**2;if(q<60)continue;const p=pose(b0[0]-Math.sqrt(q),o,ey),e=score(C,I,M,p);best.push([e.v-.06*k*k,p])}
    best.sort((a,b)=>b[0]-a[0]);const top=[];for(const q of best){if(top.length>=(opt.tries||4))break;if(top.every(t=>Math.hypot(t[1][0]-q[1][0],t[1][1]-q[1][1])>1.6))top.push(q)}
    for(const t of top){const gy=ground(t[1][0],t[1][1]),tl=C.tl||[0,0,.9*D],pr={v:[0,0,gy+ey,0,tl[0],tl[1],0],s:[0,0,.16,0,tl[2],tl[2],C.sf||.015]};let q=refine(C,I,M,t[1],t_,pr,6);if(!q)continue;pr.v[2]=ground(q.p[0],q.p[1])+ey;q=refine(C,I,M,q.p,t_,pr,6);if(!q)continue;const e=score(C,I,M,q.p,true),h=q.p[2]-ground(q.p[0],q.p[1]),E=ends(M,q.p,view(C,q.p)),re=E?Math.sqrt(E.reduce((s,v,i)=>s+(v-t_[i])**2,0)/6)/C.k:9,tilt=((q.p[4]-tl[0])/(1.1*D))**2+((q.p[5]-tl[1])/(1.1*D))**2;out.push({...q,pr,e,h,re,v:e.v-2*tilt-1.5*Math.max(0,re-1.5)**2,from:t[0],eye:ey})}}
  if(!out.length)return null;out.sort((a,b)=>b.v-a.v);const w=out[0],alt=out.find(q=>Math.hypot(q.p[0]-w.p[0],q.p[1]-w.p[1])>1.2),C6=inv(w.N,NP);if(!C6)return null;
  w.second=alt?alt.v:0;w.C=C6;w.d0=d0;judge(w,M);w.L3=info(w.N,w.pr);
  w.ok=!w.bad&&!!w.L3&&w.v>w.second*1.25+3&&w.re<3&&Math.abs(w.p[4])<2*D&&Math.abs(w.p[5])<2*D&&(w.L||w.R)&&(w.P||w.L&&w.R)&&w.v>14;return w}
return{green,roof,prep,view,score,refine,find,near,at,ends,wrap}}
const Road=RoadLib();

/* Keeps the buildings fixed to the real scenery. No page code in here: grey picture + motion sensor in, camera pose out.
   Real points (leaves, stones, roof edges) are followed from picture to picture. Every few degrees or steps one picture is kept as a "view".
   All kept views, the distances of the points, the lens and the way walked are then worked out together (bundle adjustment),
   with the phone's turning sensor, accelerometer, gravity and the surveyed ground as further evidence.
   Frame T: y up (gravity), any heading, metres. Camera axes: x right, y up, z towards the viewer. */
const Track=(()=>{
const HF=5,PW=2*HF+1,PN=PW*PW,NL=3,D2R=Math.PI/180,NLG=13,LG0=-.03,LGS=.02;
const mul=(a,b,o)=>{for(let i=0;i<3;i++)for(let j=0;j<3;j++)o[i*3+j]=a[i*3]*b[j]+a[i*3+1]*b[3+j]+a[i*3+2]*b[6+j];return o};
const expm=(x,y,z,o)=>{const t2=x*x+y*y+z*z,t=Math.sqrt(t2),a=t<1e-7?1:Math.sin(t)/t,b=t<1e-7?.5:(1-Math.cos(t))/t2;o[0]=1-b*(y*y+z*z);o[1]=b*x*y-a*z;o[2]=b*x*z+a*y;o[3]=b*x*y+a*z;o[4]=1-b*(x*x+z*z);o[5]=b*y*z-a*x;o[6]=b*x*z-a*y;o[7]=b*y*z+a*x;o[8]=1-b*(x*x+y*y);return o};
const ortho=m=>{let n=Math.hypot(m[0],m[1],m[2]);m[0]/=n;m[1]/=n;m[2]/=n;let d=m[0]*m[3]+m[1]*m[4]+m[2]*m[5];m[3]-=d*m[0];m[4]-=d*m[1];m[5]-=d*m[2];n=Math.hypot(m[3],m[4],m[5]);m[3]/=n;m[4]/=n;m[5]/=n;m[6]=m[1]*m[5]-m[2]*m[4];m[7]=m[2]*m[3]-m[0]*m[5];m[8]=m[0]*m[4]-m[1]*m[3];return m};
const logm=m=>{const c=Math.min(1,Math.max(-1,(m[0]+m[4]+m[8]-1)/2)),a=Math.acos(c),k=a<1e-6?.5:a/(2*Math.sin(a));return[(m[7]-m[5])*k,(m[2]-m[6])*k,(m[3]-m[1])*k]};
const tr3=m=>[m[0],m[3],m[6],m[1],m[4],m[7],m[2],m[5],m[8]],M9=()=>new Float64Array(9),rot=(R,v)=>[R[0]*v[0]+R[1]*v[1]+R[2]*v[2],R[3]*v[0]+R[4]*v[1]+R[5]*v[2],R[6]*v[0]+R[7]*v[1]+R[8]*v[2]];
const turn=(R,x,y,z)=>{const E=expm(x,y,z,M9()),o=mul(E,R,M9());R.set(ortho(o));return R};
/* A x = b for a positive matrix (lower half of A is used and overwritten) */
function solve(A,n,b,x){for(let i=0;i<n;i++){const I=i*n;for(let j=0;j<=i;j++){const J=j*n;let s=A[I+j];for(let k=0;k<j;k++)s-=A[I+k]*A[J+k];if(i===j){if(!(s>1e-14))return false;A[I+i]=Math.sqrt(s)}else A[I+j]=s/A[J+j]}}
  for(let i=0;i<n;i++){let s=b[i];const I=i*n;for(let k=0;k<i;k++)s-=A[I+k]*x[k];x[i]=s/A[I+i]}for(let i=n-1;i>=0;i--){let s=x[i];for(let k=i+1;k<n;k++)s-=A[k*n+i]*x[k];x[i]=s/A[i*n+i]}return true}

class Tracker{
constructor(w,h,f,o={}){
  Object.assign(this,{w,h,f,f0:f,cx:(w-1)/2,cy:(h-1)/2,eye:1.55,arm:.4,sway:.04,sf:.03,sa:.15,tilt:.25,bore:.5,maxk:22,n:0,id:0,t:0,ok:false,inl:0,use:0,cover:0,lost:0,rsx:0,rsy:0,td:.03,ses:0,bas:0,cost:0,gb:0},o);
  this.arm0=this.arm;this.eye0=this.eye;this.fp=f;this.fk=false;this.fsd=this.sf;this.fan=0;this.B=M9();this.B[0]=this.B[4]=this.B[8]=1;this.C=M9();this.C[0]=this.C[4]=this.C[8]=1;this.R=M9();this.p=new Float64Array(3);this.v=new Float64Array(3);this.hold=new Float64Array(3);
  this.pts=[];this.kf=[];this.left=0;this.lv=[];for(let l=0;l<NL;l++)this.lv.push({w:w>>l,h:h>>l,d:new Float32Array((w>>l)*(h>>l))});
  this.cell=Math.max(16,Math.sqrt(w*h/95));this.gw=Math.ceil(w/this.cell);this.gh=Math.ceil(h/this.cell);this.occ=new Uint8Array(this.gw*this.gh);
  this.cal={xyL:new Float64Array(NLG),xxL:new Float64Array(NLG),yyL:0,nL:0,pa:0,Rl:null,tl:0,used:0,xx:0,xr:0,n:0,dx:0,dr:0}}
get map(){return this.pts}
/* ------------------------------------------------------------------ picture */
load(src,rgba){const a=this.lv[0].d,n=a.length;if(rgba)for(let i=0,j=0;i<n;i++,j+=4)a[i]=src[j]*.3+src[j+1]*.59+src[j+2]*.11;else for(let i=0;i<n;i++)a[i]=src[i];
  for(let l=1;l<NL;l++){const s=this.lv[l-1],d=this.lv[l];for(let y=0;y<d.h;y++){let k=y*2*s.w,q=k+s.w,o=y*d.w;for(let x=0;x<d.w;x++,k+=2,q+=2)d.d[o+x]=(s.d[k]+s.d[k+1]+s.d[q]+s.d[q+1])*.25}}}
/* direction of a picture place in camera axes, at the moment of the picture's middle line */
dir(u,v,f,wc){const x=(u-this.cx)/f,y=-(v-this.cy)/f,n=1/Math.sqrt(x*x+y*y+1);let a=x*n,b=y*n,c=-n;const t=this.rsx*(u/this.w-.5)+this.rsy*(v/this.h-.5);if(t&&wc){const A=a+t*(wc[1]*c-wc[2]*b),B=b+t*(wc[2]*a-wc[0]*c),Q=c+t*(wc[0]*b-wc[1]*a);a=A;b=B;c=Q}return[a,b,c]}
/* where a point falls in the picture for pose R,p. o: u v, y0 y1 y2 (camera axes), q (T axes) */
proj(m,R,p,o,W){const r=m.r,x=m.d[0]+r*(m.a[0]-p[0]),y=m.d[1]+r*(m.a[1]-p[1]),z=m.d[2]+r*(m.a[2]-p[2]);let a=R[0]*x+R[3]*y+R[6]*z,b=R[1]*x+R[4]*y+R[7]*z,c=R[2]*x+R[5]*y+R[8]*z;if(c>-.05)return false;
  if(W&&(this.rsx||this.rsy)){const u=this.cx-this.f*a/c,v=this.cy+this.f*b/c,t=this.rsx*(u/this.w-.5)+this.rsy*(v/this.h-.5),A=a-t*(W[1]*c-W[2]*b),B=b-t*(W[2]*a-W[0]*c),Q=c-t*(W[0]*b-W[1]*a);a=A;b=B;c=Q;if(c>-.05)return false}
  o[0]=this.cx-this.f*a/c;o[1]=this.cy+this.f*b/c;o[2]=a;o[3]=b;o[4]=c;o[5]=x;o[6]=y;o[7]=z;return true}
/* a point belongs to the view in which it was first seen */
host(m){const k=m.k,R=k.R,W=k.wc,w=m.W,d=this.dir(m.u0,m.v0,this.f,W),x=w?this.dir(m.u0+w[0],m.v0+w[2],this.f,W):this.dir(m.u0+1,m.v0,this.f,W),y=w?this.dir(m.u0+w[1],m.v0+w[3],this.f,W):this.dir(m.u0,m.v0+1,this.f,W),l=this.dir(m.u0,m.v0,this.f*1.01,W);m.d=rot(R,d);m.ex=rot(R,[x[0]-d[0],x[1]-d[1],x[2]-d[2]]);m.ey=rot(R,[y[0]-d[0],y[1]-d[1],y[2]-d[2]]);m.lf=rot(R,[(l[0]-d[0])*100,(l[1]-d[1])*100,(l[2]-d[2])*100]);m.a=k.p;const U=this.w<this.h?m.u0/this.w-.5:m.v0/this.h-.5;m.rf=W?rot(R,[U*(W[1]*d[2]-W[2]*d[1]),U*(W[2]*d[0]-W[0]*d[2]),U*(W[0]*d[1]-W[1]*d[0])]):[0,0,0]}
/* small picture around a point, kept in three sizes */
cut(m,u,v){const T=[];for(let l=0;l<NL;l++){const I=this.lv[l],k=1/(1<<l),x=(u+.5)*k-.5,y=(v+.5)*k-.5;if(x<HF+2||y<HF+2||x>I.w-HF-3||y>I.h-HF-3){T.push(null);continue}
    const t=new Float32Array(PN),gx=new Float32Array(PN),gy=new Float32Array(PN),xi=Math.floor(x),yi=Math.floor(y),fx=x-xi,fy=y-yi,d=I.d,w=I.w,g=q=>(d[q]*(1-fx)+d[q+1]*fx)*(1-fy)+(d[q+w]*(1-fx)+d[q+w+1]*fx)*fy;let s=0,a=0,b=0,c=0,n=0;
    for(let j=-HF;j<=HF;j++)for(let i=-HF;i<=HF;i++,n++){const q=(yi+j)*w+xi+i,e=g(q);t[n]=e;s+=e;const X=(g(q+1)-g(q-1))*.5,Y=(g(q+w)-g(q-w))*.5;gx[n]=X;gy[n]=Y;a+=X*X;b+=X*Y;c+=Y*Y}
    s/=PN;let e2=0;for(let i=0;i<PN;i++){t[i]-=s;e2+=t[i]*t[i]}const det=a*c-b*b;if(det<1e-3||e2<PN*4){T.push(null);continue}T.push({t,gx,gy,a:c/det,b:-b/det,c:a/det,e:Math.sqrt(e2)})}
  if(!T[0])return false;m.T=T;return true}
/* find the point in the picture near o. A: how its small picture is turned and stretched now. Returns likeness 0..1 */
align(T,l,o,A){const I=this.lv[l],d=I.d,w=I.w,k=1/(1<<l),B=this.buf||(this.buf=new Float32Array(PN)),mx=I.w-2,my=I.h-2;let x=(o[0]+.5)*k-.5,y=(o[1]+.5)*k-.5,cc=0;const A0=A[0],A1=A[1],A2=A[2],A3=A[3],rx=(Math.abs(A0)+Math.abs(A1))*HF+1,ry=(Math.abs(A2)+Math.abs(A3))*HF+1;
  for(let it=0;it<9;it++){if(!(x>=rx&&y>=ry&&x<=mx-rx&&y<=my-ry))return -1;let s=0,n=0;
    for(let j=-HF;j<=HF;j++){let px=x+A1*j-A0*HF,py=y+A3*j-A2*HF;for(let i=0;i<PW;i++,n++,px+=A0,py+=A2){const xi=px|0,yi=py|0,fx=px-xi,fy=py-yi,q=yi*w+xi,a=d[q],b=d[q+w],e=(a+(d[q+1]-a)*fx)*(1-fy)+(b+(d[q+w+1]-b)*fx)*fy;B[n]=e;s+=e}}
    s/=PN;let e2=0,et=0;const t=T.t;for(let i=0;i<PN;i++){const e=B[i]-s;B[i]=e;e2+=e*e;et+=e*t[i]}const eI=Math.sqrt(e2);if(eI<PN*.05)return -1;cc=et/(eI*T.e);const g=T.e/eI;let bx=0,by=0;const gx=T.gx,gy=T.gy;for(let i=0;i<PN;i++){const e=B[i]*g-t[i];bx+=gx[i]*e;by+=gy[i]*e}
    const dx=T.a*bx+T.b*by,dy=T.b*bx+T.c*by,ux=A0*dx+A1*dy,uy=A2*dx+A3*dy;x-=ux;y-=uy;if(ux*ux+uy*uy>36)return -1;if(ux*ux+uy*uy<.0009)break}
  o[0]=(x+.5)/k-.5;o[1]=(y+.5)/k-.5;return cc}
warp(m,R,p){const s=4,q=this._q||(this._q=new Float64Array(8)),k=this._k||(this._k={d:[0,0,0],a:null,r:0}),A=this._A||(this._A=new Float64Array(4));k.a=m.a;k.r=m.r;
  for(let e=0;e<2;e++){for(let i=0;i<3;i++)k.d[i]=m.d[i]+(e?m.ey[i]:m.ex[i])*s;if(!this.proj(k,R,p,q,null))return null;A[e]=q[0];A[e+2]=q[1]}for(let i=0;i<3;i++)k.d[i]=m.d[i];if(!this.proj(k,R,p,q,null))return null;A[0]=(A[0]-q[0])/s;A[2]=(A[2]-q[1])/s;A[1]=(A[1]-q[0])/s;A[3]=(A[3]-q[1])/s;const det=A[0]*A[3]-A[1]*A[2];return det>.4&&det<2.4?A:null}
/* look for one point. far: start from the coarse picture */
look(m,R,p,far){const A=this.warp(m,R,p);m.seen=false;if(!A)return false;const q=[m.u,m.v];let cc=-1,lo=2;
  for(let l=far?2:1;l>=0;l--){if(!m.T[l])continue;const k=[q[0],q[1]],c=this.align(m.T[l],l,k,A);if(c>(l?.6:.72)){q[0]=k[0];q[1]=k[1];cc=c;lo=l}else if(l===0&&cc>.86)break;else if(l===0)cc=-1}
  if(cc<.6||Math.hypot(q[0]-m.u,q[1]-m.v)>(far?26:14))return false;m.seen=true;m.cc=cc;m.mu=q[0];m.mv=q[1];m.sp=lo===0?.35+1.2*(1-cc):lo===1?1.1:2;return true}
/* ------------------------------------------------------------------ one camera picture.  sens(t): camera -> T by the motion sensor at time t (9 numbers, rows), t: seconds
   still: standing (steps are seen by the accelerometer)  speed: m/s if the picture is lost  ground(x,z): surveyed ground, 0 under the start  acc(t0,t1): {v,p} one- and twofold sum of the acceleration in sensor axes */
step(src,rgba,sens,t,{still=null,speed=0,ground=null,acc=null}={}){
  const tp=this.t,B0=this.B,Rs=mul(sens(t-this.td),B0,M9()),Rb=mul(sens(t-this.td-.034),B0,M9()),wc=logm(mul(tr3(Rb),Rs,M9())).map(v=>v/.034),om=Math.hypot(...wc),first=!this.n,dt=first?.033:Math.min(.25,Math.max(.005,t-tp));this.sens=sens;this.Rs=Rs;this.dt=dt;this.t=t;this.wc=wc;this.ground=ground;this.n++;this.load(src,rgba);
  if(!first&&this.gb)turn(this.C,0,this.gb*dt,0);const R=mul(this.C,Rs,this.R),p=this.p,f0=this.fw||[-R[2],-R[8]],f1=[-R[2],-R[8]],C=this.C;this.fw=f1;let sp,A=null;
  if(first){this.still0=!!still;if(still)for(let i=0;i<3;i++)this.hold[i]=p[i]-(i===1?0:f1[i>>1])*this.arm;this.im=null}
  else if(still){if(!this.still0){this.ses++;for(let i=0;i<3;i++)this.hold[i]=p[i]-(i===1?0:f0[i>>1])*this.arm}const e=Math.exp(-dt/.7);for(let i=0;i<3;i++){const g=i===1?0:1;p[i]=this.hold[i]+g*f1[i>>1]*this.arm+e*(p[i]-this.hold[i]-g*f0[i>>1]*this.arm);this.v[i]=0}}
  else{A=acc?acc(tp-this.td,t-this.td):null;if(this.still0&&this.vi&&acc)this.v.set(this.vi);if(this.still0)for(const k of this.kf)if(k.still&&k.t>t-.8){k.still=false;k.v.set(this.vi||[0,0,0])}if(!this.ok&&speed>0){const n=Math.hypot(f1[0],f1[1])||1;this.v[0]+=(f1[0]/n*speed-this.v[0])*.2;this.v[2]+=(f1[1]/n*speed-this.v[2])*.2;this.v[1]*=.8}
    for(let i=0;i<3;i++){p[i]+=this.v[i]*dt+(A?C[i*3]*A.p[0]+C[i*3+1]*A.p[1]+C[i*3+2]*A.p[2]:0);if(A)this.v[i]+=C[i*3]*A.v[0]+C[i*3+1]*A.v[1]+C[i*3+2]*A.v[2]}}
  this.still0=!!still;
  // sum of the acceleration since the last kept view (sensor axes)
  if(!first){const B=A||(acc?acc(tp-this.td,t-this.td):null),I=this.im||(this.im={v:[0,0,0],p:[0,0,0],T:0,ok:true,mv:false});for(const Q of[I,this.jm]){if(!Q)continue;if(!B)Q.ok=false;else for(let i=0;i<3;i++){Q.p[i]+=Q.v[i]*dt+B.p[i];Q.v[i]+=B.v[i]}Q.T+=dt;if(!still)Q.mv=true}const w=this.vi||(this.vi=[0,0,0]),e=Math.exp(-dt/1.2);for(let i=0;i<3;i++)w[i]=w[i]*e+(B?C[i*3]*B.v[0]+C[i*3+1]*B.v[1]+C[i*3+2]*B.v[2]:0)}
  this.fa=(this.fa||0)+(this.lost||om>1.2?0:om*dt);const ob=this.match(R,p,om);let ok=false;const pp=Float64Array.from(p);if(ob.length>=6)ok=this.pose(ob,R,p,om,still,!!A);
  if(ok&&!still){const k=A?.12:.35;for(let i=0;i<3;i++)this.v[i]+=Math.max(-1.5,Math.min(1.5,(p[i]-pp[i])/dt))*k}
  this.ruler(ok,p,A,still);
  if(ok&&still)for(let i=0;i<3;i++)this.hold[i]+=(p[i]-(i===1?0:f1[i>>1])*this.arm-this.hold[i])*.01;
  this.lost=ok?0:this.lost+1;if(ok)this.ok=true;else if(this.lost>12){this.ok=false;this.inl=0}
  if(ok)this.learn(ob,om);else this.cal.Rl=null;this.keep(ob,R,p,ok,om,!!still);if(!this.im)this.jm=null;else if(still&&ok&&(!this.jm||this.jm.T>.8)){if(this.jm)this.im=this.jm;const k=this.kf[this.kf.length-1];this.jm={v:[0,0,0],p:[0,0,0],T:0,ok:true,mv:this.im.mv,o:[p[0]-k.p[0],p[1]-k.p[1],p[2]-k.p[2]]}}if(this.left>0&&this.kf.length>1){this.left--;this.bundle()}
  return ok}
ruler(ok,p,A,still){const q=this.rl||(this.rl={h:[],P:[0,0,0],V:[0,0,0],vv:0,va:0,aa:0,n:0}),C=this.C,dt=this.dt;if(!ok||!A||still){q.h.length=0;return}const a=rot(C,A.p),b=rot(C,A.v);for(let i=0;i<3;i++){q.P[i]+=q.V[i]*dt+a[i];q.V[i]+=b[i]}q.h.push({t:this.t,p:[p[0],p[1],p[2]],P:[...q.P]});
  while(q.h.length>2&&q.h[q.h.length-1].t-q.h[1].t>.26)q.h.shift();const n=q.h.length,z=q.h[n-1],y=q.h[0];if(n<5||z.t-y.t<.2)return;const x=q.h[n>>1],h1=x.t-y.t,h2=z.t-x.t,k=.5*(h1+h2);let vv=0,va=0,aa=0;for(let i=0;i<3;i++){const u=((z.p[i]-x.p[i])/h2-(x.p[i]-y.p[i])/h1)*k,w=((z.P[i]-x.P[i])/h2-(x.P[i]-y.P[i])/h1)*k;vv+=u*u;va+=u*w;aa+=w*w}
  const f=Math.exp(-dt/15);q.vv=q.vv*f+vv;q.va=q.va*f+va;q.aa=q.aa*f+aa;const c=q.va/Math.sqrt(q.vv*q.aa+1e-12);this.rho=c;if(++q.n%10===0&&q.aa>.012&&c>.75){const s=Math.max(.6,Math.min(1.7,Math.sqrt(q.aa/q.vv))),e=Math.min(1,q.aa/.06)*.5;this.scale(Math.pow(s,e))}}
scale(s){const k0=this.kf.find(k=>k.o>=0),c=[this.p[0],this.p[1],this.p[2]],g=x=>{for(let i=0;i<3;i++)x[i]=c[i]+(x[i]-c[i])*s};if(k0){const j=this.sj||(this.sj=[0,0]);j[0]+=(s-1)*(c[0]-k0.p[0]);j[1]+=(s-1)*(c[2]-k0.p[2])}this.sc=(this.sc||1)*s;for(const k of[...this.kf,{im:this.im},{im:this.jm}])if(k.im&&k.im.o)for(let i=0;i<3;i++)k.im.o[i]*=s;for(const k of this.kf){g(k.p);if(k.ed)for(let i=0;i<3;i++)k.ed.d[i]*=s;for(let i=0;i<3;i++)k.v[i]*=s}for(const m of this.pts){m.r/=s;m.q/=s*s}g(this.hold);if(this.hs)for(const h of this.hs.values())g(h);for(let i=0;i<3;i++)this.v[i]*=s;this.eye*=s;const q=this.rl;for(const e of q.h)g(e.p);q.vv*=s*s;q.va*=s;this.last=Infinity;this.sv=null}
match(R,p,om){const o=new Float64Array(8),W=this.w,H=this.h,g=7,ob=[],occ=this.occ,ce=this.cell,far=om>.7||this.lost>0||this.n<4,a=[],b=[];occ.fill(0);
  for(const m of this.pts){m.seen=false;const d=m.on;m.on=false;if(!this.proj(m,R,p,o,this.wc)||o[0]<g||o[1]<g||o[0]>W-1-g||o[1]>H-1-g)continue;m.u=o[0];m.v=o[1];(d&&!m.miss?a:b).push(m)}
  // points followed already come first, then those that come back into the picture (the most often seen ones first)
  b.sort((x,y)=>y.ob.length-x.ob.length||y.id-x.id);let use=0,tries=0;for(const L of[a,b])for(const m of L){const q=(m.v/ce|0)*this.gw+(m.u/ce|0);if(occ[q]>=(L===a?2:1)||L===b&&++tries>50)continue;m.on=true;use++;if(this.look(m,R,p,far||m.miss>0||L===b)){ob.push(m);occ[q]++;m.miss=0}else{m.miss++;if(++m.bad>12&&m.bad>m.hit)m.dead=true}}
  this.use=use;return ob}
/* how the picture place of a point changes: J[0..5] with turning, J[6],J[7] with its nearness; mx with moving */
jac(m,R,p,o,J){const f=this.f,z=-o[4],a0=f/z,a2=a0*o[2]/z,b1=-a0,b2=-a0*o[3]/z,ux=R[0]*a0+R[2]*a2,uy=R[3]*a0+R[5]*a2,uz=R[6]*a0+R[8]*a2,vx=R[1]*b1+R[2]*b2,vy=R[4]*b1+R[5]*b2,vz=R[7]*b1+R[8]*b2,qx=o[5],qy=o[6],qz=o[7],k=this.mx||(this.mx=new Float64Array(6));k[0]=ux;k[1]=uy;k[2]=uz;k[3]=vx;k[4]=vy;k[5]=vz;
  J[0]=uy*qz-uz*qy;J[1]=uz*qx-ux*qz;J[2]=ux*qy-uy*qx;J[3]=vy*qz-vz*qy;J[4]=vz*qx-vx*qz;J[5]=vx*qy-vy*qx;const x=m.a[0]-p[0],y=m.a[1]-p[1],w=m.a[2]-p[2];J[6]=ux*x+uy*y+uz*w;J[7]=vx*x+vy*y+vz*w}
/* pose of this picture from the known points; people, trucks and moving branches lose their weight */
pose(ob,R,p,om,still,acc){const N=new Float64Array(36),b=new Float64Array(6),x=new Float64Array(6),Rp=Float64Array.from(R),pp=Float64Array.from(p),o=new Float64Array(8),J=new Float64Array(8),dt=this.dt,L=this.lost;
  const sr=this.kf.length?(.03*D2R+om*.006)*(1+L):1e-5,sp=still?.012*(1+L):(acc?.02:.05)*(1+L),py=this.ground&&!still?.1:9,wr=1/sr/sr,wp=1/sp/sp,md=a=>{const s=Float64Array.from(a).sort();return s[s.length>>1]},mu=md(ob.map(m=>m.mu-m.u)),mv=md(ob.map(m=>m.mv-m.v));for(const m of ob)m.wt=1/(1+((m.mu-m.u-mu)**2+(m.mv-m.v-mv)**2)/9);let n=0;
  for(let it=0;it<6;it++){N.fill(0);const e=logm(mul(Rp,tr3(R),M9()));for(let i=0;i<3;i++){N[i*7]=wr;b[i]=wr*e[i];N[(i+3)*7]=wp;b[i+3]=wp*(pp[i]-p[i])}n=0;
    for(const m of ob){if(!this.proj(m,R,p,o,this.wc)){m.wt=0;m.mh=99;continue}this.jac(m,R,p,o,J);const j3=J[6],k3=J[7],s0=m.sp*m.sp,s11=s0+j3*j3*m.q,s12=j3*k3*m.q,s22=s0+k3*k3*m.q,D=s11*s22-s12*s12,w11=s22/D,w12=-s12/D,w22=s11/D,ru=m.mu-o[0],rv=m.mv-o[1],mh=ru*ru*w11+2*ru*rv*w12+rv*rv*w22;if(it)m.wt=1/(1+mh/6)**2;m.mh=mh;m.ru=ru;m.rv=rv;if(mh<9)n++;const w=m.wt;if(w<.003)continue;
      const k=this.mx,g=[J[0],J[1],J[2],-m.r*k[0],-m.r*k[1],-m.r*k[2]],h=[J[3],J[4],J[5],-m.r*k[3],-m.r*k[4],-m.r*k[5]],e1=w*(w11*ru+w12*rv),e2=w*(w12*ru+w22*rv);for(let i=0;i<6;i++){const p1=w*(g[i]*w11+h[i]*w12),p2=w*(g[i]*w12+h[i]*w22);b[i]+=g[i]*e1+h[i]*e2;for(let j=0;j<=i;j++)N[i*6+j]+=p1*g[j]+p2*h[j]}}
    if(!solve(N,6,b,x))return false;turn(R,x[0],x[1],x[2]);for(let i=0;i<3;i++)p[i]+=x[i+3];if(it>1&&Math.hypot(x[0],x[1],x[2])*this.f<.02)break}
  this.inl=n;const e=logm(mul(R,tr3(Rp),M9()));if(n<6||n<ob.length*.35||Math.hypot(...e)>(3+om*4)*D2R){R.set(Rp);p.set(pp);return false}
  // the slow drift of the sensor follows, quick timing errors do not
  this.nj=e;const g=Math.min(.3,.1+om*.0)*Math.min(1,n/25);turn(this.C,e[0]*g,e[1]*g,e[2]*g);return true}
/* ------------------------------------------------------------------ views that are kept */
keep(ob,R,p,ok,om,still){const K=this.kf,occ=this.occ,ce=this.cell;let c=0;occ.fill(0);if(ok)for(const m of ob){if(m.mh<9){m.hit++;m.bad*=.9;const q=(m.mv/ce|0)*this.gw+(m.mu/ce|0);if(!occ[q])c++;occ[q]++}else if(++m.bad>8&&m.bad>m.hit*.5)m.dead=true}this.cover=c/occ.length;
  let need=!K.length;if(!need){let a=9,d=9;for(const k of K){if(k.ses!==this.ses&&still)continue;const x=Math.acos(Math.min(1,k.R[2]*R[2]+k.R[5]*R[5]+k.R[8]*R[8])),y=Math.hypot(k.p[0]-p[0],k.p[1]-p[1],k.p[2]-p[2]),s=x/.17+y/this.gap(still);if(s<a){a=s}}this.near=a;const dt=this.t-K[K.length-1].t;need=ok&&(a>1&&om<.45||a>1.8)&&dt>.1||ok&&still&&!K[K.length-1].still&&dt>.1||ok&&this.inl<14&&dt>.4&&a>.35||!ok&&this.lost>5&&dt>.8&&om<.5||!ok&&(this.use<8&&this.lost>1||ob.length<8&&this.lost>2)&&dt>.1&&om<2.6||ok&&!still&&dt>1.2}
  if(!need)return;const k={t:this.t,R:Float64Array.from(R),p:Float64Array.from(p),v:Float64Array.from(this.v),Rs:Float64Array.from(this.Rs),wc:this.wc,om,still,ses:this.ses,ob:[],im:this.im,own:[]};this.im=null;K.push(k);
  if(ok)for(const m of ob)if(m.mh<16){const q={m,k,u:m.mu,v:m.mv,s:m.sp,w:1};m.ob.push(q);k.ob.push(q)}
  this.find(k);this.thin(still);this.left=8;this.lam=1e-4;this.last=Infinity;this.sv=null}
gap(still){return still?.35:Math.max(.3,Math.min(1.5,.12*(this.mid||4)))}
/* not more views than needed: drop those that show the same as their neighbours, or the oldest ones behind us */
thin(still){const K=this.kf;while(K.length>this.maxk+6){let b=-1,bs=1e9;const V=K.map(k=>{const s=new Set();for(const m of k.own)if(!m.dead)s.add(m);for(const q of k.ob)if(!q.m.dead&&q.w>.2)s.add(q.m);return s}),sh=(a,b)=>{let c=0;for(const m of V[a])if(V[b].has(m))c++;return c};for(let i=0;i<K.length-3;i++){const k=K[i];let s=9;for(const q of K){if(q===k)continue;const x=Math.acos(Math.min(1,k.R[2]*q.R[2]+k.R[5]*q.R[5]+k.R[8]*q.R[8])),y=Math.hypot(k.p[0]-q.p[0],k.p[1]-q.p[1],k.p[2]-q.p[2]);s=Math.min(s,x/.17+y/this.gap(still))}const far=Math.hypot(k.p[0]-this.p[0],k.p[2]-this.p[2]);s=Math.min(s,3)/(1+far*.4)*(i===0&&k.ses===this.ses?3:1);if(i){const d=sh(i-1,i+1),c=Math.min(sh(i-1,i),sh(i,i+1),14);if(c>d)s*=1+3*(c-d)/14}if(s<bs){bs=s;b=i}}this.drop(b)}
  this.pts=this.pts.filter(m=>!m.dead)}
drop(i){const K=this.kf,k=K[i],n=K[i+1];if(n){if(k.im&&n.im){const a=k.im,b=n.im,h=K[i-1];if((b.o||k.still)&&h)n.im={v:b.v,p:b.p,T:b.T,ok:b.ok,mv:a.mv||b.mv,o:[0,1,2].map(j=>k.p[j]-h.p[j]+(b.o?b.o[j]:0))};else n.im={v:[0,1,2].map(j=>a.v[j]+b.v[j]),p:[0,1,2].map(j=>a.p[j]+a.v[j]*b.T+b.p[j]),T:a.T+b.T,ok:a.ok&&b.ok,mv:a.mv||b.mv,o:a.o}}else n.im=null;const g=K[i-1];if(g){const D=[0,1,2].map(j=>n.p[j]-g.p[j]);n.ed={d:rot(tr3(g.R),D),n:(k.ed?k.ed.n:1)+(n.ed?n.ed.n:1)}}else n.ed=null}K.splice(i,1);for(const q of k.ob){const j=q.m.ob.indexOf(q);if(j>=0)q.m.ob.splice(j,1)}for(const m of k.own)if(!m.dead&&!this.give(m))m.dead=true;for(const q of K)q.ob=q.ob.filter(e=>!e.m.dead)}
give(m){if(m.ob.length<2)return false;let b=null;for(const q of m.ob)if(q.w>.3){b=q;break}if(!b)return false;const n=b.k,A=this.warp(m,n.R,n.p);if(!A)return false;const X=[0,1,2].map(i=>m.a[i]+m.d[i]/m.r-n.p[i]),d=Math.hypot(X[0],X[1],X[2]);if(!(d>.3))return false;
  const r=1/d,q=m.q*(r/m.r)**4;m.W=[A[0],A[1],A[2],A[3]];m.k=n;m.u0=b.u;m.v0=b.v;m.ob.splice(m.ob.indexOf(b),1);const j=n.ob.indexOf(b);if(j>=0)n.ob.splice(j,1);n.own.push(m);this.host(m);this.depth(m,n.p);m.r=r;m.q=q;return true}
find(k){const I=this.lv[1],w=I.w,h=I.h,d=I.d,c=this.cell/2,occ=this.occ,n=w*h,a=this.g1||(this.g1=new Float32Array(n)),b=this.g2||(this.g2=new Float32Array(n)),e=this.g3||(this.g3=new Float32Array(n));
  for(let y=1;y<h-1;y++)for(let x=1,i=y*w+1;x<w-1;x++,i++){const X=d[i+1]-d[i-1],Y=d[i+w]-d[i-w];a[i]=X*X;b[i]=X*Y;e[i]=Y*Y}
  const box=(q,i)=>{let s=0;for(let j=-2;j<=2;j++){const k=i+j*w;s+=q[k-2]+q[k-1]+q[k]+q[k+1]+q[k+2]}return s};
  for(let gy=0;gy<this.gh;gy++)for(let gx=0;gx<this.gw;gx++){if(occ[gy*this.gw+gx])continue;let best=0,bi=0;const x0=Math.max(8,gx*c|0),x1=Math.min(w-9,(gx+1)*c|0),y0=Math.max(8,gy*c|0),y1=Math.min(h-9,(gy+1)*c|0);
    for(let y=y0;y<y1;y++)for(let x=x0+(y&1);x<x1;x+=2){const i=y*w+x,A=box(a,i),E=box(e,i);if(A+E<best*2)continue;const B=box(b,i),s=(A+E-Math.sqrt((A-E)**2+4*B*B))/2;if(s>best){best=s;bi=i}}if(best<1200)continue;const u=(bi%w)*2+.5,v=(bi/w|0)*2+.5,m={id:this.id++,k,u0:u,v0:v,u,v,mu:u,mv:v,hit:0,miss:0,bad:0,on:true,seen:false,ob:[],r:.05,q:.0064};
    if(!this.cut(m,u,v))continue;this.host(m);this.depth(m,k.p);this.pts.push(m);k.own.push(m)}}
/* first guess of the distance: where the view line meets the ground. Nothing can be behind the ground, but grass, bushes and trees stand in front of it */
depth(m,p){const y=m.d[1];let far=1e9;const g=this.ground,e=this.eye;if(!g){if(y<-.012)far=(p[1]+e)/-y}else for(let s=2,l=0;s<140;s+=Math.max(1,s*.12)){const G=x=>g(p[0]+m.d[0]*x,p[2]+m.d[2]*x)-e;if(p[1]+y*s<G(s)){let a=l,b=s;for(let k=0;k<6;k++){const c=(a+b)/2;p[1]+y*c<G(c)?b=c:a=c}far=b;break}l=s}
  m.far=far<80?far/(e/this.eye0):0;if(far<7){m.r=1.12/far;m.q=(.2/far)**2}else if(far<25){m.r=1.5/far;m.q=(.5/far)**2}else if(far<80){m.r=2/far;m.q=(1.8/far)**2}else{m.r=.04;m.q=.06**2}}
/* ------------------------------------------------------------------ all kept views and points together (one Gauss-Newton step) */
bundle(chk){const K=this.kf,nk=K.length,cur=K[nk-1],o=new Float64Array(8),J=new Float64Array(8);let n=0,fr=0;
  for(let i=nk-1;i>=0;i--){const k=K[i];k.i=i;k.o=-1;if(fr<this.maxk&&(fr<10||k.ses===cur.ses)){k.o=n;n+=k.still?6:9;fr++}}
  const ses=new Map();for(const k of K)if(k.o>=0&&k.still&&!ses.has(k.ses)){ses.set(k.ses,n);n+=3}const LF=n++,AR=n++,EY=n++,RS=n++,TD=n++,GB=n++,BR=n,UP=n+3,port=this.w<this.h;n+=5;
  if(!this.H||this.H.length<n*n){this.H=new Float64Array((n+40)**2);this.bb=new Float64Array(n+40);this.xx=new Float64Array(n+40);this.wv=new Float64Array(n+40)}const H=this.H,b=this.bb,x=this.xx,W=this.wv;H.fill(0,0,n*n);b.fill(0);let cost=0;
  // e = J d ; adds weight*(J'J) and weight*(J'e)
  const add=(id,j,e,w)=>{cost+=w*e*e;for(let a=0;a<id.length;a++){const i=id[a];if(i<0||!j[a])continue;b[i]+=w*j[a]*e;for(let c=0;c<=a;c++){const l=id[c];if(l<0)continue;const v=w*j[a]*j[c];if(i>=l)H[i*n+l]+=v;else H[l*n+i]+=v}}};
  // pictures
  const T=[],ty=[];let link=false;const P=this.pts;
  for(const m of P){if(m.dead||!m.ob.length)continue;const a=m.k,oa=a.o;let any=oa>=0;if(!any)for(const q of m.ob)if(q.k.o>=0){any=true;break}if(!any)continue;let hr=0,br=0;T.length=0;const D=m.d,lf=m.lf;const tou=(i,c)=>{if(T.indexOf(i)<0){T.push(i);ty.push(c);for(let z=0;z<c;z++)W[i+z]=0}};ty.length=0;tou(LF,1);tou(RS,1);const rf=m.rf;if(oa>=0)tou(oa,6);
    for(const q of m.ob){const k=q.k,ok=k.o;if(ok<0&&oa<0)continue;if(!this.proj(m,k.R,k.p,o,k.wc)){q.w=0;continue}this.jac(m,k.R,k.p,o,J);const mx=this.mx,ru=q.u-o[0],rv=q.v-o[1],s2=1/(q.s*q.s),c2=(ru*ru+rv*rv)*s2,w=s2/(1+c2/5)**2;cost+=5*Math.log(1+c2/5)*1;q.w=w/s2;q.c=c2;if(ok<0||oa<0)link=true;if(ok>=0)tou(ok,6);const wq=k.wc,X_=(o[0]-this.cx)/this.f,Y_=-(o[1]-this.cy)/this.f,U=port?o[0]/this.w-.5:o[1]/this.h-.5,su=((1+X_*X_)*wq[1]-X_*Y_*wq[0]+Y_*wq[2])*this.f*U,sv=((1+Y_*Y_)*wq[0]-X_*Y_*wq[1]+X_*wq[2])*this.f*U;
      for(let e=0;e<2;e++){const h=e*3,X=mx[h],Y=mx[h+1],Z=mx[h+2],z=e?rv:ru,r=m.r,jr=J[6+e],jl=(e?o[1]-this.cy:o[0]-this.cx)+X*lf[0]+Y*lf[1]+Z*lf[2],js=(e?sv:su)+X*rf[0]+Y*rf[1]+Z*rf[2],jj=this._j||(this._j=new Float64Array(12)),wr=w*jr;
        if(ok>=0){jj[0]=J[h];jj[1]=J[h+1];jj[2]=J[h+2];jj[3]=-r*X;jj[4]=-r*Y;jj[5]=-r*Z}if(oa>=0){jj[6]=D[1]*Z-D[2]*Y;jj[7]=D[2]*X-D[0]*Z;jj[8]=D[0]*Y-D[1]*X;jj[9]=r*X;jj[10]=r*Y;jj[11]=r*Z}
        hr+=wr*jr;br+=wr*z;W[LF]+=wr*jl;b[LF]+=w*jl*z;H[LF*n+LF]+=w*jl*jl;W[RS]+=wr*js;b[RS]+=w*js*z;H[RS*n+RS]+=w*js*js;H[RS*n+LF]+=w*js*jl;
        if(ok>=0)for(let i=0;i<6;i++){const v=w*jj[i],I=ok+i;b[I]+=v*z;W[I]+=v*jr;H[LF*n+I]+=v*jl;H[RS*n+I]+=v*js;for(let l=0;l<=i;l++)H[I*n+ok+l]+=v*jj[l]}
        if(oa>=0)for(let i=0;i<6;i++){const v=w*jj[6+i],I=oa+i;b[I]+=v*z;W[I]+=v*jr;H[LF*n+I]+=v*jl;H[RS*n+I]+=v*js;for(let l=0;l<=i;l++)H[I*n+oa+l]+=v*jj[6+l]}
        if(ok>=0&&oa>=0)for(let i=0;i<6;i++){const v=w*jj[i];for(let l=0;l<6;l++){const I=ok+i,L=oa+l;if(I>L)H[I*n+L]+=v*jj[6+l];else H[L*n+I]+=v*jj[6+l]}}}}
    // what we know about its distance
    if(m.far){const F=m.far*this.eye/this.eye0,y=m.r*F,e=1.06-y,s=e<0?(F<7?.45:F<25?1.2:3):.1,w=e<0?Math.max(1/s/s,100/(1+(e/.15)**2)**2):1/s/s;tou(EY,1);cost+=w*e*e;hr+=w*F*F;br+=w*F*e;W[EY]+=w*F*y;H[EY*n+EY]+=w*y*y;b[EY]+=w*y*e}else{const w=1/.08**2,e=.03-m.r;hr+=w;br+=w*e;cost+=w*e*e}
    hr*=1+this.lam;m.hr=hr;m.br=br;const ih=1/hr;let c=m.wl;if(!c||c.length<T.length*6+2)c=m.wl=new Float64Array(T.length*6+12);m.tl=T.length;const id=m.ti&&m.ti.length>=T.length?m.ti:(m.ti=new Int32Array(T.length+3)),nn=m.tn&&m.tn.length>=T.length?m.tn:(m.tn=new Int32Array(T.length+3));for(let i=0,z=0;i<T.length;i++){id[i]=T[i];nn[i]=ty[i];for(let l=0;l<ty[i];l++)c[z++]=W[T[i]+l]}
    for(let i=0;i<T.length;i++)for(let l=0;l<ty[i];l++){const I=T[i]+l,v=W[I]*ih;if(!v)continue;b[I]-=v*br;const In=I*n;for(let j=0;j<T.length;j++){const o2=T[j];if(o2>I)continue;const e=Math.min(ty[j]-1,I-o2);for(let z=0;z<=e;z++)H[In+o2+z]-=v*W[o2+z]}}}
  // turning sensor, gravity, place
  const E=M9(),F=M9();let calm=null;for(let i=0;i<nk;i++){const k=K[i],a=k.o;const g=i?K[i-1]:null,ga=g?g.o:-1;mul(k.R,tr3(k.Rs),E);{const c=logm(E),wt=1/(this.tilt*D2R)**2/Math.max(4,nk),Q=k.R;add([a,UP,BR,BR+1,BR+2],[1,-1,-Q[0],-Q[1],-Q[2]],-c[0],wt);add([a<0?-1:a+2,UP+1,BR,BR+1,BR+2],[1,-1,-Q[6],-Q[7],-Q[8]],-c[2],wt)}{const h=calm;if(k.om<.15){calm=k;const ha=h?h.o:-1;if(h&&h!==g&&(a>=0||ha>=0)){const dt=k.t-h.t,H_=mul(h.R,tr3(h.Rs),M9()),e=logm(mul(H_,tr3(E),M9())),an=Math.acos(Math.max(-1,Math.min(1,k.R[2]*h.R[2]+k.R[5]*h.R[5]+k.R[8]*h.R[8]))),s2=(.035*D2R)**2*2+(.012*D2R)**2*dt+(.02*D2R/60*dt)**2+(k.om*k.om+h.om*h.om)*.008**2+(.003*an)**2,w=1/s2,wk=rot(k.R,k.wc),wg=rot(h.R,h.wc);for(let c=0;c<3;c++){const q=c*3;add([a<0?-1:a+c,ha<0?-1:ha+c,TD,c===1?GB:-1,BR,BR+1,BR+2],[1,-1,wk[c]-wg[c],-dt,h.R[q]-k.R[q],h.R[q+1]-k.R[q+1],h.R[q+2]-k.R[q+2]],e[c]+(c===1?this.gb*dt:0),w)}}}}if(a<0&&ga<0)continue;
    if(g){const dt=Math.max(.05,k.t-g.t),e=logm(mul(mul(g.R,tr3(g.Rs),F),tr3(E),M9())),s2=(.035*D2R)**2*2+(.012*D2R)**2*dt+(.02*D2R/60*dt)**2+((k.om+g.om)*.0015)**2,w=1/s2,wk=rot(k.R,k.wc),wg=rot(g.R,g.wc);for(let c=0;c<3;c++){const q=c*3;add([a<0?-1:a+c,ga<0?-1:ga+c,TD,c===1?GB:-1,BR,BR+1,BR+2],[1,-1,wk[c]-wg[c],-dt,g.R[q]-k.R[q],g.R[q+1]-k.R[q+1],g.R[q+2]-k.R[q+2]],e[c]+(c===1?this.gb*dt:0),w)}
      const I=k.im,mv=!k.still||!g.still||I&&I.mv;if(mv){const z=I&&I.o,vk=k.still?null:k.v,vg=g.still||z?null:g.v,T_=I?I.T:dt,u=I&&I.ok,Cg=F,dP=u?rot(Cg,I.p):[0,0,0],dV=u?rot(Cg,I.v):[0,0,0],sp=u?this.sa*T_*T_*.5+(z?.03:.004):1.2*T_,sv=u?this.sa*T_+.015:.8;
        for(let c=0;c<3;c++){add([a<0?-1:a+3+c,ga<0?-1:ga+3+c,vg&&ga>=0?ga+6+c:-1],[1,-1,-T_],g.p[c]+(z?z[c]:0)+(vg?vg[c]:0)*T_+dP[c]-k.p[c],1/sp/sp);add([vk&&a>=0?a+6+c:-1,vg&&ga>=0?ga+6+c:-1],[1,-1],(vg?vg[c]:0)+dV[c]-(vk?vk[c]:0),1/sv/sv)}}}
    if(g&&k.ed){const D=rot(g.R,k.ed.d),s=.02*Math.sqrt(k.ed.n)+.05*Math.hypot(D[0],D[1],D[2]),w=1/s/s;for(let c=0;c<3;c++){const u=(c+1)%3,v=(c+2)%3;add([a<0?-1:a+3+c,ga<0?-1:ga+3+c,ga<0?-1:ga+u,ga<0?-1:ga+v],[1,-1,-D[v],D[u]],D[c]-k.p[c]+g.p[c],w)}}
    if(a<0)continue;
    if(k.still){const h=ses.get(k.ses),q=this.hs||(this.hs=new Map());let hh=q.get(k.ses);if(!hh){hh=[k.p[0]+k.R[2]*this.arm,k.p[1],k.p[2]+k.R[8]*this.arm];q.set(k.ses,hh)}const w=1/this.sway**2,fw=[-k.R[2],0,-k.R[8]];for(let c=0;c<3;c++)add([a+3+c,h+c,AR],[1,-1,-fw[c]],hh[c]+fw[c]*this.arm-k.p[c],w)}
    if(this.ground){const g=this.ground,X=k.p[0],Z=k.p[2],y=g(X,Z),gx=g(X+.5,Z)-g(X-.5,Z),gz=g(X,Z+.5)-g(X,Z-.5);add([a+3,a+4,a+5],[-gx,1,-gz],y-k.p[1],1/.12**2/Math.max(1,fr/6))}}
  {let c=1;for(let i=0;i<nk;i++)if(K[i].o>=0)for(let j=0;j<i;j++)if(K[j].o>=0){const A=K[i].R,B=K[j].R;c=Math.min(c,A[2]*B[2]+A[5]*B[5]+A[8]*B[8])}{const L=[];for(const m of P){if(m.dead||m.ob.length<2)continue;let a=null,b=1;for(const q of m.ob){if(q.k.o<0||!(q.w>.2))continue;const R=q.k.R;if(!a){a=R;continue}b=Math.min(b,R[2]*a[2]+R[5]*a[5]+R[8]*a[8])}if(b<.9995)L.push(b)}L.sort((x,y)=>x-y);this.fan0=Math.acos(Math.max(-1,Math.min(1,c)))/D2R;this.fan=L.length>11?Math.min(this.fan0,1.35*Math.acos(Math.max(-1,Math.min(1,L[11])))/D2R):0}}
  const sF=this.fk?Math.max(.006,Math.min(.012,this.fsd)):this.sf*Math.min(1,Math.max(.12,(this.fan-6)/20));add([LF],[1],-Math.log(this.f/this.fp),1/sF**2);add([AR],[1],this.arm0-this.arm,1/.08**2);add([EY],[1],-Math.log(this.eye/(this.ep||this.eye0)),1/(this.es||.035)**2);const rk=port?'rsx':'rsy';add([RS],[1],(this.rs0||0)-this[rk],1/.012**2);add([TD],[1],0,1/.004**2);add([GB],[1],-this.gb,1/(.02*D2R)**2);{const c=logm(this.B),w=1/(this.bore*D2R)**2;for(let i=0;i<3;i++)add([BR+i],[1],-c[i],w);if(this.bz){const z=this.bz;add([BR],[1],z[0]-c[0],z[2]);add([BR+2],[1],z[1]-c[2],z[3])}add([UP],[1],0,1/D2R**2);add([UP+1],[1],0,1/D2R**2)}
  // the frame itself has to stay where it is
  {let k=null;for(const q of K)if(q.o>=0){k=q;break}const s=!link||nk<=fr;for(let c=0;c<3;c++)add([k.o+3+c],[1],0,s?1e8:2500);add([k.o+1],[1],0,s?1e11:1/(.03*D2R)**2);if(s)for(const c of[0,2])add([k.o+c],[1],0,1e11)}
  if(chk){if(cost>this.last*1.0005){this.back();this.lam=Math.min(1e2,this.lam*20);this.last=Infinity;this.sv=null;return false}this.last=cost;this.sv=null;return true}this.cost=cost;this.bas++;
  if(cost>this.last*1.0005&&this.sv){this.back();this.lam=Math.min(1e2,this.lam*20);this.last=Infinity;this.sv=null;return}this.last=cost;this.lam=Math.max(1e-6,this.lam*.3);
  for(let i=0;i<n;i++)H[i*n+i]+=H[i*n+i]*this.lam+1e-9;if(!solve(H,n,b,x)){this.lam*=100;return}
  {let v=0;const y=[];for(let i=LF;i<n;i++){let q=i===LF?1:0;for(let k=LF;k<i;k++)q-=H[i*n+k]*y[k-LF];q/=H[i*n+i];y.push(q);v+=q*q}this.fv=Math.sqrt(v)}
  this.sv={f:this.f,arm:this.arm,eye:this.eye,gb:this.gb,td:this.td,rs:this[rk],B:Float64Array.from(this.B),C:Float64Array.from(this.C),k:K.map(k=>[k,Float64Array.from(k.R),Float64Array.from(k.p),Float64Array.from(k.v),Float64Array.from(k.Rs)]),m:P.map(m=>[m,m.r]),hs:new Map([...(this.hs||[])].map(([a,b])=>[a,[...b]]))};
  const Rl=Float64Array.from(cur.R),pl=Float64Array.from(cur.p);
  for(const m of P){if(m.dead||!m.ob.length||!m.hr)continue;let s=m.br;for(let i=0,z=0;i<m.tl;i++)for(let l=0;l<m.tn[i];l++)s-=m.wl[z++]*x[m.ti[i]+l];const r=m.r+s/m.hr;m.r=Math.min(3,Math.max(m.far?.7/(m.far*this.eye/this.eye0):1e-4,r));m.q=1/m.hr+(m.r*.015)**2;m.hr=0}
  for(const k of K){if(k.o<0)continue;const a=k.o;turn(k.R,x[a],x[a+1],x[a+2]);for(let c=0;c<3;c++){k.p[c]+=x[a+3+c];if(!k.still)k.v[c]+=x[a+6+c]}}for(const[s,i]of ses){const h=this.hs.get(s);for(let c=0;c<3;c++)h[c]+=x[i+c]}
  // stand the whole frame upright, about the newest view
  {const g=expm(-x[UP],0,-x[UP+1],M9()),o=[cur.p[0],cur.p[1],cur.p[2]],mv=q=>{const u=rot(g,[q[0]-o[0],q[1]-o[1],q[2]-o[2]]);for(let c=0;c<3;c++)q[c]=o[c]+u[c]};for(const k of K){k.R.set(ortho(mul(g,k.R,M9())));mv(k.p);k.v.set(rot(g,k.v))}if(this.hs)for(const h of this.hs.values())mv(h)}
  {const d=Math.max(-.02,Math.min(.02,x[TD]));this.td+=d;this[rk]=Math.max(-.04,Math.min(.04,this[rk]+x[RS]));for(const k of K){const W=k.wc,E=expm(-W[0]*d,-W[1]*d,-W[2]*d,M9());k.Rs.set(ortho(mul(k.Rs,E,M9())))}}this.f*=Math.exp(Math.max(-.02,Math.min(.02,x[LF])));this.arm=Math.max(.1,Math.min(.8,this.arm+x[AR]));this.eye*=Math.exp(Math.max(-.05,Math.min(.05,x[EY])));this.gb+=x[GB];{const X=expm(x[BR],x[BR+1],x[BR+2],M9());this.C.set(ortho(mul(mul(mul(this.C,this.Rs,M9()),tr3(X),M9()),tr3(this.Rs),M9())));for(const k of K)k.Rs.set(ortho(mul(k.Rs,X,M9())));this.B.set(ortho(mul(this.B,X,M9())));this.Rs=mul(this.Rs,X,M9())}for(const m of P)this.host(m);
  this.shift(cur,Rl,pl);const big=Math.abs(x[LF])>.002||Math.hypot(x[cur.o],x[cur.o+1],x[cur.o+2])*this.f>1.5||Math.hypot(x[cur.o+3],x[cur.o+4],x[cur.o+5])>.06;if(big&&!this.bundle(true))return;
  if(this.left===0){if(this.fan>24&&nk>5&&this.fv<.02){const s=Math.max(.008,Math.min(this.sf,2*this.fv));if(!this.fk){this.fk=true;this.fp=this.f;this.fsd=s;this.fa=0}
    else if(this.fa>.6){this.fa=0;const a=1/Math.max(.006,this.fsd)**2,b=.6/(s*s);this.fp*=Math.exp(Math.log(this.f/this.fp)*b/(a+b));this.fsd=Math.max(.006,1/Math.sqrt(a+b))}}const d=[];for(const m of P){if(m.ob.length>2){let bad=0;for(const q of m.ob)if(q.c>16)bad++;if(bad>m.ob.length*.5)m.dead=true}if(m.on&&!m.dead)d.push(1/m.r)}d.sort((a,b)=>a-b);if(d.length)this.mid=d[d.length>>2]}}
back(){const s=this.sv,cur=this.kf[this.kf.length-1],Rl=Float64Array.from(cur.R),pl=Float64Array.from(cur.p);this.f=s.f;this.arm=s.arm;this.eye=s.eye;this.gb=s.gb;this.td=s.td;this[this.w<this.h?'rsx':'rsy']=s.rs;this.Rs=mul(mul(this.Rs,tr3(this.B),M9()),s.B,M9());this.B.set(s.B);this.C.set(s.C);for(const[k,R,p,v,q]of s.k){k.R.set(R);k.p.set(p);k.v.set(v);k.Rs.set(q)}for(const[m,r]of s.m)m.r=r;this.hs=s.hs;for(const m of this.pts)this.host(m);this.shift(cur,Rl,pl)}
/* new evidence about how crooked the camera sits (bz: tilt, lean and how sure, 1/rad2). With several views the adjustment takes it in; with one view, the phone still
   standing as at the start, the frame is turned about it at once */
leanTo(){const z=this.bz,K=this.kf;if(!z)return;if(K.length>1){this.left=Math.max(this.left,5);this.lam=1e-4;this.last=Infinity;this.sv=null;return}
  const c=logm(this.B),w0=1/(this.bore*D2R)**2,X=expm(z[0]*z[2]/(z[2]+w0)-c[0],0,z[1]*z[3]/(z[3]+w0)-c[2],M9());if(!K.length){this.B.set(ortho(mul(this.B,X,M9())));return}
  const k=K[0],Rl=Float64Array.from(k.R),pl=Float64Array.from(k.p),d=rot(this.R,logm(X)),g=expm(d[0],0,d[2],M9());k.R.set(ortho(mul(g,k.R,M9())));k.v.set(rot(g,k.v));if(this.hs)for(const h of this.hs.values()){const u=rot(g,[h[0]-pl[0],h[1]-pl[1],h[2]-pl[2]]);for(let i=0;i<3;i++)h[i]=pl[i]+u[i]}
  this.C.set(ortho(mul(mul(mul(this.C,this.Rs,M9()),tr3(X),M9()),tr3(this.Rs),M9())));k.Rs.set(ortho(mul(k.Rs,X,M9())));this.B.set(ortho(mul(this.B,X,M9())));this.Rs=mul(this.Rs,X,M9());for(const m of this.pts)this.host(m);this.shift(k,Rl,pl)}
/* the newest view has moved a little: the present pose moves with it */
shift(k,Rl,pl){const E=mul(k.R,tr3(Rl),M9()),q=rot(E,[this.p[0]-pl[0],this.p[1]-pl[1],this.p[2]-pl[2]]);for(let c=0;c<3;c++)this.p[c]=k.p[c]+q[c];const h=rot(E,[this.hold[0]-pl[0],this.hold[1]-pl[1],this.hold[2]-pl[2]]);for(let c=0;c<3;c++)this.hold[c]=k.p[c]+h[c];const v=rot(E,this.v);this.v.set(v);if(this.rl)for(const e of this.rl.h){const u=rot(E,[e.p[0]-pl[0],e.p[1]-pl[1],e.p[2]-pl[2]]);for(let c=0;c<3;c++)e.p[c]=k.p[c]+u[c]}this.R.set(ortho(mul(E,this.R,M9())));this.C.set(ortho(mul(E,this.C,M9())))}
/* the lens reads the picture line by line, and the sensor clock is a little off: learn both from the misfits */
learn(ob,om){const w=this.wc,k=this.cal,t=this.t,q=this._l||(this._l=M9());
  if(k.Rl&&t-k.tl<.12&&t>k.tl){const v=logm(mul(this.R,k.Rl,q)),vv=v[0]*v[0]+v[1]*v[1]+v[2]*v[2];if(vv>(.12*D2R)**2){for(let i=0;i<NLG;i++){const L=LG0+i*LGS,g=logm(mul(this.sens(t-L),tr3(this.sens(k.tl-L)),q));k.xyL[i]+=v[0]*g[0]+v[1]*g[1]+v[2]*g[2];k.xxL[i]+=g[0]*g[0]+g[1]*g[1]+g[2]*g[2]}k.yyL+=vv;k.nL++;k.pa+=Math.sqrt(vv);
      if(k.nL>=40&&k.pa>30*D2R&&k.nL%10===0){let b=0,br=0;const r=[];for(let i=0;i<NLG;i++){r[i]=k.xyL[i]*Math.abs(k.xyL[i])/(k.xxL[i]*k.yyL+1e-12);if(r[i]>br){br=r[i];b=i}}
        if(br>.95&&b>0&&b<NLG-1){const cu=r[b-1]-2*r[b]+r[b+1],o=.5*(r[b-1]-r[b+1])/cu,n=LG0+(b+o)*LGS;if(-cu*40>.004){const d=(n-this.td)*(k.used<2?1:.25);k.used++;this.td+=d;for(const q of this.kf){const W=q.wc;q.Rs.set(ortho(mul(q.Rs,expm(-W[0]*d,-W[1]*d,-W[2]*d,M9()),M9())))}}this.fit=br}k.xyL.fill(0);k.xxL.fill(0);k.yyL=k.nL=k.pa=0}}}
  k.Rl=tr3(this.R);k.tl=t}
}
return{Tracker,mul,expm,logm,ortho,tr3}})();

/* Where on the map is the world that the tracker sees? Puts together the phone's GPS, its compass, the sun, real things aimed at,
   known points stood on and corrections by hand, each with its own honest error. No page code in here.
   Map: x east, z south, metres. T: the tracker's own frame. Angles in radians, clockwise from north.
   Unknowns: place x z, turn (T to map), scale of the tracker (log), slow GPS error x z, compass error. */
const Place=(()=>{
const D=Math.PI/180,N=10,wrap=a=>{a=(a+Math.PI)%(2*Math.PI);return(a<0?a+2*Math.PI:a)-Math.PI},sq=v=>v*v;
class Filter{
  constructor(){this.x=new Float64Array(N);this.P=new Float64Array(N*N);for(const[i,s]of[[0,3e3],[1,3e3],[2,3.2],[3,.07],[4,4],[5,4],[6,9*D],[7,.35],[8,.7],[9,.2*D]])this.P[i*(N+1)]=s*s}
  copy(){const f=new Filter();f.x.set(this.x);f.P.set(this.P);return f}
  /* one number was measured: z = H x, spread s */
  put(H,res,v){const P=this.P,h=[];let S=v;for(let i=0;i<N;i++){let a=0;for(let j=0;j<N;j++)a+=P[i*N+j]*(H[j]||0);h.push(a)}for(let i=0;i<N;i++)S+=(H[i]||0)*h[i];for(let i=0;i<N;i++)this.x[i]+=h[i]/S*res;for(let i=0;i<N;i++)for(let j=0;j<=i;j++)P[i*N+j]=P[j*N+i]=P[i*N+j]-h[i]*h[j]/S;return S}
  /* the state changes as x' = F x (only row a of F differs from the unit matrix) */
  row(a,f){const P=this.P,r=new Float64Array(N);for(let j=0;j<N;j++){let s=P[a*N+j];for(const[i,v]of f)s+=v*P[i*N+j];r[j]=s}let d=r[a];for(const[i,v]of f)d+=v*r[i];for(let j=0;j<N;j++)if(j!==a)P[a*N+j]=P[j*N+a]=r[j];P[a*N+a]=d}
  fresh(i,s){for(let j=0;j<N;j++)this.P[i*N+j]=this.P[j*N+i]=0;this.P[i*(N+1)]=s*s;this.x[i]=0}
}
/* a tapped spot of a known line on the ground, seen from x z with turn yaw. q.d: direction of the tap in T (unit), q.L: line, points [x,height,z], q.cy: height of the camera above sea
   returns the angle by which the drawn line passes beside the tap. e: possible errors of the line itself: height, shift across, turn */
function lineOff(q,x,z,yaw,eh,es,ea){const c=Math.cos(yaw),s=Math.sin(yaw),X=q.d[0]*c-q.d[2]*s,Y=q.d[1],Z=q.d[0]*s+q.d[2]*c,L=q.L;const cy=typeof q.cy==='function'?q.cy(x,z):q.cy;let b=-2,bi=0,bf=0;
  for(let i=0;i+1<L.length;i++)for(let k=0;k<4;k++){const f=k/4,px=L[i][0]+(L[i+1][0]-L[i][0])*f-x,py=L[i][1]+(L[i+1][1]-L[i][1])*f-cy,pz=L[i][2]+(L[i+1][2]-L[i][2])*f-z,g=(px*X+py*Y+pz*Z)/Math.hypot(px,py,pz);if(g>b){b=g;bi=i;bf=f}}
  const A=L[bi],B=L[bi+1],l=Math.hypot(B[0]-A[0],B[2]-A[2]),tx=(B[0]-A[0])/l,ty=(B[1]-A[1])/l,tz=(B[2]-A[2])/l,mx=A[0]+(B[0]-A[0])*bf,mz=A[2]+(B[2]-A[2])*bf,cx=q.mid?mx-q.mid[0]:0,cz=q.mid?mz-q.mid[1]:0,o=es+ea*(cx*tx+cz*tz),px=mx-tz*o-x,py=A[1]+(B[1]-A[1])*bf+eh-cy,pz=mz+tx*o-z;
  let nx=py*tz-pz*ty,ny=pz*tx-px*tz,nz=px*ty-py*tx;const n=Math.hypot(nx,ny,nz);return Math.asin(Math.max(-1,Math.min(1,(nx*X+ny*Y+nz*Z)/n)))}
/* how the angle changes with place, turn and the errors of the line */
function lineRow(q,x,z,yaw,e){const r=lineOff(q,x,z,yaw,...e),d=(a,b,c,f,g,h,s)=>(lineOff(q,x+a,z+b,yaw+c,e[0]+f,e[1]+g,e[2]+h)-r)/s;return{r,x:d(.05,0,0,0,0,0,.05),z:d(0,.05,0,0,0,0,.05),y:d(0,0,1e-4,0,0,0,1e-4),e:[d(0,0,0,.02,0,0,.02),d(0,0,0,0,.05,0,.05),d(0,0,0,0,0,1e-4,1e-4)]}}
/* nearest spot of a line [x,h,z] to x z: spot and direction across */
function onLine(L,x,z){let b=1e9,o=null;for(let i=0;i+1<L.length;i++){const A=L[i],B=L[i+1],u=B[0]-A[0],w=B[2]-A[2],l=Math.hypot(u,w),t=Math.min(1,Math.max(0,((x-A[0])*u+(z-A[2])*w)/l/l)),X=A[0]+u*t,Z=A[2]+w*t,d=Math.hypot(x-X,z-Z);if(d<b){b=d;o={x:X,z:Z,nx:-w/l,nz:u/l,d}}}return o}
/* own values and directions of a symmetric 3 x 3 table */
function eig3(A){const a=A.map(r=>r.slice()),V=[[1,0,0],[0,1,0],[0,0,1]];for(let k=0;k<24;k++){let p=0,q=1;if(Math.abs(a[0][2])>Math.abs(a[p][q])){p=0;q=2}if(Math.abs(a[1][2])>Math.abs(a[p][q])){p=1;q=2}if(Math.abs(a[p][q])<1e-12)break;const t=.5*Math.atan2(2*a[p][q],a[q][q]-a[p][p]),c=Math.cos(t),s=Math.sin(t);for(let i=0;i<3;i++){const u=a[i][p],v=a[i][q];a[i][p]=c*u-s*v;a[i][q]=s*u+c*v}for(let i=0;i<3;i++){const u=a[p][i],v=a[q][i];a[p][i]=c*u-s*v;a[q][i]=s*u+c*v}for(let i=0;i<3;i++){const u=V[i][p],v=V[i][q];V[i][p]=c*u-s*v;V[i][q]=s*u+c*v}}return[0,1,2].map(i=>({l:a[i][i],v:[V[0][i],V[1][i],V[2][i]]}))}
class Place{
  constructor(){this.A=new Filter();this.B=new Filter();this.fix=[];this.hasPos=this.hasYaw=false;this.D={x:0,z:0,yaw:0,on:false};this.ease=0;this.gAcc=0;this.cAcc=0;this.way=0;this.hist=[];this.cx=this.cz=0;this.nGps=0;this.t=0;this.gT=-1e9}
  /* the phone moved by dx dz in T. lost: the picture was not usable. walk: steps are felt */
  move(dx,dz,dt,lost,walk,t){const d=Math.hypot(dx,dz);this.way+=d;this.t=t;
    for(const f of[this.A,this.B]){const c=Math.cos(f.x[2]),s=Math.sin(f.x[2]),k=Math.exp(f.x[3]),wx=(dx*c-dz*s)*k,wz=(dx*s+dz*c)*k,P=f.P;f.x[0]+=wx;f.x[1]+=wz;f.row(0,[[2,-wz],[3,wx]]);f.row(1,[[2,wx],[3,wz]]);
      const q=sq(.06)*d+sq(.01)*dt+(lost&&walk?sq(.8)*dt:0);P[0]+=q;P[N+1]+=q;P[2*(N+1)]+=sq(.11*D)*d+(lost?sq(2*D):sq(.2*D))*dt/60;P[3*(N+1)]+=sq(.01)*d/10;P[7*(N+1)]+=sq(.05)*d/5;
      const g=Math.exp(-dt/100),sg=this.gS||4;for(const i of[4,5]){f.x[i]*=g;for(let j=0;j<N;j++){P[i*N+j]*=g;P[j*N+i]*=g}P[i*(N+1)]+=sg*sg*(1-g*g)}
      const h=Math.exp(-d/80),sc=this.cS||9*D;f.x[6]*=h;for(let j=0;j<N;j++){P[6*N+j]*=h;P[j*N+6]*=h}P[6*(N+1)]+=sc*sc*(1-h*h);
      if(f===this.B){this.cx+=wx;this.cz+=wz}}
    for(const q of this.fix){q.ox+=dx;q.oz+=dz;q.way+=d}
    const o=this.D,c=Math.cos(o.yaw),s=Math.sin(o.yaw),k=Math.exp(this.B.x[3]);o.x+=(dx*c-dz*s)*k;o.z+=(dx*s+dz*c)*k;
    this.hist.push([t,this.cx,this.cz]);while(this.hist.length>400||this.hist.length>2&&this.hist[1][0]<t-12)this.hist.shift()}
  since(t){let h=this.hist[0];if(!h)return[0,0];for(const q of this.hist){if(q[0]>t)break;h=q}return[this.cx-h[1],this.cz-h[2]]}
  /* GPS: place at time t with the error the phone states */
  gps(x,z,acc,t){const s=Math.max(2,acc*.66),w=Math.max(.6,acc*.3),m=this.since(t);if(!this.gS||s/this.gS>1.5||this.gS/s>1.5)for(const f of[this.A,this.B])for(const i of[4,5])f.fresh(i,s);this.gS=s;this.gAcc=acc;this.nGps++;this.gT=this.t;
    for(const f of[this.A,this.B])[x+m[0],z+m[1]].forEach((v,i)=>{const H=[0,0,0,0,0,0,0];H[i]=1;H[4+i]=1;const r=v-f.x[i]-f.x[4+i],S=f.P[i*(N+1)]+2*f.P[i*N+4+i]+f.P[(4+i)*(N+1)]+w*w,g=Math.max(1,r*r/S/9);f.put(H,r,w*w*g+(g>1?S*(g-1):0))});
    const first=!this.hasPos;this.hasPos=true;if(first)this.snap();else if(this.nGps<12&&!this.fix.length)this.ease=Math.max(this.ease,1)}
  /* compass: turn T to map as read, with the error the phone states (degrees) */
  compass(yaw,acc){const s=Math.min(16,Math.max(5,(acc||14)*.6))*D;if(!this.cS||Math.abs(s-this.cS)>4*D)for(const f of[this.A,this.B])f.fresh(6,s);this.cS=s;for(const f of[this.A,this.B]){const r0=f.P[2*(N+1)]>1?wrap(yaw-f.x[2]):wrap(yaw-f.x[2]-f.x[6]);if(f.P[2*(N+1)]>1){f.x[2]=wrap(f.x[2]+r0);for(let j=0;j<N;j++)f.P[2*N+j]=f.P[j*N+2]=0;f.P[2*(N+1)]=s*s+sq(3*D);f.P[2*N+6]=f.P[6*N+2]=-s*s;f.x[6]=0}else f.put([0,0,1,0,0,0,1],r0,sq(4*D))}
    if(!this.hasYaw){this.hasYaw=true;this.snap()}}
  /* exact fixes. sun: turn. stand: x z. aim: a thing at x z seen in direction az of T. s: spread */
  add(q){const stale=this.fix.some(f=>f.way>20||this.t-f.t>300);if(stale||q.solo){this.A=this.B.copy();this.fix=[]}
    if(q.solo){if(q.yaw!=null)this.A.P[2*(N+1)]+=sq(5*D);if(q.x!=null){this.A.P[0]+=16;this.A.P[N+1]+=16}}
    if(q.k!=='aim'&&q.k!=='line')this.fix=this.fix.filter(f=>f.k!==q.k);this.fix.push(Object.assign(q,{ox:0,oz:0,way:0,t:this.t}));this.solve();this.ease=1.4;return q}
  /* the street was found again in the picture: directions on it, seen now. The errors of the map were learned with the first taps, so what is left is drift */
  street(F){const f=this.B,g=f.copy();for(const q of F){const X=g.x,w=lineRow(q,X[0],X[1],X[2],[X[7],X[8],X[9]]),H=[w.x,w.z,w.y,0,0,0,0,...w.e],S=g.put(H,-w.r,sq(q.s)*8);if(w.r*w.r/S>12)return false}this.B=g;return true}
  /* a thing at x z was recognised in the picture, seen now in direction az of T, and by its size about d away. Goes into both filters: it is a measurement, not a touch */
  sight(q){const out=[];for(const f of[this.A,this.B]){const g=f.copy();let first=true;for(let it=0;it<3;it++){const e=g.x.slice(),h=f.copy(),dx=q.x-e[0],dz=q.z-e[1],d2=dx*dx+dz*dz,d=Math.sqrt(d2),lin=(H,r,v)=>{let l=0,S=v;for(let i=0;i<N;i++)l+=(H[i]||0)*(e[i]-h.x[i]);for(let i=0;i<3;i++)for(let j=0;j<3;j++)S+=(H[i]||0)*(H[j]||0)*h.P[i*N+j];if(first&&(r+l)**2/S>10)return false;h.put(H,r+l,v);return true};
        if(!lin([dz/d2,-dx/d2,-1,0,0,0,0],wrap(q.az-(Math.atan2(dx,-dz)-e[2])),q.s*q.s*q.v)||q.d&&!lin([-dx/d,-dz/d,0,0,0,0,0],q.d-d,q.ds*q.ds*q.v))return false;first=false;g.x=h.x;g.P=h.P}
      g.x[2]=wrap(g.x[2]);out.push(g)}
    this.A=out[0];this.B=out[1];if(this.fix.length)for(const x of this.fix)x.seenA=true;this.ease=Math.max(this.ease,1.2);return true}
  /* place and turn were measured together in one picture (q.x q.z q.yaw, now), with the information q.L (3 x 3: x z in metres, turn times 30 m).
     The same small errors of map and lens come back every time, so repeating does not make it surer: old and new are weighed against each other.
     first: take it as it is. Returns false when it does not fit what is known */
  lock(q){const K=[1,1,30],E=eig3(q.L).map(e=>({v:e.v,s:1/Math.max(e.l,1e-4)+(q.fl||.04)})),C=[0,1,2].map(i=>[0,1,2].map(j=>E.reduce((s,e)=>s+e.v[i]*e.v[j]*e.s,0))),out=[];
    for(const f of[this.A,this.B]){const g=f.copy(),r=[q.x-f.x[0],q.z-f.x[1],wrap(q.yaw-f.x[2])*30];
      if(q.first){for(let i=0;i<3;i++)for(let j=0;j<N;j++)g.P[i*N+j]=g.P[j*N+i]=0;for(let i=0;i<3;i++)for(let j=0;j<3;j++)g.P[i*N+j]=C[i][j]/K[i]/K[j];g.x[0]=q.x;g.x[1]=q.z;g.x[2]=wrap(q.yaw)}
      else{let tp=0,tv=0,x2=0;for(const e of E){let a=0,d=0;for(let i=0;i<3;i++){d+=e.v[i]*r[i];for(let j=0;j<3;j++)a+=e.v[i]*e.v[j]*K[i]*K[j]*f.P[i*N+j]}tp+=a/e.s;tv++;x2+=d*d/(a+e.s)}if(x2>12&&Math.hypot(...r)>.9)return false;const w=3*tv/(tp+3*tv);
        const m=1/Math.sqrt(w);for(let i=0;i<3;i++)for(let j=0;j<N;j++){g.P[i*N+j]*=m;g.P[j*N+i]*=m}for(const e of E){const H=[0,1,2].map(i=>e.v[i]*K[i]);let d=0;for(let i=0;i<3;i++)d+=e.v[i]*(i<2?[q.x,q.z][i]-g.x[i]:wrap(q.yaw-g.x[2])*30);g.put(H,d,e.s/(1-w))}
        g.x[2]=wrap(g.x[2])}
      out.push(g)}
    const was=[this.D.x,this.D.z],on=this.D.on;this.A=out[0];this.B=out[1];this.hasPos=this.hasYaw=true;this.locked=(this.locked||0)+1;if(q.first)this.fix=[];if(q.first||!on)this.snap();else if(Math.hypot(this.B.x[0]-was[0],this.B.x[1]-was[1])>1.2)this.ease=Math.max(this.ease,1.2);return true}
  /* the measured place is put right by dx dz and the turn by dy, because the lens is known now */
  shift(dx,dz,dy){for(const f of[this.A,this.B]){f.x[0]+=dx;f.x[1]+=dz;f.x[2]=wrap(f.x[2]+dy);f.x[4]-=dx;f.x[5]-=dz;f.x[6]=wrap(f.x[6]-dy)}if(Math.hypot(dx,dz)>.25)this.ease=Math.max(this.ease,1.2)}
  /* the picture was gone for a moment: how far one went and turned meanwhile is not known (metres, radians) */
  jolt(m,a){this.A=this.B.copy();this.fix=[];for(const f of[this.A,this.B]){f.P[0]+=m*m;f.P[N+1]+=m*m;f.P[2*(N+1)]+=a*a}}
  /* a first turn from a known thing in the picture, when the compass gave none yet. Wide open: sight() right after ties it to the place */
  head(yaw){for(const f of[this.A,this.B]){f.x[2]=wrap(yaw);for(let j=0;j<N;j++)f.P[2*N+j]=f.P[j*N+2]=0;f.P[2*(N+1)]=.9}this.hasYaw=true}
  undo(){this.fix.pop();this.B=this.A.copy();if(this.fix.length)this.solve();this.ease=1.4}
  solve(){const A=this.A;if(!this.hasYaw){const s=this.fix.find(q=>q.yaw!=null),a=this.fix.find(q=>q.k==='aim');if(s||a&&this.hasPos){const p=this.fix.find(q=>q.k==='stand'),X=p?p.x:A.x[0],Z=p?p.z:A.x[1];A.x[2]=s?s.yaw:wrap(Math.atan2(a.x-X,-(a.z-Z))-a.az);this.hasYaw=true}}
    let e=A.copy(),B=e;for(let it=0;it<8;it++){B=A.copy();
      for(const q of this.fix)if(q.k==='line'){const X=e.x,c=Math.cos(X[2]),s=Math.sin(X[2]),k=Math.exp(X[3]),mx=(q.ox*c-q.oz*s)*k,mz=(q.ox*s+q.oz*c)*k,w=lineRow(q,X[0]-mx,X[1]-mz,X[2],[X[7],X[8],X[9]]),H=[w.x,w.z,w.y+w.x*mz-w.z*mx,-w.x*mx-w.z*mz,0,0,0,...w.e];let l=0;for(let j=0;j<N;j++)l+=H[j]*(X[j]-B.x[j]);B.put(H,l-w.r,sq(q.s))}
      for(const q of this.fix){if(q.k==='line')continue;const X=e.x,c=Math.cos(X[2]),s=Math.sin(X[2]),k=Math.exp(X[3]),mx=(q.ox*c-q.oz*s)*k,mz=(q.ox*s+q.oz*c)*k,x=X[0]-mx,z=X[1]-mz,put=(H,r,v)=>{let l=0;for(let i=0;i<N;i++)l+=(H[i]||0)*(X[i]-B.x[i]);B.put(H,r+l,v)},v=sq(q.s)+(q.k==='sun'?0:0);
        if(q.yaw!=null)put([0,0,1,0,0,0,0],wrap(q.yaw-X[2]),v);else if(q.k==='onl'){const o=onLine(q.L,x,z),a=o.nx,b=o.nz;put([a,b,a*mz-b*mx,-a*mx-b*mz,0,0,0],a*(o.x-x)+b*(o.z-z),v)}else if(q.k==='aim'){const dx=q.x-x,dz=q.z-z,d2=dx*dx+dz*dz,hx=dz/d2,hz=-dx/d2,r=wrap(q.az-(Math.atan2(dx,-dz)-X[2]));put([hx,hz,-1+hx*mz-hz*mx,-hx*mx-hz*mz,0,0,0],r,v)}else{put([1,0,mz,-mx,0,0,0],q.x-x,v);put([0,1,-mx,-mz,0,0,0],q.z-z,v)}}
      const dx=Math.hypot(B.x[0]-e.x[0],B.x[1]-e.x[1])+Math.abs(B.x[2]-e.x[2])*50;e=B;if(dx<1e-3)break}
    B.x[2]=wrap(B.x[2]);const far=this.fix.some(q=>q.k==='line')&&Math.abs(wrap(B.x[2]-A.x[2]))>Math.max(20*D,4.5*Math.sqrt(A.P[2*(N+1)]));this.B=B;if(this.fix.some(q=>q.k==='stand'))this.hasPos=true;if(!this.D.on&&this.hasPos&&this.hasYaw)this.snap();
    for(const q of this.fix){const X=B.x,c=Math.cos(X[2]),s=Math.sin(X[2]),k=Math.exp(X[3]),x=X[0]-(q.ox*c-q.oz*s)*k,z=X[1]-(q.ox*s+q.oz*c)*k;q.r=q.k==='line'?Math.max(Math.abs(lineOff(q,x,z,X[2],X[7],X[8],X[9]))/q.s/1.3,Math.abs(X[7])/.4,Math.abs(X[8])/.75):q.yaw!=null?wrap(q.yaw-X[2])/q.s:q.k==='aim'?wrap(q.az+X[2]-Math.atan2(q.x-x,-(q.z-z)))/q.s:q.k==='onl'?onLine(q.L,x,z).d/q.s:Math.hypot(q.x-x,q.z-z)/q.s;if(far)q.r=99}}
  snap(){const b=this.B.x,o=this.D;o.x=b[0];o.z=b[1];o.yaw=b[2];o.on=this.hasPos&&this.hasYaw}
  /* what is drawn: glides to the best estimate when the eye does not notice it, stays put when one stands and looks */
  show(dt,walk,turn){const o=this.D,b=this.B.x;let ex=b[0]-o.x,ez=b[1]-o.z,ey=wrap(b[2]-o.yaw),e=Math.hypot(ex,ez);if(e>60){this.snap();return o}let kp,ky;
    if(this.ease>0){this.ease-=dt;kp=ky=1-Math.exp(-dt/.28)}else{const T=Math.min(1,Math.max(0,(turn-.35)/1.2)),vp=(walk?.18:.015)+T*.8+(e>3?.25:0),vy=((walk?.5:.03)+T*5+(Math.abs(ey)>5*D?1:0))*D;kp=e>1e-6?Math.min(1,vp*dt/e):0;ky=Math.abs(ey)>1e-9?Math.min(1,vy*dt/Math.abs(ey)):0}
    o.x+=ex*kp;o.z+=ez*kp;o.yaw=wrap(o.yaw+ey*ky);return o}
  /* spread of the direction in which a thing at x z is drawn (radians), and of the place (m) and turn */
  seen(x,z){const f=this.B,dx=x-f.x[0],dz=z-f.x[1],d2=Math.max(25,dx*dx+dz*dz),H=[dz/d2,-dx/d2,-1,0,0,0,0];let v=0;for(let i=0;i<3;i++)for(let j=0;j<3;j++)v+=H[i]*H[j]*f.P[i*N+j];const o=this.D,b=f.x,e=wrap(Math.atan2(x-o.x,o.z-z)-o.yaw-Math.atan2(dx,-dz)+b[2]);return Math.sqrt(Math.max(0,v)+e*e)}
  get sp(){return Math.sqrt(this.B.P[0]+this.B.P[N+1])}
  get sy(){return Math.sqrt(this.B.P[2*(N+1)])}
}
return{Place,wrap,lineOff,onLine,eig3}})();

(async()=>{'use strict';
/* Showroom on site: the camera picture with the planned showroom drawn in their surveyed place.
   Page axes: x = east, y = height above sea, z = south, in metres from E0/N0 on the UTM 19N grid. */
const T=THREE,$=i=>document.getElementById(i),RAD=Math.PI/180,DEG=180/Math.PI,TAU=Math.PI*2;
const E0=338510,N0=2184300,LAT=19.74773,LON=-70.54122;
const CONV=.521,DECL=-12.1;        // degrees. grid azimuth = true + CONV, true azimuth = compass + DECL (end of 2026)
const clamp=(v,a,b)=>Math.min(b,Math.max(a,v)),wrap=a=>{a=(a+Math.PI)%TAU;return(a<0?a+TAU:a)-Math.PI},lerp=(a,b,t)=>a+(b-a)*t,smooth=(a,b,v)=>{v=clamp((v-a)/(b-a),0,1);return v*v*(3-2*v)};
const mem={get(k,d){try{const v=localStorage.getItem('dcs.'+k);return v==null?d:JSON.parse(v)}catch{return d}},set(k,v){try{localStorage.setItem('dcs.'+k,JSON.stringify(v))}catch{}}};
const S={bg:'photo',plan:'new',street:false,names:true,hills:true,see:1,eye:1.6,
  pos:{x:0,z:0,has:false,src:'',acc:0,show:null},yaw:0,yawT:0,yawSrc:'',pitch:0,fov:0,fovSrc:'guess',delay:.06,cam:1,
  light:{mode:'now',hour:10},here:{az:0,dist:85,turn:0,type:'A',set:false},sensor:false,line:false,sunFind:false,W:1,H:1,f:1};

/* ------------------------------------------------------------------ small geometry helpers */
function utm(lat,lon){              // WGS84 to UTM 19N
  const a=6378137,f=1/298.257223563,k=.9996,e=f*(2-f),ep=e/(1-e),p=lat*RAD,s=Math.sin(p),c=Math.cos(p),t=Math.tan(p),n=a/Math.sqrt(1-e*s*s),t2=t*t,C=ep*c*c,A=c*(lon+69)*RAD;
  const m=a*((1-e/4-3*e*e/64-5*e**3/256)*p-(3*e/8+3*e*e/32+45*e**3/1024)*Math.sin(2*p)+(15*e*e/256+45*e**3/1024)*Math.sin(4*p)-35*e**3/3072*Math.sin(6*p));
  return[k*n*(A+(1-t2+C)*A**3/6+(5-18*t2+t2*t2+72*C-58*ep)*A**5/120)+5e5,k*(m+n*t*(A*A/2+(5-t2+9*C+4*C*C)*A**4/24+(61-58*t2+t2*t2+600*C-330*ep)*A**6/720))]}
function sunAt(d){                  // azimuth on the map grid and height, radians
  const j=(d/864e5+2440587.5-2451545)/36525,L=(280.46646+j*(36000.76983+j*.0003032))*RAD,M=(357.52911+j*(35999.05029-.0001537*j))*RAD,e=.016708634-j*(.000042037+.0000001267*j);
  const C=Math.sin(M)*(1.914602-j*(.004817+.000014*j))+Math.sin(2*M)*(.019993-.000101*j)+Math.sin(3*M)*.000289,o=(125.04-1934.136*j)*RAD,la=L+(C-.00569-.00478*Math.sin(o))*RAD,ep=(23.4392911-j*.0130042+.00256*Math.cos(o))*RAD;
  const dec=Math.asin(Math.sin(ep)*Math.sin(la)),y=Math.tan(ep/2)**2,eq=4*DEG*(y*Math.sin(2*L)-2*e*Math.sin(M)+4*e*y*Math.sin(M)*Math.cos(2*L)-.5*y*y*Math.sin(4*L)-1.25*e*e*Math.sin(2*M));
  const h=(((d/6e4)%1440+eq+4*LON)/4-180)*RAD,p=LAT*RAD;let el=Math.asin(Math.sin(p)*Math.sin(dec)+Math.cos(p)*Math.cos(dec)*Math.cos(h));const az=Math.atan2(Math.sin(h),Math.cos(h)*Math.sin(p)-Math.tan(dec)*Math.cos(p))+Math.PI;
  el+=el>-.01?1.02/Math.tan((el*DEG+10.3/(el*DEG+5.11))*RAD)/60*RAD:0;return{az:az+CONV*RAD,el}}
const dirOf=(az,el,v=new T.Vector3())=>v.set(Math.sin(az)*Math.cos(el),Math.sin(el),-Math.cos(az)*Math.cos(el));
function inside(p,x,z){let k=false;for(let i=0,j=p.length-1;i<p.length;j=i++){const a=p[i],b=p[j];if((a[1]>z)!==(b[1]>z)&&x<(b[0]-a[0])*(z-a[1])/(b[1]-a[1])+a[0])k=!k}return k}
function edgeDist(p,x,z){let m=1e9;for(let i=0,j=p.length-1;i<p.length;j=i++){const a=p[j],b=p[i],dx=b[0]-a[0],dz=b[1]-a[1],t=clamp(((x-a[0])*dx+(z-a[1])*dz)/(dx*dx+dz*dz||1),0,1);m=Math.min(m,Math.hypot(a[0]+dx*t-x,a[1]+dz*t-z))}return inside(p,x,z)?-m:m}
const say=(t,s)=>{const e=$('say'),k=t+'|'+(s||'');if(e.dataset.k===k)return;e.dataset.k=k;e.textContent='';const b=document.createElement('b');b.textContent=t;e.append(b);if(s){const q=document.createElement('span');q.textContent=s;e.append(q)}};
let toastT=0;const toast=(t,ms=3600)=>{const e=$('toast');e.textContent=t;e.hidden=false;clearTimeout(toastT);toastT=setTimeout(()=>e.hidden=true,ms)};

/* ------------------------------------------------------------------ opening picture: drone photo with solved camera */
const PH={when:0};
const gl=$('gl'),video=$('cam'),photo=$('photo');
const renderer=new T.WebGLRenderer({canvas:gl,antialias:true,alpha:true,powerPreference:'high-performance'});
renderer.outputEncoding=T.LinearEncoding;renderer.setClearColor(0,0);renderer.shadowMap.enabled=true;renderer.shadowMap.type=T.PCFSoftShadowMap;renderer.shadowMap.autoUpdate=false;
const scene=new T.Scene(),camera=new T.PerspectiveCamera();camera.matrixAutoUpdate=false;scene.matrixWorldAutoUpdate=true;
function project(px,py,f,near,far){camera.projectionMatrix.makePerspective(-px/f*near,(S.W-px)/f*near,py/f*near,-(S.H-py)/f*near,near,far);camera.projectionMatrixInverse.copy(camera.projectionMatrix).invert();S.f=f;S.px=px;S.py=py}
function size(){
  S.W=innerWidth;S.H=innerHeight;renderer.setPixelRatio(Math.min(devicePixelRatio||1,2));renderer.setSize(S.W,S.H,false);
  lens()}
function lens(){                    // match the 3D camera to the picture behind it
  
  let vw=video.videoWidth||S.W,vh=video.videoHeight||S.H;if(S.bg!=='video'){vw=S.W;vh=S.H}
  const f=Math.max(vw,vh)/2/Math.tan(S.fov*RAD/2),s=Math.max(S.W/vw,S.H/vh);project(S.W/2,S.H/2,f*s,S.in?.12:.4,5000)}
S.fov=(()=>{                        // long side of the picture, degrees: first guess from the phone model, measured later
  const a=Math.min(screen.width,screen.height),b=Math.max(screen.width,screen.height),k=a+'x'+b,m={'375x667':63,'414x736':63,'375x812':66.5,'390x844':68.5,'428x926':68.5,'414x896':68.5,'393x852':71.5,'430x932':72,'402x874':73,'440x956':74.9,'420x912':68.5};return m[k]||67})();
{const m=mem.get('lens2',null);if(m&&m.k===screen.width+'x'+screen.height){S.fov=m.fov;S.fovSrc=m.src;S.delay=m.delay}}
size();addEventListener('resize',()=>{size();mapSize()});

/* ------------------------------------------------------------------ unpack */
const wait=ms=>new Promise(r=>setTimeout(r,ms));
const DB=await(async()=>{const el=$('data'),s=el.textContent.trim(),un=t=>{if(Uint8Array.fromBase64)return Uint8Array.fromBase64(t);const c=atob(t),b=new Uint8Array(c.length);for(let i=0;i<b.length;i++)b[i]=c.charCodeAt(i);return b};el.textContent='';let l;
  if(s)l=[un(s)];                   // everything in one file
  else for(let k=0;;k++)try{        // beside the page: show how much has arrived, try again when the signal drops
    const r=await(k?fetch('data.json?v=b7e36374',{cache:'reload'}):window.VLDATA||fetch('data.json?v=b7e36374'));if(!r.ok)throw new Error('answer '+r.status);
    const rd=r.body.getReader(),all=+el.dataset.size,b=[];let n=0,p0=-1;
    for(;;){const{done,value}=await rd.read();if(done)break;b.push(value);n+=value.length;const p=Math.min(99,Math.floor(n/all*100));if(p!==p0){p0=p;$('goT').textContent='Loading the showroom '+p+'%'}}
    l=JSON.parse(await new Blob(b).text()).map(un);break}
  catch(e){if(k>=3)throw Object.assign(e,{net:true});$('goT').textContent='Weak signal, trying again…';await wait(1500*(k+1))}
  const a=await new Response(new Blob(l).stream().pipeThrough(new DecompressionStream('gzip'))).arrayBuffer(),n=new DataView(a).getUint32(0,true);
  return{H:JSON.parse(new TextDecoder().decode(new Uint8Array(a,4,n))),a,o:4+n}})();
const H=DB.H,u8=r=>new Uint8Array(DB.a,DB.o+r[0],r[1]),i8=r=>new Int8Array(DB.a,DB.o+r[0],r[1]),i16=r=>new Int16Array(DB.a,DB.o+r[0],r[1]>>1),u16=r=>new Uint16Array(DB.a,DB.o+r[0],r[1]>>1),f32=r=>new Float32Array(DB.a,DB.o+r[0],r[1]>>2);
const pic=(r,type)=>new Promise((ok,no)=>{const u=URL.createObjectURL(new Blob([u8(r)],{type})),i=new Image();i.onload=()=>{URL.revokeObjectURL(u);ok(i)};i.onerror=no;i.src=u});
const tex=(img,mip)=>{const t=new T.Texture(img);t.flipY=false;t.generateMipmaps=!!mip;t.minFilter=mip?T.LinearMipmapLinearFilter:T.LinearFilter;t.magFilter=T.LinearFilter;if(mip)t.anisotropy=8;t.needsUpdate=true;return t};
for(const p of H.P)p.id=p.id.replace(/^(\w\w)\./,'$1·');

/* ------------------------------------------------------------------ real ground, from the land survey */
const G=(()=>{const g=H.ground,d=i16(g.d),y=new Float32Array(g.w*g.h);for(let j=0;j<g.h;j++){let a=0;for(let i=0;i<g.w;i++){a+=d[j*g.w+i];y[j*g.w+i]=a/100}}return{...g,y}})();
/* today's ground from the survey, with the small corrections found on the inner road */
const RM=Road.prep(H.roadmap);function groundAt(x,z){return groundRaw(x,z)+RM.dh(x,z)}
function groundRaw(x,z){const u=clamp((x-G.x0)/G.g,0,G.w-1.001),v=clamp((z-G.z0)/G.g,0,G.h-1.001),i=u|0,j=v|0,a=u-i,b=v-j,k=j*G.w+i,h=G.y;return(h[k]*(1-a)+h[k+1]*a)*(1-b)+(h[k+G.w]*(1-a)+h[k+G.w+1]*a)*b}

/* ------------------------------------------------------------------ materials */
const sun=new T.DirectionalLight(0xffffff,1);sun.castShadow=true;sun.shadow.mapSize.set(3072,3072);sun.shadow.normalBias=.14;sun.shadow.bias=-.0004;sun.shadow.radius=1.6;sun.shadow.autoUpdate=true;scene.add(sun,sun.target);
const U={uSky:{value:new T.Vector3()},uGnd:{value:new T.Vector3()},uSun:{value:new T.Vector3()},uSunDir:{value:new T.Vector3(0,1,0)},uHor:{value:new T.Vector3()},uHorB:{value:new T.Vector3()},uZen:{value:new T.Vector3()},uGndR:{value:new T.Vector3()},uExp:{value:.62},uHaze:{value:1/3500},uDetail:{value:null},uTime:{value:0},uClip:{value:-99},uNear:{value:0},uRoom:{value:0},uCarK:{value:new T.Vector2(1,1)},uLampK:{value:1},uBnc:{value:0},uLm:{value:null},uLs:{value:new T.Vector4(...H.light.s)},uEnv:{value:null},uPan:{value:null},uPs:{value:H.pan.s}};
const LIGHT=`
uniform vec3 uSky,uGnd,uSun,uSunDir,uHor,uHorB,uZen,uGndR;uniform float uExp,uHaze,uNear;uniform vec2 uCarK;
/* what is right in front of the eye melts away (1 = solid); what lies lower than the knee stays */
float nearK(vec3 w){if(!(uNear>0.))return 1.;float k=w.y>cameraPosition.y-.95?smoothstep(uNear*.45,uNear,length(w-cameraPosition)):1.;
  if(uCarK.x+uCarK.y<2.&&w.y>34.853&&w.y<36.65){vec2 p=w.xz-vec2(41.7969,47.7311),q=vec2(.970599*p.x+.240702*p.y,.970599*p.y-.240702*p.x);if(q.y>-37.3&&q.y<-31.6){if(q.x>-65.5&&q.x<-63.2)k=min(k,uCarK.x);else if(q.x>-69.4&&q.x<-66.8)k=min(k,uCarK.y);}}return k;}
float grain(vec2 p){return fract(52.9829189*fract(dot(p,vec2(.06711056,.00583715))));}
#include <common>
#include <packing>
#include <shadowmap_pars_fragment>
float shAt(float r,vec2 o){
#if defined(USE_SHADOWMAP) && NUM_DIR_LIGHT_SHADOWS > 0
  vec4 q=vDirectionalShadowCoord[0];q.xy+=o/directionalLightShadows[0].shadowMapSize*q.w;return getShadow(directionalShadowMap[0],directionalLightShadows[0].shadowMapSize,directionalLightShadows[0].shadowBias,r,q);
#else
  return 1.;
#endif
}
float sunShadow(){return shAt(1.6,vec2(0.));}
float softShadow(){return .25*(shAt(3.,vec2(2.,1.))+shAt(3.,vec2(-1.,2.))+shAt(3.,vec2(-2.,-1.))+shAt(3.,vec2(1.,-2.)));}
vec3 skyCol(vec3 d){float h=max(d.y,0.),s=max(dot(d,uSunDir),0.),w=pow(max(dot(normalize(d.xz+1e-5),normalize(uSunDir.xz+1e-5)),0.),2.);vec3 hz=mix(uHorB,uHor,w);vec3 c=mix(hz,uZen,pow(h,.45))+uSun*(.10*pow(s,90.)+.05*pow(s,9.));return d.y<0.?mix(hz*.8,uGndR,smoothstep(0.,-.12,d.y)):c;}
/* what a window mirrors: sky with clouds, trees all round. l: how blurred */
uniform sampler2D uEnv;
vec3 cloudy(vec3 d,vec3 t){return mix(skyCol(vec3(d.x,max(d.y,.02),d.z)),(uSky*1.1+uSun*.35)*t.g,t.r);}
vec3 envLod(vec3 d,float l){vec3 t=textureLod(uEnv,vec2(atan(d.x,-d.z)*.15915494+.5,(1.5707963-asin(clamp(d.y,-1.,1.)))*.57295780),l).rgb;return mix(cloudy(d,t),vec3(.095,.145,.058)*(t.b/max(smoothstep(.0,.15,t.b),.2))*(uSky.g*1.2+uSun.g*(.25+.35*max(-dot(normalize(d.xz+1e-5),uSunDir.xz),0.))),smoothstep(.02,.20,t.b));}
vec3 envCol(vec3 d){return envLod(d,1.);}
vec3 finish(vec3 c,float dist){c=mix(c,uHorB,1.-exp(-dist*uHaze));c*=uExp;c=c*(2.51*c+.03)/(c*(2.43*c+.59)+.14);return pow(clamp(c,0.,1.),vec3(1./2.2));}`;
/* what shines inside mirrors the room itself: pictures taken all round from three places (by day, by the lamps), put straight for the walls of the room */
const ROOM=`
precision highp sampler2DArray;uniform sampler2DArray uPan;uniform float uPs,uLampK;
#define LAMP vec3(1.,.82,.60)
/* the eye gets used to the daylight in a room: little light counts for more, out in the open nothing changes; the lamps the same way (fitted to the approved pictures) */
float upS(float s){float h=11.*pow(max(s,0.),.8);return h/(1.+h/1.45);}
float upB(float b){return b<1.?.27*pow(max(b,0.),.6):.27+.3*(b-1.);}
bool indoor(vec3 p){return p.y>-3.5&&p.y<14.1&&p.x>-80.2&&p.x<-44.9&&p.z>-62.98&&p.z<(p.x>-72.95&&p.x<-59.1?-22.19:-20.95);}
vec3 pan1(vec3 p,vec3 r,vec3 e,vec3 a,vec3 b,float l,float n){vec3 f=1./(r+vec3(1e-5)),u=(a-p)*f,v=(b-p)*f,m=max(u,v);float t=clamp(min(min(m.x,m.y),m.z),0.,60.);vec3 d=normalize(p+r*t-e);vec2 q=vec2(atan(d.x,-d.z)*.15915494+.5,acos(clamp(d.y,-1.,1.))*.31830989);vec3 s=textureLod(uPan,vec3(q,n),l).rgb,k=textureLod(uPan,vec3(q,n+1.),l).rgb;s*=s*uPs;k*=k*uPs;float x=dot(s,vec3(.3333))+1e-4,y=dot(k,vec3(.3333))+1e-4;return s*(.8*upS(x*1.25)/x)*uSky+k*(.8*upB(y*1.25)/y)*uLampK*LAMP;}
vec3 inside(vec3 p,vec3 r,float ro){float l=clamp(ro*7.,0.,5.);if(p.y>4.4&&(p.x<-73.1||p.x>-58.9||p.z<-57.||p.z>-27.9))return pan1(p,r,vec3(-77.,6.3,-45.),vec3(-80.2,4.65,-63.),vec3(-51.,8.4,-21.),l,4.);
  float h=smoothstep(0.,2.5,min(min(p.x+74.,-58.-p.x),min(p.z+61.,-27.5-p.z)));vec3 c=vec3(0.);if(h>.01)c+=h*pan1(p,r,vec3(-66.2,1.75,-34.6),vec3(-80.2,.55,-63.),vec3(-51.,14.,-22.2),l,0.);if(h<.99)c+=(1.-h)*pan1(p,r,vec3(-62.,2.,-26.4),vec3(-80.2,.55,-63.),vec3(-45.,4.15,-22.2),l,2.);return c;}
`;
const VERT_SH=`
#include <common>
#include <shadowmap_pars_vertex>`;
const VERT_END=`vec4 worldPosition=modelMatrix*vec4(position,1.);vec3 transformedNormal=normalMatrix*normal;
  #include <shadowmap_vertex>
  vW=worldPosition.xyz;gl_Position=projectionMatrix*viewMatrix*worldPosition;`;
const litU=o=>Object.assign(T.UniformsUtils.clone(T.UniformsLib.lights),U,o);
/* o.near: 1 = only what fades, see-through; 0 = everything else (without: nothing fades). o.pre: depth only. o.two: seen from both sides. o.leaf: plants */
function solidMat(m,o={}){
  const n=m.mats.length;if(!m.mt){const d=new Float32Array(n*12);m.mats.forEach((q,i)=>{d.set([q[0],q[1],q[2],q[3]],i*4);d.set([1/q[4],q[5],q[6],q[7]||0],(n+i)*4);d.set([q[8],q[9],q[10],q[11]],(2*n+i)*4)});m.mt=new T.DataTexture(d,n,3,T.RGBAFormat,T.FloatType);m.mt.needsUpdate=true}
  const D={};if(o.near===1)D.NEAR=1;if(o.near===0)D.FAR=1;if(o.pre)D.PRE=1;if(o.two)D.TWO=1;if(o.leaf)D.LEAF=1;
  const mat=new T.ShaderMaterial({lights:true,defines:D,side:o.two?T.DoubleSide:T.FrontSide,uniforms:litU(o.leaf?{uLeaf:{value:o.leaf}}:{uMt:{value:m.mt}}),
  vertexShader:`attribute vec4 lt,nrm;attribute vec2 luv;
  uniform highp sampler2D uMt;varying vec3 vL,vNl,vN,vW,vE;varying vec4 vT,vC,vD,vG;varying vec2 vU;varying float vK;${VERT_SH}
  #define normal nrm.xyz
  void main(){
  #ifndef LEAF
    int m=int(lt.w*255.+.5);vC=texelFetch(uMt,ivec2(m,0),0);vD=texelFetch(uMt,ivec2(m,1),0);vG=texelFetch(uMt,ivec2(m,2),0);
  #endif
    vL=position;vNl=normal;vT=vec4(lt.xyz,nrm.w*1.00794);vU=luv;vK=position.y;vN=normalize(mat3(modelMatrix)*normal);vE=(cameraPosition-modelMatrix[3].xyz)*mat3(modelMatrix);${VERT_END}}`,
  fragmentShader:`uniform float uClip,uBnc;uniform vec4 uLs;uniform sampler2D uLm;varying vec3 vL,vNl,vN,vW,vE;varying vec4 vT,vC,vD,vG;varying vec2 vU;varying float vK;${LIGHT}${ROOM}
  uniform sampler2DArray uDetail;
  #ifdef LEAF
  uniform sampler2D uLeaf;
  #endif
  void main(){
    #ifdef NEAR
    float k=nearK(vW);if(vK<uClip||k<.004||k>=1.)discard;
    #endif
    #ifdef FAR
    if(vK<uClip||nearK(vW)<1.)discard;
    #endif
    #ifdef PRE
    gl_FragColor=vec4(0.);
    #else
    vec3 N=normalize(vN),Nm=normalize(vNl);
    #ifdef TWO
    if(!gl_FrontFacing){N=-N;Nm=-Nm;}
    #endif
    #ifdef LEAF
    vec4 q=vT;vec3 alb=texture2D(uLeaf,vU).rgb;alb*=alb;float glow=0.;
    #else
    vec4 q=vU.x+vU.y>0.?textureLod(uLm,vU,0.):vT;vec3 alb=vC.rgb;float glow=vD.w;
    if(vC.w>-.5){vec3 n=normalize(vNl);bool up=abs(n.y)>.7;vec2 uv=up?vL.xz:vec2(dot(vL,normalize(vec3(-n.z,0.,n.x))),-vL.y);float la=floor(vC.w+.5);vec3 t;
      if(la>10.5){vec2 z=vec2(.10,.052),g=uv/z;g.x+=.5*mod(floor(g.y),2.);vec2 c=floor(g),f=(g-c)*z,w=fwidth(uv)+1e-5,e=min(f,z-f),j=clamp((.0014+w*.5-e)/w,0.,1.)*min(vec2(1.),.0028/w);float h=fract(sin(dot(c,vec2(127.1,311.7)))*43758.5453),fa=1.-smoothstep(.22,.75,max(w.x/z.x,w.y/z.y));
        alb*=vec3(1.)+vec3(.62,.52,.40)*(h-.5)*1.5*fa;alb=mix(alb,vec3(.42,.50,.60),max(j.x,j.y)*mix(.55,.8,fa));}
      else if(la>8.5){vec2 z=la<9.5?vec2(1.2):up?vec2(1.2,.6):vec2(1.2,40.),g=uv/z;if(la>9.5&&up)g.x+=.5*mod(floor(g.y),2.);vec2 c=floor(g),f=(g-c)*z,w=fwidth(uv)+1e-5;float J=la<9.5?.0028:.005;vec2 e=min(f,z-f),j=clamp((J*.5+w*.5-e)/w,0.,1.)*min(vec2(1.),J/w);vec2 h=fract(sin(vec2(dot(c,vec2(127.1,311.7)),dot(c,vec2(269.5,183.3))))*43758.5453);
        vec2 s=(h.x>.5?uv.yx:uv)*vD.x+h*7.3;t=textureGrad(uDetail,vec3(s,la),dFdx(uv)*vD.x,dFdy(uv)*vD.x).rgb*1.992;alb*=mix(vec3(1.),t*t,vD.y)*(1.+(h.y-.5)*(la<9.5?.030:.070))*(1.-max(j.x,j.y)*(la<9.5?.42:.45));}
      else{uv*=vD.x;t=texture(uDetail,vec3(uv,la)).rgb;if(la<.5)t=.5*(t+texture(uDetail,vec3(uv.yx*.173+.31,0.)).rgb);t*=1.992;alb*=mix(vec3(1.),t*t,vD.y);}}
    #endif
    vec3 lc=LAMP;q*=q;q*=uLs;{bool in0=indoor(vL+Nm*.06);q=vec4(in0?upS(q.x):mix(q.x,upS(q.x),.16),in0?1.1*pow(q.y,.8):q.y,upB(q.z),q.w);if(in0&&vL.y<.42){lc=vec3(1.,.95,.86);q.z*=1.6;}}vec3 V=normalize(vW-cameraPosition);float dist=length(vW-cameraPosition),nd=dot(N,uSunDir);
    #ifdef LEAF
    float nl=.35+.45*abs(nd),sh=sunShadow();
    #else
    float nl=max(nd,0.),sh=nl>0.?sunShadow():0.;
    #endif
    vec3 c=alb*(q.x*uSky+q.y*uGnd+q.z*uLampK*lc+q.w*uBnc*uSun*vec3(1.,.97,.92)+nl*sh*uSun);
    #ifndef LEAF
    if(vG.x>0.){float a=max(dot(-V,N),0.),f=pow(1.-a,5.),ma=max(alb.r,max(alb.g,alb.b));vec3 Vm=normalize(vL-vE),r=reflect(Vm,Nm),F=vG.x*mix(vec3(1.),alb/max(ma,.02)*mix(.35,1.,min(1.,ma*2.2)),vG.z);F+=(max(vec3(1.-vG.y),F)-F)*f*(1.-.6*vG.y);
      bool in_=indoor(vL+r*.25);vec3 rw=reflect(V,N);float ao=clamp((q.x+q.y+q.z*uLampK)*1.4,.12,1.);vec3 E=in_?inside(vL,r,vG.y):envLod(rw,1.+vG.y*6.);c*=1.-vG.z*.8;c+=E*F*ao;
      if(vG.w>0.){float C=.04+.96*f;c=c*(1.-C)+(in_?inside(vL,r,.06):envLod(rw,.5))*C*ao;}
      if(vG.y<.5&&sh>0.){vec3 hv=normalize(uSunDir-V);c+=uSun*sh*nl*(vG.w>0.?.04:vG.x)*(pow(max(dot(N,hv),0.),vG.w>0.?900.:160.)*(vG.w>0.?60.:12.));}}
    c+=vC.rgb*glow*mix(1.,uLampK,.5);
    #endif
    gl_FragColor=vec4(finish(c,dist)+(grain(gl_FragCoord.xy)-.5)/255.,1.);
    #ifdef NEAR
    gl_FragColor*=k;
    #endif
    #endif
    }`});
  mat.shadowSide=T.DoubleSide;if(o.near===1){mat.transparent=true;mat.premultipliedAlpha=true;mat.depthWrite=!!o.pre;mat.colorWrite=!o.pre;if(!o.pre){mat.polygonOffset=true;mat.polygonOffsetFactor=mat.polygonOffsetUnits=-1}}return mat}
const glassMat=new T.ShaderMaterial({lights:true,side:T.DoubleSide,uniforms:litU({}),transparent:true,premultipliedAlpha:true,depthWrite:false,
  vertexShader:`attribute vec4 nrm,lt;
  varying vec3 vN,vW,vL,vNl,vE;varying float vA;${VERT_SH}
  #define normal nrm.xyz
  void main(){vN=normalize(mat3(modelMatrix)*normal);vL=position;vNl=normal;vA=lt.x;vE=(cameraPosition-modelMatrix[3].xyz)*mat3(modelMatrix);${VERT_END}}`,
  fragmentShader:`varying vec3 vN,vW,vL,vNl,vE;varying float vA;uniform float uRoom;${LIGHT}${ROOM}
  void main(){vec3 N=normalize(vN),D=vW-cameraPosition,V=normalize(D);float dist=length(D),c=abs(dot(N,V)),f=.04+.96*pow(1.-c,5.),F=2.*f/(1.+f)*smoothstep(.03,.7,abs(dot(N,D)));   // a pane whose plane one is just crossing does not mirror
    vec3 r=reflect(normalize(vL-vE),normalize(vNl));vec3 R=indoor(vL+r*.3)?inside(vL,r,.05):envLod(reflect(V,N),.3);float s=max(dot(reflect(V,N),uSunDir),0.);
    vec3 tr=mix(vec3(.90,.93,.92),vec3(.95,.965,.96),uRoom)*mix(vec3(.30),vec3(1.),smoothstep(.3,1.,vA))*(1.-F);
    // behind the pane lies something of middle brightness: so much lighter does the mirrored light make it
    vec3 b=vec3(.30),td=pow(tr,vec3(1./2.2)),o=max(finish(b*tr+R*F+uSun*F*30.*pow(s,1800.)*sunShadow(),dist)-finish(b,dist)*td,0.);float a=1.-dot(td,vec3(.3333));
    gl_FragColor=vec4(o,a)*nearK(vW);}`});
const roomMat=new T.ShaderMaterial({lights:true,side:T.DoubleSide,uniforms:litU({}),depthWrite:false,vertexShader:`varying vec3 vL,vW;${VERT_SH}
  void main(){vL=position;${VERT_END}}`,fragmentShader:`varying vec3 vL,vW;${LIGHT}
  void main(){float f=fract(vL.y/3.),k=mix(.016,.040,smoothstep(.75,.1,f));gl_FragColor=vec4(finish(vec3(1.,.98,.94)*k*(uSky.g*1.4+.12),length(vW-cameraPosition)),1.);}`});
/* shade and sun shadow that fall on the real ground: only darkens the camera picture */
const shadeMat=(t,b)=>new T.ShaderMaterial({lights:true,uniforms:litU({uAO:{value:t},uBox:{value:new T.Vector4(...b)},uDark:{value:1}}),transparent:true,premultipliedAlpha:true,depthWrite:false,
  vertexShader:`varying vec3 vW;varying vec2 vU;uniform vec4 uBox;${VERT_SH}
  void main(){vU=(position.xz-uBox.xz)/(uBox.yw-uBox.xz);${VERT_END}}`,
  fragmentShader:`varying vec3 vW;varying vec2 vU;uniform sampler2D uAO;uniform float uDark;${LIGHT}
  void main(){float a=texture2D(uAO,vU).r;vec2 e=min(vU,1.-vU);float k=smoothstep(0.,.05,min(e.x,e.y)),near=smoothstep(.995,.90,a),s=(1.-softShadow())*smoothstep(.02,.22,a)*near*min(1.,uSun.x)*.40,o=(1.-a)*.55*smoothstep(.02,.22,a);gl_FragColor=vec4(0.,0.,0.,(1.-(1.-s)*(1.-o))*k*uDark);}`});

/* ------------------------------------------------------------------ buildings */
function makeGeo(m){
  const V=m.V,P=new Float32Array(V*3),N=new Int8Array(V*4),L=new Uint8Array(V*4),nl=u8(m.nl),I=V>65535?new Uint32Array(m.I):new Uint16Array(m.I);
  for(let k=0;k<3;k++){const d=i16(m.pos[k]),n=i8(m.nor[k]),s=m.s[k],c=m.c[k];let a=0;for(let i=0;i<V;i++){a=(a+d[i])<<16>>16;P[i*3+k]=a*s+c;N[i*4+k]=n[i]}}
  const l0=u8(m.lt[0]),l1=u8(m.lt[1]),l2=u8(m.lt[2]),mt=u8(m.mat);for(let i=0;i<V;i++){N[i*4+3]=nl[i];L[i*4]=l0[i];L[i*4+1]=l1[i];L[i*4+2]=l2[i];L[i*4+3]=mt[i]}
  const x=u16(m.idx);let top=0;for(let i=0;i<x.length;i++){const v=top-x[i];I[i]=v;if(v===top)top++}
  const at={position:new T.BufferAttribute(P,3),nrm:new T.BufferAttribute(N,4,true),lt:new T.BufferAttribute(L,4,true)},ix=new T.BufferAttribute(I,1);
  if(m.uv){const W=new Uint16Array(V*2);for(let k=0;k<2;k++){const d=i16(m.uv[k]);let a=0;for(let i=0;i<V;i++){a=(a+d[i])&65535;W[i*2+k]=a}}at.luv=new T.BufferAttribute(W,2,true)}m.P=P;m.at=at;m.ix=I;
  const lo=new T.Vector3(...m.box[0]),hi=new T.Vector3(...m.box[1]),sp=new T.Sphere(lo.clone().add(hi).multiplyScalar(.5),lo.distanceTo(hi)/2);
  return[0,1,2].map(k=>{const g=new T.BufferGeometry();for(const n in at)g.setAttribute(n,at[n]);g.boundingBox=new T.Box3(lo,hi);g.setIndex(ix);g.setDrawRange(m.st[k],m.st[k+1]-m.st[k]);g.boundingSphere=sp;return m.st[k+1]>m.st[k]?g:null})}
const lay=await Promise.all(H.detail.layers.map(r=>pic(r,'image/jpeg')));
{const n=H.detail.size,c=document.createElement('canvas');c.width=c.height=n;const x=c.getContext('2d',{willReadFrequently:true}),d=new Uint8Array(n*n*4*lay.length);lay.forEach((im,i)=>{x.drawImage(im,0,0);d.set(x.getImageData(0,0,n,n).data,i*n*n*4)});
  const t=new T.DataArrayTexture(d,n,n,lay.length);t.format=T.RGBAFormat;t.wrapS=t.wrapT=T.RepeatWrapping;t.minFilter=T.LinearMipmapLinearFilter;t.magFilter=T.LinearFilter;t.generateMipmaps=true;t.anisotropy=8;t.needsUpdate=true;U.uDetail.value=t}
/* the light picture: four grey pictures (sky, ground, lamps, sunlight thrown back) in one, read in strips to spare the memory */
{const q=H.light,w=q.w,h=q.h,D=new Uint8Array(w*h*4),n=128,c=document.createElement('canvas');c.width=w;c.height=n;const x=c.getContext('2d',{willReadFrequently:true});
  for(let k=0;k<4;k++){const im=await pic(q.d[k],'image/webp');for(let y=0;y<h;y+=n){x.drawImage(im,0,y,w,n,0,0,w,n);const s=x.getImageData(0,0,w,n).data;for(let i=0,o=y*w*4+k,e=w*n*4;i<e;i+=4)D[o+i]=s[i]}im.src=''}c.width=c.height=1;
  const t=new T.DataTexture(D,w,h,T.RGBAFormat);t.minFilter=t.magFilter=T.LinearFilter;t.generateMipmaps=false;t.needsUpdate=true;U.uLm.value=t}
{const l=await Promise.all(H.pan.d.map(r=>pic(r,'image/webp'))),w=512,h=256,c=document.createElement('canvas');c.width=w;c.height=h;const x=c.getContext('2d',{willReadFrequently:true}),D=new Uint8Array(w*h*4*l.length);l.forEach((im,i)=>{x.drawImage(im,0,0);D.set(x.getImageData(0,0,w,h).data,i*w*h*4)});
  const t=new T.DataArrayTexture(D,w,h,l.length);t.format=T.RGBAFormat;t.wrapS=T.RepeatWrapping;t.wrapT=T.ClampToEdgeWrapping;t.minFilter=T.LinearMipmapLinearFilter;t.magFilter=T.LinearFilter;t.generateMipmaps=true;t.needsUpdate=true;U.uPan.value=t;
  const e=new T.Texture(await pic(H.env,'image/webp'));e.flipY=false;e.wrapS=T.RepeatWrapping;e.wrapT=T.ClampToEdgeWrapping;e.minFilter=T.LinearMipmapLinearFilter;e.magFilter=T.LinearFilter;e.generateMipmaps=true;e.needsUpdate=true;U.uEnv.value=e}
const picMat=(t,k)=>new T.ShaderMaterial({lights:true,transparent:true,premultipliedAlpha:true,uniforms:litU({uT:{value:t},uK:{value:k}}),vertexShader:`varying vec3 vW,vN;varying vec2 vU;${VERT_SH}
  void main(){vU=uv;vN=normalize(mat3(modelMatrix)*normal);${VERT_END}}`,fragmentShader:`varying vec3 vW,vN;varying vec2 vU;uniform sampler2D uT;uniform float uK;${LIGHT}
  void main(){float k=nearK(vW);if(k<.004)discard;vec3 V=normalize(vW-cameraPosition),t=texture2D(uT,vU).rgb;float F=.03+.4*pow(1.-abs(dot(normalize(vN),V)),5.);gl_FragColor=vec4(t*uK+finish(uSky*F*.5,1.),1.)*k;}`});
const PICS=await Promise.all((H.pics||[]).map(async q=>{const g=new T.BufferGeometry();g.setAttribute('position',new T.Float32BufferAttribute(q.p,3));g.setAttribute('normal',new T.Float32BufferAttribute(q.n,3));g.setAttribute('uv',new T.Float32BufferAttribute(q.u,2));return{g,m:picMat(tex(await pic(q.j,'image/jpeg'),true),q.k)}}));
const MOD={},BL=[];
for(const k in H.models){const m=H.models[k],leaf=k==='P'?tex(await pic(m.pic,'image/jpeg'),false):null,o=t=>solidMat(m,{leaf,...t});if(leaf){leaf.flipY=false;leaf.anisotropy=4;leaf.needsUpdate=true}
  MOD[k]={g:makeGeo(m),mat:o(),two:o({two:1}),far:o({near:0}),far2:o({near:0,two:1}),nr:[0,1].map(t=>[o({near:1,pre:1,two:t}),o({near:1,two:t})]),swap:[]}}
/* the parts that melt away are drawn a second time, see-through. For the large models only the triangles close to the eye: they are looked up in boxes of 1.5 m */
const NEARBY=['A','P'].filter(k=>H.models[k]).map(k=>{const m=H.models[k],P=m.P,I=m.ix,n=m.st[2]/3,one=m.st[1]/3,g=1.5,[lo,hi]=m.box,nx=Math.ceil((hi[0]-lo[0])/g)+1,ny=Math.ceil((hi[1]-lo[1])/g)+1,nz=Math.ceil((hi[2]-lo[2])/g)+1,C=new Uint32Array(nx*ny*nz+1),big=[],b=new Float32Array(6);
  const bx=t=>{b[0]=b[1]=b[2]=1e9;b[3]=b[4]=b[5]=-1e9;for(let j=0;j<3;j++){const v=I[t*3+j]*3;for(let c=0;c<3;c++){const q=P[v+c];if(q<b[c])b[c]=q;if(q>b[c+3])b[c+3]=q}}},each=(t,f)=>{bx(t);const x0=(b[0]-lo[0])/g|0,x1=(b[3]-lo[0])/g|0,y0=(b[1]-lo[1])/g|0,y1=(b[4]-lo[1])/g|0,z0=(b[2]-lo[2])/g|0,z1=(b[5]-lo[2])/g|0;if((x1-x0+1)*(y1-y0+1)*(z1-z0+1)>60)return false;for(let z=z0;z<=z1;z++)for(let y=y0;y<=y1;y++)for(let x=x0;x<=x1;x++)f((z*ny+y)*nx+x);return true};
  for(let t=0;t<n;t++)if(!each(t,c=>C[c+1]++))big.push(t);for(let i=0;i<C.length-1;i++)C[i+1]+=C[i];const F=C.slice(),L=new Uint32Array(C[C.length-1]);for(let t=0;t<n;t++)each(t,c=>{L[F[c]++]=t});
  const car=[[-65.5,-63.2],[-69.4,-66.8]].map(()=>[]);if(k==='A'){const cm=m.names.map(s=>s.startsWith('FX_CAR'));for(let t=0;t<n;t++){const v=I[t*3];if(!cm[m.at.lt.array[v*4+3]])continue;const x=P[v*3];car[x>-66.2?0:1].push(t)}}
  const cap=[Math.min(one,30000),Math.min(n-one,30000+car[0].length+car[1].length)],mk=i=>{const ix=new T.BufferAttribute(new Uint32Array(cap[i]*3),1),q=new T.BufferGeometry();for(const a in m.at)q.setAttribute(a,m.at[a]);q.boundingSphere=new T.Sphere(new T.Vector3((lo[0]+hi[0])/2,(lo[1]+hi[1])/2,(lo[2]+hi[2])/2),200);q.boundingBox=new T.Box3(new T.Vector3(...lo),new T.Vector3(...hi));ix.setUsage(T.DynamicDrawUsage);q.setIndex(ix);q.setDrawRange(0,0);return q},geo=[mk(0),mk(1)],mark=new Uint8Array(n);
  const A=new T.Vector3(),B=new T.Vector3(),D=new T.Vector3(),tri=new T.Triangle(A,B,D),cl=new T.Vector3(),eye=new T.Vector3(1e9,0,0);let key='',any=false;
  /* the lists have their full size from the start: dispose() on a list that grows would throw away the points shared with the whole building */
  const fill=o=>o.forEach((l,i)=>{const q=geo[i],ix=q.index,d=ix.array;if(l.length>cap[i])l.length=cap[i];l.forEach((t,j)=>{d[j*3]=I[t*3];d[j*3+1]=I[t*3+1];d[j*3+2]=I[t*3+2]});q.setDrawRange(0,l.length*3);if(l.length){ix.updateRange={offset:0,count:l.length*3};ix.needsUpdate=true}});
  return{k,geo,warm(){fill([one?[0]:[],one<n?[one]:[]]);eye.set(1e9,0,0);key=''},get any(){return any},get n(){return[geo[0].drawRange.count/3,geo[1].drawRange.count/3]},
    /* p: the eye in the axes of the model; R: how far from it things begin to melt; cars: which ones melt as a whole */
    find(p,R,cars){const ck=cars.join();if(eye.distanceToSquared(p)<.0016&&key===ck+R)return;eye.copy(p);key=ck+R;const o=[[],[]],r=R+.06,see=[],add=t=>{if(!mark[t]){mark[t]=1;see.push(t);o[t<one?0:1].push(t)}},test=t=>{if(mark[t])return;A.fromArray(P,I[t*3]*3);B.fromArray(P,I[t*3+1]*3);D.fromArray(P,I[t*3+2]*3);if(Math.max(A.y,B.y,D.y)<p.y-1.02)return;tri.closestPointToPoint(p,cl);if(cl.distanceToSquared(p)<r*r)add(t)};
      if(R>0){const a=[0,1,2].map(c=>Math.floor((p.getComponent(c)-r-lo[c])/g)),z=[0,1,2].map(c=>Math.floor((p.getComponent(c)+r-lo[c])/g));for(let k_=Math.max(0,a[2]);k_<=Math.min(nz-1,z[2]);k_++)for(let j=Math.max(0,a[1]);j<=Math.min(ny-1,z[1]);j++)for(let i=Math.max(0,a[0]);i<=Math.min(nx-1,z[0]);i++){const c=(k_*ny+j)*nx+i;for(let e=C[c];e<C[c+1];e++)test(L[e])}for(const t of big)test(t);cars.forEach((v,i)=>{if(v)for(const t of car[i])add(t)})}
      for(const t of see)mark[t]=0;any=see.length>0;fill(o)}}});
function addBuilding(t){const o=new T.Group();o.matrixAutoUpdate=false;const put=(k,to,cast)=>{const q=MOD[k];q.g.forEach((g,i)=>{if(!g)return;const leaf=k==='P',e=new T.Mesh(g,i===2?glassMat:i===1?q.two:q.mat);e.castShadow=cast&&i<2;if(i===2)e.renderOrder=4;e.receiveShadow=true;if(i<2)q.swap.push([e,i]);to.add(e)})},soft=(k,geo,to)=>geo.forEach((g,i)=>MOD[k].nr[i].forEach((w,j)=>{const e=new T.Mesh(g,w);e.renderOrder=2+j*.5;e.receiveShadow=true;e.visible=false;e.userData.near=1;to.add(e);(o.nearby||(o.nearby=[])).push(e)}));
  put(t,o,t==='A');if(t==='A'){if(MOD.P)put('P',o,true);for(const q of PICS){const e=new T.Mesh(q.g,q.m);e.renderOrder=1;o.add(e)}for(const q of NEARBY)soft(q.k,q.geo,o);
    o.doors=(H.doors||[]).map(d=>{const w=new T.Group();put(d.m,w,false);soft(d.m,[MOD[d.m].g[0]],w);o.add(w);return{w,d,a:0}})}scene.add(o);return o}
/* what is close to the eye: from solid drawing to see-through drawing. Nothing close: the quick way without looking at every point */
const nv=new T.Vector3(),nm=new T.Matrix4();let nearOn=null;
function nearSet(o,on,eye){const car=[U.uCarK.value.x<1,U.uCarK.value.y<1];if(on&&o){nv.copy(eye).applyMatrix4(nm.copy(o.matrix).invert());for(const q of NEARBY)q.find(nv,U.uNear.value,car)}const clip=U.uClip.value>-50;
  for(const k in MOD){const q=MOD[k],n=NEARBY.find(a=>a.k===k),v=k==='S'?0:clip||on&&(n?n.any:1)?1:0;if(q.v!==v){q.v=v;for(const[e,i]of q.swap)e.material=i?(v?q.far2:q.two):(v?q.far:q.mat)}}
  if(nearOn!==on){nearOn=on;for(const b of[...BL.map(b=>b.o),one.A])for(const e of b.nearby||[])e.visible=on}}
const RMP=(()=>{const r=H.room;return{...r,d:r.d.map(i8)}})();S.deep=-15;S.k=0;S.room=false;
function deepAt(o){nv.setFromMatrixPosition(camera.matrixWorld).applyMatrix4(nm.copy(o.matrix).invert());const r=RMP,d=r.d[nv.y>r.y?1:0],u=(nv.x-r.x0)/r.g,v=(nv.z-r.z0)/r.g;if(u<0||v<0||u>=r.w-1||v>=r.h-1||nv.y>14||nv.y<-4)return -15;const i=u|0,j=v|0,a=u-i,b=v-j,k=j*r.w+i;return((d[k]*(1-a)+d[k+1]*a)*(1-b)+(d[k+r.w]*(1-a)+d[k+r.w+1]*a)*b)/8}
function deepNow(dt){const h=S.plan==='here';S.deep=S.bg==='photo'?-15:deepAt(h?one.A:BL[0].o);S.k+=(smooth(-1.4,3.4,S.deep)-S.k)*(1-Math.exp(-dt/.45));if(Math.abs(S.k)<.002)S.k=0;const r=S.deep>(S.room?-.3:.3);if(r!==S.room){S.room=r;hudT=0}U.uRoom.value=S.k;U.uLampK.value=S.lamp||1}
/* a car dissolves as a whole when one walks into it (model metres: GLC, Cayenne) */
function carFade(){const e=camera.matrixWorld.elements,[x,z]=toM(e[12],e[14]),y=e[13]-34.3,f=(a,b,c,d)=>{if(y<.3||y>4.4)return 1;const t=clamp((Math.hypot(Math.max(a-x,0,x-b),Math.max(c-z,0,z-d))-.3)/.6,0,1);return t*t*(3-2*t)};U.uCarK.value.set(f(-65.35,-63.35,-37.2,-32.3),f(-69.25,-66.95,-36.9,-31.7))}
/* the front doors slide open for whoever comes near */
const dv=new T.Vector3(),dm=new T.Matrix4();
function doors(dt){for(const o of[...BL.map(b=>b.o),one.A]){if(!o.visible||!o.doors||!o.doors.length)continue;dv.setFromMatrixPosition(camera.matrixWorld).applyMatrix4(dm.copy(o.matrix).invert());
    for(const q of o.doors){const e=q.d.at,n=Math.hypot(dv.x-e[0],dv.z-e[1]);q.near=n<(q.near?5:4.2)&&Math.abs(dv.y-e[2]-1.5)<2;const w=q.near?1:0;if(Math.abs(w-q.a)<.001)continue;q.a+=clamp(w-q.a,-dt/1.1,dt/1.1);const k=q.a*q.a*(3-2*q.a);q.w.position.set(q.d.s[0]*k,q.d.s[1]*k,q.d.s[2]*k)}}}
for(const p of H.P){const o=addBuilding(p.t);o.matrix.fromArray(p.M);o.visible=false;const c=p.fp?p.fp.reduce((a,v)=>[a[0]+v[0]/p.fp.length,a[1]+v[1]/p.fp.length],[0,0]):[0,0];BL.push({...p,o,cx:c[0],cz:c[1],y:p.fl})}
const one={A:addBuilding('A')};one.A.visible=false;
/* ------------------------------------------------------------------ ground meshes */
const hideMat=new T.ShaderMaterial({colorWrite:false,vertexShader:'void main(){gl_Position=projectionMatrix*modelViewMatrix*vec4(position,1.);}',fragmentShader:'void main(){gl_FragColor=vec4(0.);}'});
const landMat=new T.ShaderMaterial({lights:true,uniforms:litU({}),vertexShader:`varying vec3 vW,vN;${VERT_SH}
  void main(){vN=normal;${VERT_END}}`,fragmentShader:`precision highp sampler2DArray;uniform sampler2DArray uDetail;varying vec3 vW,vN;${LIGHT}
  void main(){float d=length(vW-cameraPosition);vec3 a=texture(uDetail,vec3(vW.xz*.031,8.)).rgb,b=texture(uDetail,vec3(vW.zx*.0061,4.)).rgb,g=texture(uDetail,vec3(vW.xz*.4,8.)).rgb;float n=a.g*b.g*4.;vec3 c=mix(vec3(.060,.095,.030),vec3(.125,.150,.055),clamp(n*.55,0.,1.))*mix(1.,g.g*2.,.6*exp(-d*.03));
    gl_FragColor=vec4(finish(c*(uSky+uGnd*.2+max(dot(normalize(vN),uSunDir),0.)*sunShadow()*uSun),d),1.);}`});
const land=[],unDelta=q=>{const d=i16(q.y),y=new Float32Array(q.w*q.h);for(let j=0;j<q.h;j++){let a=0;for(let i=0;i<q.w;i++){a+=d[j*q.w+i];y[j*q.w+i]=a/100}}return y};
/* today's ground, dug away only where a floor lies lower than the land */
const GR={};for(const k in H.grade)GR[k]={...H.grade[k],y:unDelta(H.grade[k])};
function gradeAt(k,x,z){const g=GR[k];if(!g)return groundAt(x,z);const u=(x-g.x0)/g.g,v=(z-g.z0)/g.g;if(u<0||v<0||u>=g.w-1||v>=g.h-1)return groundAt(x,z);const i=u|0,j=v|0,a=u-i,b=v-j,o=j*g.w+i,y=g.y;return(y[o]*(1-a)+y[o+1]*a)*(1-b)+(y[o+g.w]*(1-a)+y[o+g.w+1]*a)*b}
function buildLand(k){
  for(const m of land){scene.remove(m);m.geometry.dispose()}land.length=0;const n=GR[k]||GR.new,R=[n.x0,n.x0+(n.w-1)*n.g,n.z0,n.z0+(n.h-1)*n.g];
  const grid=(x0,x1,z0,z1,step,hf,skip,dy)=>{const P=[],N=[],I=[],nx=Math.round((x1-x0)/step),nz=Math.round((z1-z0)/step),e=step/2;
    for(let j=0;j<=nz;j++)for(let i=0;i<=nx;i++){const x=x0+i*step,z=z0+j*step,n=[hf(x-e,z)-hf(x+e,z),step,hf(x,z-e)-hf(x,z+e)],l=Math.hypot(...n);P.push(x,hf(x,z)-dy,z);N.push(n[0]/l,n[1]/l,n[2]/l)}
    for(let j=0;j<nz;j++)for(let i=0;i<nx;i++){if(skip&&skip(x0+(i+.5)*step,z0+(j+.5)*step))continue;const a=j*(nx+1)+i,b=a+1,c=a+nx+1,d=c+1;I.push(a,c,b,b,c,d)}
    const g=new T.BufferGeometry();g.setAttribute('position',new T.Float32BufferAttribute(P,3));g.setAttribute('normal',new T.Float32BufferAttribute(N,3));g.setIndex(I);const m=new T.Mesh(g,hideMat);m.layers.enable(1);m.renderOrder=-10;m.receiveShadow=true;m.frustumCulled=false;scene.add(m);land.push(m)};
  grid(...R,n.g,(x,z)=>gradeAt(k,x,z),null,0);grid(-330,330,-330,330,5,groundAt,(x,z)=>x>R[0]&&x<R[1]&&z>R[2]&&z<R[3],0);grid(G.x0,G.x0+(G.w-1)*5,G.z0,G.z0+(G.h-1)*5,25,groundAt,(x,z)=>Math.abs(x)<300&&Math.abs(z)<300,.8)}
const shade={};
for(const k in H.shade){const q=H.shade[k],b=q.b,t=tex(await pic(q.d,'image/webp')),n=k==='one'?1:2,nx=k==='one'?1:Math.round((b[1]-b[0])/n),nz=k==='one'?1:Math.round((b[3]-b[2])/n),P=[],I=[];
  for(let j=0;j<=nz;j++)for(let i=0;i<=nx;i++){const x=lerp(b[0],b[1],i/nx),z=lerp(b[2],b[3],j/nz);P.push(x,k==='one'?.02:gradeAt(k,x,z),z)}
  for(let j=0;j<nz;j++)for(let i=0;i<nx;i++){const a=j*(nx+1)+i;I.push(a,a+nx+1,a+1,a+1,a+nx+1,a+nx+2)}
  const g=new T.BufferGeometry();g.setAttribute('position',new T.Float32BufferAttribute(P,3));g.setAttribute('normal',new T.Float32BufferAttribute(P.map((v,i)=>i%3===1?1:0),3));g.setIndex(I);const m=new T.Mesh(g,shadeMat(t,b));m.receiveShadow=true;m.frustumCulled=false;m.visible=false;m.renderOrder=2;shade[k]=m;if(k==='one'){m.matrixAutoUpdate=false}scene.add(m)}
/* no-camera view: sky, and the road and sheds that stand there today */
const dome=new T.Mesh(new T.SphereGeometry(3000,32,20),new T.ShaderMaterial({lights:true,uniforms:litU({}),side:T.BackSide,depthTest:false,depthWrite:false,vertexShader:`varying vec3 vD,vW;${VERT_SH}
  void main(){vD=position;${VERT_END}}`,fragmentShader:`varying vec3 vD,vW;${LIGHT}
  void main(){vec3 d=normalize(vD);float s=max(dot(d,uSunDir),0.);vec3 cl=textureLod(uEnv,vec2(atan(d.x,-d.z)*.15915494+.5,(1.5707963-asin(clamp(d.y,-1.,1.)))*.57295780),0.).rgb;gl_FragColor=vec4(finish(mix(skyCol(d),cloudy(d,cl),smoothstep(-.02,.06,d.y))*1.15+uSun*(smoothstep(.99990,.99996,s)*8.+.5*pow(s,700.)),0.),1.);}`}));dome.renderOrder=-20;dome.visible=false;dome.frustumCulled=false;scene.add(dome);
const today=(()=>{const P=[],C=[],I=[],add=(q,c)=>{const n=P.length/3;for(const p of q){P.push(...p);C.push(...c)}for(let i=2;i<q.length;i++)I.push(n,n+i-1,n+i)};
  const strip=(l,w,c,up)=>{for(let i=0;i+1<l.length;i++){const a=l[i],b=l[i+1],L=Math.hypot(b[0]-a[0],b[1]-a[1]),m=Math.max(1,Math.round(L/6)),nx=-(b[1]-a[1])/L*w,nz=(b[0]-a[0])/L*w;for(let k=0;k<m;k++){const p=[lerp(a[0],b[0],k/m),lerp(a[1],b[1],k/m)],q=[lerp(a[0],b[0],(k+1)/m),lerp(a[1],b[1],(k+1)/m)],y=(x,z)=>groundAt(x,z)+up,yp=y(p[0],p[1]),yq=y(q[0],q[1]);add([[p[0]+nx,yp,p[1]+nz],[p[0]-nx,yp,p[1]-nz],[q[0]-nx,yq,q[1]-nz],[q[0]+nx,yq,q[1]+nz]],c)}}};
  for(const[k,l]of H.map.roads)if(k==='primary'){strip(l,3.9,[.11,.11,.115],.35)}else strip(l,k==='track'?1.6:2.6,[.26,.20,.13],.25);
  for(const b of H.map.bld){const y=Math.min(...b.map(p=>groundAt(...p))),h=4;let area=0;b.forEach((p,i)=>{const q=b[(i+1)%b.length];area+=p[0]*q[1]-q[0]*p[1]});const r=area>0?b:[...b].reverse();r.forEach((p,i)=>{const q=r[(i+1)%r.length];add([[p[0],y-1,p[1]],[p[0],y+h,p[1]],[q[0],y+h,q[1]],[q[0],y-1,q[1]]],[.34,.32,.28])});add([...r].reverse().map(p=>[p[0],y+h,p[1]]),[.42,.41,.38])}
  const g=new T.BufferGeometry();g.setAttribute('position',new T.Float32BufferAttribute(P,3));g.setAttribute('color',new T.Float32BufferAttribute(C,3));g.setIndex(I);g.computeVertexNormals();
  const m=new T.Mesh(g,new T.ShaderMaterial({lights:true,side:T.DoubleSide,uniforms:litU({}),vertexShader:`attribute vec3 color;varying vec3 vC,vW,vN;${VERT_SH}
  void main(){vC=color;vN=normal;${VERT_END}}`,fragmentShader:`varying vec3 vC,vW,vN;${LIGHT}
  void main(){vec3 N=normalize(cross(dFdx(vW),dFdy(vW)));gl_FragColor=vec4(finish(vC*(uSky*(.6+.4*N.y)+uGnd*.3+max(dot(N,uSunDir),0.)*uSun),length(vW-cameraPosition)),1.);}`}));m.visible=false;m.frustumCulled=false;scene.add(m);return m})();
/* lines on the real ground for lining up */
const guides=(()=>{const o=new T.Group(),rib=(l,h,c,close)=>{const P=[],I=[],q=close?[...l,l[0]]:l;for(let i=0;i+1<q.length;i++){const a=q[i],b=q[i+1],L=Math.hypot(b[0]-a[0],b[1]-a[1]),m=Math.max(1,Math.round(L/4));for(let k=0;k<=m;k++){const x=lerp(a[0],b[0],k/m),z=lerp(a[1],b[1],k/m),y=groundAt(x,z);P.push(x,y,z,x,y+h,z)}}
    const n=P.length/6;for(let i=0;i+1<n;i++)I.push(i*2,i*2+1,i*2+2,i*2+2,i*2+1,i*2+3);const g=new T.BufferGeometry();g.setAttribute('position',new T.Float32BufferAttribute(P,3));g.setIndex(I);const m=new T.Mesh(g,new T.MeshBasicMaterial({color:c,side:T.DoubleSide,transparent:true,opacity:.95,depthWrite:false}));m.frustumCulled=false;m.renderOrder=5;m.layers.set(1);o.add(m)};
  for(const l of H.map.avenue)rib(l,.14,0xffffff);rib(H.map.wall,1.2,0x7fe3ff);for(const p of[H.map.wall[0]])rib([[p[0]-.15,p[1]],[p[0]+.15,p[1]]],4,0x7fe3ff);for(const b of H.map.near){rib(b,.35,0xffffff,true);for(const p of b)rib([[p[0]-.12,p[1]],[p[0]+.12,p[1]]],3,0xffffff)}rib(H.map.parcel,.7,0xffc21a,true);for(const p of H.map.parcel.filter((p,i,a)=>{const q=a[(i+a.length-1)%a.length],r=a[(i+1)%a.length];return Math.abs(wrap(Math.atan2(p[1]-q[1],p[0]-q[0])-Math.atan2(r[1]-p[1],r[0]-p[0])))>.5}))rib([[p[0]-.15,p[1]],[p[0]+.15,p[1]]],4,0xffc21a);
  o.visible=false;scene.add(o);return o})();

/* ------------------------------------------------------------------ light */
let sunNow={az:0,el:1};
function setLight(){
  const now=Date.now(),l=S.light,day=new Date(now-4*36e5),t=l.mode==='time'?Date.UTC(day.getUTCFullYear(),day.getUTCMonth(),day.getUTCDate())+(l.hour+4)*36e5:now;
  const s=sunAt(t);sunNow=sunAt(now);const cloud=l.mode==='cloud'&&S.bg!=='photo',e=s.el*DEG,hi=smooth(3,38,e),up=smooth(-1.5,6,e),night=1-smooth(-7,2,e);
  const c=cloud?[.0,.0,.0]:[lerp(1.55,1.9,hi)*up,lerp(.86,1.8,hi)*up,lerp(.40,1.63,hi)*up];U.uSun.value.set(...c);
  const k=lerp(cloud?1:lerp(.74,1,hi),.10,night),sk=cloud?[.72*k,.78*k,.84*k]:[.465*k,lerp(.5,.585,hi)*k,lerp(.66,.75,hi)*k];{const a=(sk[0]+sk[1]+sk[2])/3;for(let i=0;i<3;i++)sk[i]=lerp(sk[i],a,.38)}U.uSky.value.set(...sk);
  const g=Math.max(Math.sin(s.el),0);U.uBnc.value=g;const al=S.plan==='here'?[.30,.29,.27]:[.235,.235,.185];U.uGnd.value.set(...[0,1,2].map(i=>al[i]*(sk[i]*.95+c[i]*g*.9)));
  U.uHor.value.set(...(cloud?[.80,.84,.88]:[lerp(1.0,.70,hi),lerp(.72,.83,hi),lerp(.56,.95,hi)]).map(v=>v*lerp(1,.1,night)));U.uHorB.value.set(...(cloud?[.80,.84,.88]:[lerp(.66,.70,hi),lerp(.72,.83,hi),lerp(.86,.95,hi)]).map(v=>v*lerp(1,.1,night)));U.uZen.value.set(...(cloud?[.62,.67,.72]:[lerp(.26,.19,hi),lerp(.36,.36,hi),lerp(.60,.72,hi)]).map(v=>v*lerp(1,.1,night)));U.uGndR.value.set(.10,.12,.06).multiplyScalar(lerp(.35,1,hi));
  // the camera opens up when there is less light: keep a white wall about equally bright by day
  S.lamp=clamp((.44-.45*sk[1])/.19,1,2.2);const wall=(sk[1]*.75+U.uGnd.value.y*.5+c[1]*.35);S.gain=clamp(.95/Math.max(wall,.02),.95,lerp(1.75,1.15,night));
  dirOf(s.az,Math.max(s.el,4*RAD),U.uSunDir.value);fitShadow()}
function fitShadow(){               // the shadow picture covers exactly the buildings that are shown
  const bx=new T.Box3(),d=U.uSunDir.value,v=new T.Vector3();scene.updateMatrixWorld();
  const pts=[];for(const b of[...BL.filter(b=>b.t==='A').map(b=>b.o),one.A])if(b.visible){const q=H.models.A.box;for(let i=0;i<8;i++)pts.push(new T.Vector3(q[i&1][0],q[i>>1&1][1],q[i>>2][2]).applyMatrix4(b.matrix))}
  if(!pts.length)return;pts.forEach(p=>bx.expandByPoint(p));bx.getCenter(v);sun.target.position.copy(v);sun.position.copy(v).addScaledVector(d,400);sun.updateMatrixWorld();sun.target.updateMatrixWorld();
  const c=sun.shadow.camera,m=new T.Matrix4().lookAt(sun.position,v,new T.Vector3(0,1,0)).setPosition(sun.position).invert(),q=new T.Vector3();let a=[1e9,1e9,1e9],z=[-1e9,-1e9,-1e9];for(const p of pts){q.copy(p).applyMatrix4(m);[q.x,q.y,q.z].forEach((t,i)=>{a[i]=Math.min(a[i],t);z[i]=Math.max(z[i],t)})}
  c.left=a[0]-3;c.right=z[0]+3;c.bottom=a[1]-3;c.top=z[1]+3;c.near=Math.max(1,-z[2]-20);c.far=-a[2]+90;c.updateProjectionMatrix();const px=Math.max((c.right-c.left)/3072,(c.top-c.bottom)/3072);sun.shadow.normalBias=clamp(px*1.9,.03,.2);sun.shadow.bias=-.25*px/(c.far-c.near)-.00012;renderer.shadowMap.needsUpdate=true}

/* ------------------------------------------------------------------ what is shown */
const hereMat=new T.Matrix4(),planList=()=>BL.filter(b=>b.plan===(S.plan==='in'?'new':S.plan));
const CTR=H.ctr;
function placeHere(){const h=S.here,a=h.az,r=a+h.turn*RAD,X=new T.Vector3(Math.cos(r),0,Math.sin(r)),Z=new T.Vector3(-Math.sin(r),0,Math.cos(r)),c=new T.Vector3((h.ox||0)+Math.sin(a)*h.dist,0,(h.oz||0)-Math.cos(a)*h.dist);   // the south entrance (+z) faces the viewer
  hereMat.makeBasis(X,new T.Vector3(0,1,0),Z).setPosition(c);shade.one.matrix.copy(hereMat);const p=c.clone().addScaledVector(X,-CTR[0]).addScaledVector(Z,-CTR[1]);hereMat.setPosition(p.x,0,p.z);one.A.matrix.copy(hereMat);S.here.c=[c.x,c.z]}
function show(){
  const ph=S.bg==='photo',here=S.plan==='here',real=!ph&&!here,st=(S.street||S.plan==='in')&&real;
  for(const b of BL)b.o.visible=real&&(b.t==='A'||st)&&(S.bg!=='video'||!S.sensor||S.plan==='in'||!!TK.P.D.on&&!GB.hide&&!S.line);$('stick').hidden=S.plan!=='in';lens();one.A.visible=here&&!ph;U.uClip.value=here?.0:-99;if(here)placeHere();
  shade.new.visible=real&&!st;shade.one.visible=here&&!ph;const sky=S.bg==='sky';dome.visible=sky;today.visible=sky&&!here;for(const m of[shade.new,shade.one])m.material.uniforms.uDark.value=S.bg==='video'?.85:1;
  const key=!real?'':st?'street':'new';if(key&&key!==show.key){show.key=key;buildLand(key)}
  for(const m of land){m.material=sky?landMat:hideMat;m.visible=real&&(sky||S.hills&&S.plan!=='in');m.position.y=sky?-.03:-.06}shade.new.position.y=sky?-.01:-.045;shade.new.matrixWorldNeedsUpdate=true;flatG.visible=here&&sky;
  guides.visible=S.line&&!here&&EX.k!=='road';scene.updateMatrixWorld(true);setLight()}
const flatG=new T.Mesh(new T.CircleGeometry(900,48).rotateX(-Math.PI/2),landMat);flatG.receiveShadow=true;flatG.visible=false;flatG.renderOrder=-10;flatG.position.y=-.02;scene.add(flatG);

/* ------------------------------------------------------------------ direction of the phone */
const hist=[],qx=new T.Quaternion(-Math.SQRT1_2,0,0,Math.SQRT1_2),q0=new T.Quaternion(),eul=new T.Euler(),zee=new T.Vector3(0,0,1),up=new T.Vector3(0,1,0);
let flip=0,upN=0;const scrA=()=>((window.orientation!=null?window.orientation:screen.orientation&&screen.orientation.angle||0)+flip)*RAD;
const devQ=(q,a,b,g,o)=>{eul.set(b,a,-g,'YXZ');return q.setFromEuler(eul).multiply(qx).multiply(q0.setFromAxisAngle(zee,-o))};
const comp={d:[],prog:0,acc:0,bad:0,med:null,lean:0,since:0,n:0};let look={az:0,el:0,on:false};
function onOri(e){if(e.alpha==null||e.beta==null)return;const t=performance.now(),a=e.alpha*RAD,b=e.beta*RAD,g=e.gamma*RAD,q=devQ(new T.Quaternion(),a,b,g,scrA());S.sensor=true;look.on=false;
  // sideways: gravity tells which way round the phone is, whatever the browser reports
  if(S.W>S.H){upN=1-2*(q.x*q.x+q.z*q.z)<-.35?upN+1:0;if(upN>12){upN=0;flip=(flip+180)%360;hist.length=0;TK.tr=null;TK.q=null;return}}
  hist.push({t,q});beO(hist,1);while(hist.length>170)hist.shift();
  if(typeof e.webkitCompassHeading==='number'&&e.webkitCompassHeading>=0&&!absOK)compass(e.webkitCompassHeading*RAD,e.webkitCompassAccuracy,a,b,g)}
let absOK=false,relA=null;
function onAbs(e){if(e.alpha==null||!e.absolute)return;absOK=true;const h=hist[hist.length-1];if(!h){onOri(e);return}compass(-e.alpha*RAD,8,h.a0||0,e.beta*RAD,e.gamma*RAD,true)}
function compass(h,acc,a,b,g,abs){  // only when the phone is tilted so that its top edge and its camera point the same way
  if(acc!=null&&acc<0){comp.bad++;return}comp.bad=0;comp.acc=acc||0;if(b<12*RAD||b>78*RAD||Math.abs(g)>40*RAD)return;
  const q=hist[hist.length-1].q,f=new T.Vector3(0,0,-1).applyQuaternion(q),u=new T.Vector3(0,1,0).applyQuaternion(q0.setFromAxisAngle(zee,scrA()).premultiply(q)),cam=Math.atan2(f.x,-f.z),top=Math.atan2(u.x,-u.z),off=Math.abs(wrap(cam-top))*DEG,t=performance.now();if(!S.yawSrc&&!comp.since)comp.since=t;
  if(off>(S.yawSrc?6:clamp(6+(t-comp.since-2500)/450,6,22))){comp.lean=Math.min(comp.lean+1,60);return}comp.lean=Math.max(0,comp.lean-2);
  comp.d.push(wrap(h+(DECL+CONV)*RAD-(off>6?(cam+wrap(top-cam)/2):top)));comp.n++;if(comp.d.length>60)comp.d.shift();const d=comp.d.slice(-24);if(d.length<12){comp.prog=d.length/12;return}
  const m=d[d.length>>1],s=d.map(v=>wrap(v-m)).sort((x,y)=>x-y),med=wrap(m+s[s.length>>1]),spread=s[Math.floor(s.length*.85)]-s[Math.floor(s.length*.15)];comp.prog=spread<9*RAD?1:.8;
  if(comp.prog<1)return;comp.med=med;comp.since=0;if(!S.yawSrc){S.yaw=S.yawT=wrap(med+(S.fix||0));S.yawSrc=S.fixSrc||'compass';hudT=0}else if(S.yawSrc==='compass')S.yawT=wrap(S.yawT+wrap(med-S.yawT)*.02)}
const cq=new T.Quaternion(),cp=new T.Vector3(),rq=new T.Quaternion(),one1=new T.Vector3(1,1,1),fw=new T.Vector3();
function poseAt(t,q){if(!hist.length)return false;let i=hist.length-1;if(t>=hist[i].t){q.copy(hist[i].q);return true}while(i>0&&hist[i-1].t>t)i--;if(i===0){q.copy(hist[0].q);return true}const a=hist[i-1],b=hist[i];q.copy(a.q).slerp(b.q,(t-a.t)/Math.max(1,b.t-a.t));return true}
function pose(now,dt){
  if(S.bg==='photo')return;if(S.plan==='in'){inPose((S.bg==='video'&&now-vt.t<160?vt.t:now),dt);return}if(tkOn()){if(TK.fz){if(TK.fz.pose)return;TK.fz.pose=1}tkPose();return}
  if(S.sensor&&poseAt((S.bg==='video'&&now-vt.t<160?vt.t:now)-S.delay*1e3,cq)){S.yaw=wrap(S.yaw+wrap(S.yawT-S.yaw)*(1-Math.exp(-dt/.3)));cq.premultiply(rq.setFromAxisAngle(up,-(S.plan==='here'?0:S.yaw)))}
  else cq.setFromEuler(eul.set(look.el,-look.az,0,'YXZ'));
  fw.set(0,0,-1).applyQuaternion(cq);S.az=Math.atan2(fw.x,-fw.z);S.el=Math.asin(clamp(fw.y,-1,1));if(S.pitch&&S.plan!=='here')cq.premultiply(rq.setFromAxisAngle(new T.Vector3(Math.cos(S.az),0,Math.sin(S.az)),S.pitch));
  if(S.plan==='here'){cp.set(0,S.eye,0);if(!S.here.set){S.here.set=true;S.here.az=S.az;show()}}else{const gy=(x,z)=>S.in?WM[13]+floorAt(x,z):groundAt(x,z),p=S.pos,s=p.show||(p.show={x:p.x,z:p.z,y:gy(p.x,p.z)}),k=Math.hypot(p.x-s.x,p.z-s.z)>40?1:1-Math.exp(-dt/.55);s.x+=(p.x-s.x)*k;s.z+=(p.z-s.z)*k;s.y+=(gy(s.x,s.z)-s.y)*(k===1?1:1-Math.exp(-dt/.4));cp.set(s.x,s.y+S.eye,s.z)}
  camera.matrix.compose(cp,cq,one1);camera.updateMatrixWorld(true)}

/* ------------------------------------------------------------------ the tracked world: the camera picture itself holds the showroom in place */
const TK={tr:null,P:new Place.Place(),q:null,p:[0,0],y:null,ok:false,ms:0,n:0,skip:0,hold:false,t:0,had:false,ts:0,lens:0,neg:0};
/* motion events come unevenly: put them back on an even clock */
const beat=()=>{const g=[];let l=0,p=16.4,n=0;return(L,k)=>{const t=performance.now(),d=t-l;if(l&&d>6&&d<60){g.push(d);if(g.length>90)g.shift();if(++n%20===0&&g.length>30)p=[...g].sort((a,b)=>a-b)[g.length>>1]*.985}l=t;for(let i=L.length-2;i>=0;i--){const m=L[i+1].t-p*k;if(L[i].t<=m)break;L[i].t=m}}},beO=beat(),beM=beat();
const mot={a:[],dt:1/60,last:0,walk:false,wt:0,sg:1,flip:1};
function onMot(e){const a=e.acceleration,g=e.accelerationIncludingGravity,h=hist[hist.length-1];if(!a||a.x==null||!h)return;const t=performance.now()/1e3,o=scrA(),c=Math.cos(o),s=Math.sin(o),W=v=>new T.Vector3(v.x*c-v.y*s,v.x*s+v.y*c,v.z).applyQuaternion(h.q);
  if(g&&g.x!=null){const y=W(g).y;mot.sg+=((y<0?-1:1)-mot.sg)*.05}const w=W(a).multiplyScalar((mot.sg<0?-1:1)*mot.flip);if(mot.last)mot.dt+=(Math.min(.05,Math.max(.004,t-mot.last))-mot.dt)*.03;mot.last=t;mot.a.push({t,a:[w.x,w.y,w.z]});beM(mot.a,1e-3);while(mot.a.length>220)mot.a.shift();
  // steps: the phone goes up and down about twice a second
  let n=0,m=0,q=0;for(let i=mot.a.length-1;i>=0&&mot.a[i].t>t-.9;i--){const v=mot.a[i].a[1];n++;m+=v;q+=v*v}if(n>20){const sd=Math.sqrt(Math.max(0,q/n-(m/n)**2));if(sd>.75){mot.walk=true;mot.wt=t}else if(sd<.45&&t-mot.wt>.5)mot.walk=false}}
const accAt=(t0,t1)=>{const L=mot.a,n=L.length,v=[0,0,0],p=[0,0,0];if(n<2||L[n-1].t<t0-.05)return null;let i=n-1,t=t0;while(i>0&&L[i].t>t0)i--;
  while(t<t1){const a=L[i],b=L[i+1],e=b?Math.min(t1,Math.max(b.t,t+1e-4)):t1,d=e-t,w=b&&b.t>a.t,f=w?clamp((t-a.t)/(b.t-a.t),0,1):0,g=w?clamp((e-a.t)/(b.t-a.t),0,1):0;for(let j=0;j<3;j++){const A=a.a[j],B=w?b.a[j]-A:0,x=A+B*f,y=A+B*g;p[j]+=v[j]*d+(2*x+y)/6*d*d;v[j]+=(x+y)/2*d}t=e;if(!b)break;if(e>=b.t)i++}return{v,p}};
const q2m=q=>{const{x,y,z,w}=q;return Float64Array.of(1-2*(y*y+z*z),2*(x*y-z*w),2*(x*z+y*w),2*(x*y+z*w),1-2*(x*x+z*z),2*(y*z-x*w),2*(x*z-y*w),2*(y*z+x*w),1-2*(x*x+y*y))};
const tq=new T.Quaternion(),tm=new T.Matrix4(),sensAt=t=>{poseAt(t*1e3,tq);return q2m(tq)};
const azC=()=>{const C=TK.tr.C;return Math.atan2(-C[2],C[8])};          // how far the tracker has turned the sensor's heading
const tkOn=()=>S.bg==='video'&&!!TK.q;
/* surveyed ground as the tracker sees it: 0 under its start */
function tkGround(){const D=TK.P.D,p=TK.tr.p;if(S.plan!=='new'||!D.on)return null;const c=Math.cos(D.yaw),s=Math.sin(D.yaw),px=p[0],pz=p[2],X=D.x,Z=D.z,f=(x,z)=>groundAt(X+(x-px)*c-(z-pz)*s,Z+(x-px)*s+(z-pz)*c),g0=f(0,0);return(x,z)=>f(x,z)-g0}
function tkNew(w,h,m){const o=TK.tr;if(TK.fov0==null)TK.fov0=[S.fov,S.fovSrc];if(TK.nP===TK.P&&TK.P.hasPos)TK.P.jolt(Math.hypot(m||.5,lensBy()),(m?2:1)*RAD);TK.nP=TK.P;TK.sc=1;TK.acc=null;GB.lk=GB.cap=GB.near=GB.T=null;GB.see=[];const known=S.fovSrc==='measured'||screen.width+'x'+screen.height==='440x956'&&Math.abs(S.fov-74.9)<.1;TK.tr=new Track.Tracker(w,h,Math.max(w,h)/2/Math.tan(S.fov*RAD/2),{sf:known?.02:.06,td:clamp(S.delay,.01,.12),eye:S.eye-.05});if(o)TK.tr.C.set(o.C);tiltTo(TK.tr);TK.last=[0,0,0]}
function tkRestart(){AU.miss=AU.run=0;AU.on=false;ST.i=0;EX.clash=false;GB.n=GB.rej=GB.miss=GB.roofs=0;GB.step=0;GB.h0=0;GB.last=GB.lk=GB.near=GB.T=GB.cap=null;GB.see=[];TK.fz=null;TK.want=false;ST.pt=ST.hit=null;SL.m=null;pt.clear();lo.hidden=true;GB.hand=GB.skip=false;GB.show=0;TK.hold=false;SL.did={};const had=TK.P.fix.length;TK.tr=null;TK.q=null;TK.P=new Place.Place();TK.y=null;TK.cT=0;if(S.pos.src==='map'&&S.pos.has&&!gps.want)TK.P.add({k:'stand',x:S.pos.x,z:S.pos.z,s:2.5});else if(gps.last&&gps.raw&&performance.now()-gps.t<15e3)TK.P.gps(gps.raw[0],gps.raw[1],gps.raw[2],performance.now()/1e3);if(had)toast('Line up again for the exact place.')}
function trackFrame(t){
  const vw=video.videoWidth,vh=video.videoHeight;if(!vw||!vh||video.readyState<2||hist.length<10)return false;const w=vw>vh?384:216,h=vw>vh?216:384;
  if(sm.width!==w||sm.height!==h){sm.width=w;sm.height=h;sx.imageSmoothingQuality='high';TK.tr=null_(w,h)}
  if(!TK.tr)tkNew(w,h);const tr=TK.tr,ts=t/1e3;if(ts<=TK.t+.004)return false;if(hist[hist.length-1].t<t-300)return false;
  // same shape as the camera picture: cut the long side a little if it is not 16:9
  const k=Math.max(w/vw,h/vh),cw=w/k,ch=h/k;try{boothPic(performance.now())}catch(e){GB.pic=null}sx.drawImage(video,(vw-cw)/2,(vh-ch)/2,cw,ch,0,0,w,h);const d=sx.getImageData(0,0,w,h).data;TK.k=k;
  if(++TK.n%5===0){let s=0,n=0;for(let i=0;i<d.length;i+=68){s+=d[i]*.3+d[i+1]*.59+d[i+2]*.11;n++}const m=s/n/255;S.cam=lerp(S.cam,clamp(Math.pow(Math.max(m,.02)/.42,.42),.42,1.12),.2)}
  const c0=performance.now(),P=TK.P,mv=mot.a.length>30&&mot.last>ts-1,walk=mv?mot.walk:false,dt=clamp(ts-TK.t,.004,.25);TK.t=ts;if(tr.f0F==null){tr.f0F=1;tr.f=tr.f0=Math.max(vw,vh)*k/2/Math.tan(S.fov*RAD/2)}
  const ok=tr.step(d,true,sensAt,ts,{still:mv?!walk:null,speed:walk?1.1:0,ground:tkGround(),acc:mv?accAt:null});
  if(!isFinite(tr.p[0]+tr.p[1]+tr.p[2]+tr.f+tr.R.reduce((a,b)=>a+b,0)+tr.C.reduce((a,b)=>a+b,0))){tkRestart();return false}if(tr.lost>120||Math.abs(tr.f/tr.f0-1)>.3){if(tr.lost<=120){[S.fov,S.fovSrc]=TK.fov0;lens()}tkNew(w,h,1.5);return false}
  {const q=tr.rl;if(q&&q.aa>.012&&tr.rho<-.6){if(++TK.neg>25){TK.neg=0;mot.flip*=-1;mot.a.length=0;tr.rl=null}}else if(tr.rho>.3)TK.neg=0}
  TK.ok=ok;TK.walk=walk;if(P.locked!==TK.nl||!TK.acc){TK.nl=P.locked;TK.acc=[0,0]}let mx=tr.p[0]-TK.last[0],mz=tr.p[2]-TK.last[2];
  // since the place was last measured, no more than the way walked since then can be wrong
  if(tr.sj){const a=TK.acc,k=(tr.sc||1)/(TK.sc||1)-1,j=tr.sj;tr.sj=null;if(Math.abs(k)*Math.hypot(a[0],a[1])<Math.hypot(j[0],j[1])){j[0]=k*a[0];j[1]=k*a[1]}mx+=j[0];mz+=j[1]}TK.sc=tr.sc||1;TK.acc[0]+=mx;TK.acc[1]+=mz;P.move(mx,mz,dt,!ok,walk,ts);TK.last=[tr.p[0],tr.p[1],tr.p[2]];
  // compass: only when the phone was held for it
  if(comp.med!=null&&comp.prog>=1&&(!P.hasYaw||performance.now()-(TK.cT||0)>9e3&&comp.n>=30)){P.compass(wrap(comp.med-azC()),comp.acc||14);TK.cT=performance.now();comp.n=0;hudT=0}
  if(!TK.hold)P.show(dt,walk,Math.hypot(...tr.wc));
  const R=tr.R;tm.set(R[0],R[1],R[2],0,R[3],R[4],R[5],0,R[6],R[7],R[8],0,0,0,0,1);(TK.q||(TK.q=new T.Quaternion())).setFromRotationMatrix(tm);TK.p=[tr.p[0],tr.p[1],tr.p[2]];TK.dt=dt;
  const D=P.D;S.yawSrc=P.hasYaw?'track':'';if(P.hasPos){const s=S.pos;s.has=true;s.x=D.on?D.x:P.B.x[0];s.z=D.on?D.z:P.B.x[1];s.src=P.fix.some(f=>f.k==='stand')?'exact':gps.want?'gps':'map';s.acc=P.sp*1.4;s.show={x:s.x,z:s.z,y:groundAt(s.x,s.z)}}
  // the lens, learned from the picture
  const fov=2*Math.atan(Math.max(vw,vh)*k/2/tr.f)*DEG;if(tr.kf.length>5&&tr.bas>30){S.delay=tr.td;if(Math.abs(fov-S.fov)>.02){S.fov=fov;if(tr.fk)S.fovSrc='measured';lens()}if(tr.fk&&performance.now()-TK.lens>4e3){TK.lens=performance.now();mem.set('lens2',{k:screen.width+'x'+screen.height,fov:S.fov,delay:clamp(S.delay,0,.2),src:'measured'})}}
  TK.ms+=(performance.now()-c0-TK.ms)*.05;if(TK.want)grab();try{street(performance.now());booth(performance.now())}catch(e){AU.err=String(e.stack).slice(0,400)}if(S.sunFind)findSun(d,w,h);if(window.__tk)window.__tk(d,w,h);return true}
function null_(w,h){tkNew(w,h);return TK.tr}
/* really standing in the showroom's place: ground floor, or the step one stands on */
const floorAt=(x,z)=>{const[a,b]=toM(x,z),y=footM(a,b,.55,.6);if(y!=null)TK.fl=y;return TK.fl==null?.55:TK.fl};
/* the plaza and the floor lie above or below today's ground: one stands on them, as one will later. 0 where nothing is planned */
const deck=(x,z)=>{const[a,b]=toM(x,z),y=footM(a,b,.15,.45);return y==null?null:WM[13]+y},lift=(x,z)=>{let n=0,y=0;const g=groundAt(x,z);for(const[u,v]of[[0,0],[.4,0],[-.4,0],[0,.4],[0,-.4]]){const d=deck(x+u,z+v);if(d!=null){n++;y+=d-g}}S.up=n>=(S.up?2:4);return S.up?y/n:0};
/* camera of the drawn scene, for the very picture that is shown behind it */
function tkPose(){const D=TK.P.D,here=S.plan==='here';if(here){if(!S.here.set){fw.set(0,0,-1).applyQuaternion(TK.q);S.here.set=true;S.here.az=Math.atan2(fw.x,-fw.z);S.here.ox=TK.p[0];S.here.oz=TK.p[2];TK.y=null;show()}cp.set(TK.p[0],0,TK.p[2]);cq.copy(TK.q)}
  else{cp.set(D.on?D.x:S.pos.x,0,D.on?D.z:S.pos.z);cq.copy(TK.q).premultiply(rq.setFromAxisAngle(up,-D.yaw))}
  const want=(here?0:GB.hide||S.line?groundAt(cp.x,cp.z):S.in?WM[13]+floorAt(cp.x,cp.z):groundAt(cp.x,cp.z)+(S.lift=lift(cp.x,cp.z)))+(here?S.eye:eyeNow(cp.x,cp.z))-TK.p[1];if(TK.y==null||Math.abs(want-TK.y)>8)TK.y=want;else TK.y+=(want-TK.y)*(1-Math.exp(-(TK.dt||.033)/1.1));cp.y=TK.y+TK.p[1];
  fw.set(0,0,-1).applyQuaternion(cq);S.az=Math.atan2(fw.x,-fw.z);S.el=Math.asin(clamp(fw.y,-1,1));camera.matrix.compose(cp,cq,one1);camera.updateMatrixWorld(true)}
/* how far the showroom may be from its true place in the picture, metres */
/* the place was measured in the picture with the lens as it was known then. A lens off by 1 % puts it 1 % of the distance to the booth too near or too far:
   as soon as the lens is learned, the place is put right */
function lensFix(){const k=GB.lk,tr=TK.tr;if(!k||!k.f||!k.T||!tr||!tr.fk||GB.hand)return;const f=tr.f/Math.max(tr.w,tr.h),q=f/k.f-1;const sf=tr.fk?tr.fsd:tr.sf;if(Math.abs(q)<.0015&&k.sf<=sf)return;const a=Math.atan(k.u/k.f),b=Math.atan(k.u/f);
  TK.P.shift(k.b[0]*q,k.b[1]*q,-(b-a));k.b=[k.b[0]*(1+q),k.b[1]*(1+q)];k.f=f;k.sf=Math.min(k.sf,sf);hudT=0}
/* metres along the road that are still open because the lens is not known well */
const lensBy=()=>{const k=GB.lk;return k&&k.sf>.013?k.sf*Math.hypot(k.b[0],k.b[1])*.8:0};
const offBy=()=>{const b=BL[0],p=S.pos,d=Math.max(20,Math.hypot(b.cx-p.x,b.cz-p.z)),P=TK.P;return Math.max(EX.clash?10:.5,1.5*P.seen(b.cx,b.cz)*d,.9*P.sp,lensBy())};
/* ---- the camera picture, drawn in the same canvas */
const bgT=new T.Texture(video);bgT.isVideoTexture=true;bgT.update=()=>{};bgT.generateMipmaps=false;bgT.minFilter=bgT.magFilter=T.LinearFilter;bgT.wrapS=bgT.wrapT=T.ClampToEdgeWrapping;
const bgM=new T.ShaderMaterial({uniforms:{t:{value:bgT},s:{value:new T.Vector2(1,1)}},depthTest:false,depthWrite:false,vertexShader:'uniform vec2 s;varying vec2 v;void main(){v=.5+position.xy*.5*s;gl_Position=vec4(position.xy,1.,1.);}',fragmentShader:'uniform sampler2D t;varying vec2 v;void main(){gl_FragColor=vec4(texture2D(t,v).rgb,1.);}'});
const bgQ=new T.Mesh(new T.PlaneGeometry(2,2),bgM);bgQ.frustumCulled=false;bgQ.renderOrder=-100;bgQ.visible=false;scene.add(bgQ);
const bgO=new T.Mesh(bgQ.geometry,new T.ShaderMaterial({uniforms:{t:bgM.uniforms.t,s:bgM.uniforms.s,a:{value:0}},transparent:true,depthTest:false,depthWrite:false,vertexShader:bgM.vertexShader,fragmentShader:'uniform sampler2D t;uniform float a;varying vec2 v;void main(){gl_FragColor=vec4(texture2D(t,v).rgb,a);}'}));bgO.frustumCulled=false;bgO.renderOrder=1000;bgO.visible=false;scene.add(bgO);
function seeSet(){if(!$('start').hidden)return;const t=S.bg==='video'&&tkOn()&&bgQ.visible,v=S.line?(t?1:Math.min(S.see,.7)):S.see,q=String(t?1:v);bgO.visible=t&&v<.995;bgO.material.uniforms.a.value=1-v;if(gl.style.opacity!==q)gl.style.opacity=q;const b=$('thru'),on=S.see<.7;b.hidden=S.bg!=='video'||S.line;if(b.ariaPressed!==String(on))b.setAttribute('aria-pressed',on)}
function bgFrame(){if(TK.fz){if(TK.fz.bg)return;TK.fz.bg=1}const vw=video.videoWidth,vh=video.videoHeight;if(!vw)return;const k=vw+'x'+vh;if(TK.bg!==k){if(TK.bg)bgT.dispose();TK.bg=k}bgT.needsUpdate=true;const s=Math.max(S.W/vw,S.H/vh);bgM.uniforms.s.value.set(S.W/(vw*s),S.H/(vh*s));bgQ.visible=true}

/* ------------------------------------------------------------------ walking through the rooms */
const WK=(()=>{const w=H.walk;return{...w,d:w.d.map(i16)}})(),WM=(()=>{const m=BL[0].M;return m})();
const toM=(x,z)=>{const a=x-WM[12],b=z-WM[14];return[WM[0]*a+WM[2]*b,WM[8]*a+WM[10]*b]},toW=(x,z)=>[WM[0]*x+WM[8]*z+WM[12],WM[2]*x+WM[10]*z+WM[14]];
/* floor under a place of the model (its own axes), as near as possible to height y; null where one cannot stand */
function footM(x,z,y,step){const i=Math.floor((x-WK.x0)/WK.g),j=Math.floor((z-WK.z0)/WK.g);if(i<0||j<0||i>=WK.w||j>=WK.h)return null;let b=null,bd=step;for(const d of WK.d){const v=d[j*WK.w+i];if(v===-32768)continue;const e=Math.abs(v/100-y);if(e<=bd){bd=e;b=v/100}}return b}
const IN={x:-70.5,z:-26,y:.55,sy:.55,yaw:0,face:null,lp:null,jx:0,jy:0};
const ROOMS=[['Entrance hall',-70.5,-26,.55,-62.5,-62],['Fountain',-62.6,-55.5,.55,-62.5,-66],['Upper floor',-72,-60.5,4.65,-60,-45],['Lower floor',-74,-61,-1.85,-60,-61]];
function goIn(k){const r=ROOMS[k];let b=null,bd=1e9;for(let i=-14;i<=14;i++)for(let j=-14;j<=14;j++){const x=r[1]+i*.15,z=r[2]+j*.15,y=footM(x,z,r[3],.3),d=i*i+j*j;if(y!=null&&d<bd){bd=d;b=[x,z,y]}}if(!b)return;IN.x=b[0];IN.z=b[1];IN.y=IN.sy=b[2];const a=toW(b[0],b[1]),c=toW(r[4],r[5]);IN.face=Math.atan2(c[0]-a[0],-(c[1]-a[1]));IN.lp=null;hudT=0}
/* a step in map axes; walls stop it, along a wall one slides on */
function stepIn(dx,dz){const a=WM[0]*dx+WM[2]*dz,b=WM[8]*dx+WM[10]*dz,n=Math.max(1,Math.ceil(Math.hypot(a,b)/.1));for(let i=0;i<n;i++)for(const[u,v]of[[a/n,b/n],[a/n,0],[0,b/n]]){if(!u&&!v)continue;const y=footM(IN.x+u,IN.z+v,IN.y,.27);if(y!=null){IN.x+=u;IN.z+=v;IN.y=y;break}}}
function inPose(now,dt){const tk=tkOn();if(tk)cq.copy(TK.q);else if(!(S.sensor&&poseAt(now-S.delay*1e3,cq)))cq.setFromEuler(eul.set(look.el,-look.az,0,'YXZ'));
  fw.set(0,0,-1).applyQuaternion(cq);if(IN.face!=null){if(Math.abs(fw.y)<.97){const a=Math.atan2(fw.x,-fw.z);if(!S.sensor&&!tk){look.az=IN.face;look.el=.02;IN.yaw=0;cq.setFromEuler(eul.set(look.el,-look.az,0,'YXZ'))}else IN.yaw=wrap(IN.face-a);IN.face=null}}
  if(S.sensor||tk)cq.premultiply(rq.setFromAxisAngle(up,-IN.yaw));fw.set(0,0,-1).applyQuaternion(cq);S.az=Math.atan2(fw.x,-fw.z);S.el=Math.asin(clamp(fw.y,-1,1));
  if(tk){const p=TK.p;if(IN.lp&&IN.tr===TK.tr&&TK.ok){const dx=p[0]-IN.lp[0],dz=p[2]-IN.lp[2],c=Math.cos(IN.yaw),s=Math.sin(IN.yaw);if(Math.hypot(dx,dz)<.6)stepIn(dx*c-dz*s,dx*s+dz*c)}IN.lp=p;IN.tr=TK.tr}
  const m=Math.hypot(IN.jx,IN.jy);if(m>.12){const v=(m<.8?1.5*m:1.2+(m-.8)*6)*dt/m,c=Math.cos(S.az),s=Math.sin(S.az);stepIn((IN.jx*c-IN.jy*s)*v,(IN.jx*s+IN.jy*c)*v)}
  IN.sy+=(IN.y-IN.sy)*(1-Math.exp(-dt/.12));const w=toW(IN.x,IN.z);cp.set(w[0],WM[13]+IN.sy+S.eye,w[1]);camera.matrix.compose(cp,cq,one1);camera.updateMatrixWorld(true)}
const floorName=()=>IN.y<-1?'lower floor':IN.y>4?'upper floor':IN.y>1?'stairs':'ground floor';
{const s=$('stick'),k=s.firstElementChild;let id=null;const put=e=>{const r=s.getBoundingClientRect(),R=r.width/2-24;let x=(e.clientX-r.left-r.width/2)/R,y=(e.clientY-r.top-r.height/2)/R;const n=Math.hypot(x,y);if(n>1){x/=n;y/=n}IN.jx=x;IN.jy=y;k.style.transform=`translate(${x*R}px,${y*R}px)`},off=()=>{id=null;IN.jx=IN.jy=0;k.style.transform=''};
  s.addEventListener('pointerdown',e=>{e.preventDefault();id=e.pointerId;s.setPointerCapture(id);put(e)});s.addEventListener('pointermove',e=>{if(e.pointerId===id)put(e)});for(const t of['pointerup','pointercancel','lostpointercapture'])s.addEventListener(t,off)}
{const K={},f=()=>{IN.jx=(K.d||K.arrowright?1:0)-(K.a||K.arrowleft?1:0);IN.jy=(K.s||K.arrowdown?1:0)-(K.w||K.arrowup?1:0)};addEventListener('keydown',e=>{if(S.plan!=='in'||e.target.tagName==='INPUT')return;K[e.key.toLowerCase()]=1;f()});addEventListener('keyup',e=>{K[e.key.toLowerCase()]=0;f()})}
ROOMS.forEach((r,i)=>{const b=document.createElement('button');b.type='button';b.textContent=r[0];b.onclick=()=>{goIn(i);closeSheets()};$('rooms').append(b)});

/* ------------------------------------------------------------------ position */
function setPos(x,z,src,acc){if(src==='map'&&S.bg==='video')TK.P.add({k:'stand',x,z,s:2.5});const p=S.pos;p.x=x;p.z=z;p.has=true;p.src=src;p.acc=acc||0;if(src!=='gps')mem.set('pos',[x,z]);inCheck();hudT=0;if(!$('sMap').hidden)mapDraw()}
let gps={on:false,want:true,last:null,v:1e9,t:0,err:''};
function onGPS(p){const c=p.coords,[e,n]=utm(c.latitude,c.longitude),x=e-E0,z=-(n-N0),r=Math.max(3,c.accuracy||20),t=performance.now();gps.on=true;gps.err='';
  const dt=Math.min(20,(t-gps.t)/1e3);gps.t=t;if(!gps.last||Math.hypot(x-gps.last[0],z-gps.last[1])>r*3+25){gps.last=[x,z];gps.v=r*r}else{gps.v+=dt*1.2;const k=gps.v/(gps.v+r*r);gps.last=[gps.last[0]+(x-gps.last[0])*k,gps.last[1]+(z-gps.last[1])*k];gps.v*=1-k}
  gps.raw=[x,z,c.accuracy||20];gps.acc=r;if(tkOn()||TK.tr){if(gps.want)TK.P.gps(x,z,c.accuracy||20,t/1e3-clamp((Date.now()-(p.timestamp||Date.now()))/1e3,0,3));hudT=0}else if(gps.want)setPos(gps.last[0],gps.last[1],'gps',Math.sqrt(gps.v)*1.5)}
const inClaude=!!(window.claude&&window.claude.use);
function startGPS(){if(inClaude||!navigator.geolocation||gps.id!=null)return;try{gps.id=navigator.geolocation.watchPosition(onGPS,e=>{gps.err=e.code===1?'no':'wait';if(e.code===1&&!S.pos.has&&S.plan!=='here'&&S.bg!=='photo')openSheet('Map')},{enableHighAccuracy:true,maximumAge:1000,timeout:20000})}catch{gps.err='no'}}
function inCheck(){const p=S.pos;let b=null;if(S.plan==='in')b=BL[0];else if(S.plan!=='here'&&S.bg!=='photo'){b=planList().find(q=>q.fp&&edgeDist(q.fp,p.x,p.z)<(S.in?1:-1))||null;}
  S.inName=b?'the showroom':'';if(b!==S.in){S.in=b;show()}}
/* ---- what hides what: the booth, the gate and the houses nearby as upright blocks, hills from the survey */
function cuts(p,ax,az,dx,dz){const o=[];for(let i=0,j=p.length-1;i<p.length;j=i++){const a=p[j],b=p[i],ex=b[0]-a[0],ez=b[1]-a[1],D=dx*ez-dz*ex;if(Math.abs(D)<1e-9)continue;const wx=a[0]-ax,wz=a[1]-az,t=(wx*ez-wz*ex)/D,u=(wx*dz-wz*dx)/D;if(t>0&&u>=0&&u<=1)o.push(t)}return o}
const WALL={A:12.6};            // roof edge above the floor
function seen(x,y,z,own){const e=camera.matrixWorld.elements,ax=e[12],ay=e[13],az=e[14],dx=x-ax,dy=y-ay,dz=z-az,L=Math.hypot(dx,dz);
  if(S.hills)for(let i=1;i<26;i++){const t=i/26;if(groundAt(ax+dx*t,az+dz*t)>ay+dy*t+.4)return false}
  for(const b of planList()){if(!b.fp||b===own||b===S.in)continue;const cx=b.cx-ax,cz=b.cz-az,t=(cx*dx+cz*dz)/(L*L);if(t<-.1||t>1.1||Math.hypot(cx-dx*t,cz-dz*t)>16)continue;for(const q of cuts(b.fp,ax,az,dx,dz))if(q<.985&&ay+dy*q<b.y+WALL[b.t])return false}
  return true}
function aimed(){const e=camera.matrixWorld.elements,ax=e[12],ay=e[13],az=e[14],dx=Math.sin(S.az),dz=-Math.cos(S.az),k=Math.tan(clamp(S.el,-1.3,1.3));let best=null,bd=420;
  for(const b of planList()){if(!b.fp||b===S.in)continue;const c=cuts(b.fp,ax,az,dx,dz);if(!c.length)continue;const t=Math.min(...c);if(t<bd&&ay+t*k<b.y+WALL[b.t]+1.5){bd=t;best=b}}
  return best?{b:best,d:bd}:null}

/* ------------------------------------------------------------------ camera picture: brightness, lens and delay measured from the picture itself, sun finder */
const sm=document.createElement('canvas'),sx=sm.getContext('2d',{willReadFrequently:true});let cal=null,lastV=0,vN=0;
const NT=11,newCal=()=>({prev:null,xy:new Float64Array(NT),xx:new Float64Array(NT),yy:new Float64Array(NT),n:0,f:0,k:0,odd:0});cal=newCal();
function prof(d,w,h){const c=new Float32Array(w),r=new Float32Array(h),x0=w*.18|0,x1=w*.82|0,y0=h*.18|0,y1=h*.82|0;for(let y=0;y<h;y++)for(let x=0;x<w;x++){const g=d[(y*w+x)*4+1];if(y>=y0&&y<y1)c[x]+=g;if(x>=x0&&x<x1)r[y]+=g}return[hp(c),hp(r)]}
function hp(a){const n=a.length,k=Math.max(3,Math.round(n/14)),o=new Float32Array(n);let s=0;const p=new Float64Array(n+1);for(let i=0;i<n;i++)p[i+1]=p[i]+a[i];for(let i=0;i<n;i++){const l=Math.max(0,i-k),r=Math.min(n,i+k+1);o[i]=a[i]-(p[r]-p[l])/(r-l)}return o}
function shift(a,b,m){              // how far b moved against a, in pixels
  const n=a.length,co=[];let best=-2,bi=0;for(let s=-m;s<=m;s++){let ab=0,aa=0,bb=0;const l=Math.max(4,s+4),r=Math.min(n-4,n+s-4);for(let i=l;i<r;i++){const u=a[i-s],v=b[i];ab+=u*v;aa+=u*u;bb+=v*v}const c=ab/Math.sqrt(aa*bb+1e-6);co.push(c);if(c>best){best=c;bi=co.length-1}}
  if(best<.86||bi<1||bi>co.length-2)return null;const p=co[bi-1],q=co[bi],r=co[bi+1];return bi-m+.5*(p-r)/(p-2*q+r)}
const qa=new T.Quaternion(),qb=new T.Quaternion();
const vt={t:0,off:1e12,at:0,pic:0,bad:0,try:0,busy:false,ct:-1};       // at: the last sign of life of the camera, pic: the last picture              // time of the camera frame that is on the screen now, on the same clock as the motion sensors
function onFrame(_,meta){
  const w0=performance.now();if(S.bg!=='video')return;if(video.requestVideoFrameCallback)video.requestVideoFrameCallback(onFrame);else{const c=video.currentTime;if(c===vt.ct)return;vt.ct=c}
  if(vt.pic&&w0-vt.pic>1200&&TK.P.hasPos){TK.P.jolt(Math.min(25,1.2*(w0-vt.pic)/1e3),1*RAD);GB.see=[];GB.cap=null}vt.pic=vt.at=w0;vt.bad=0;
  let t=w0;const m=meta&&meta.mediaTime*1e3;if(m>0){const o=w0-m;if(Math.abs(o-vt.off)>400)vt.off=o;vt.off=Math.min(vt.off+.05,o);t=m+vt.off}vt.t=t;
  if(S.sensor){if(TK.ms>26&&(TK.skip^=1))return;try{trackFrame(t)}catch(e){TK.err=String(e);TK.tr=null;TK.q=null}bgFrame();return}bgFrame();
  if(t-lastV<75&&t>=lastV||video.readyState<2)return;lastV=t;vN++;
  const vw=video.videoWidth,vh=video.videoHeight;if(!vw)return;const w=vw>vh?228:128,h=Math.round(w*vh/vw);if(sm.width!==w||sm.height!==h){sm.width=w;sm.height=h;cal=newCal();lens()}
  sx.drawImage(video,0,0,w,h);const d=sx.getImageData(0,0,w,h).data;
  if(vN%5===0){let s=0,n=0;for(let i=0;i<d.length;i+=52){s+=d[i]*.3+d[i+1]*.59+d[i+2]*.11;n++}const m=s/n/255;S.cam=lerp(S.cam,clamp(Math.pow(Math.max(m,.02)/.42,.42),.42,1.12),.2)}
  if(S.sunFind){findSun(d,w,h);return}
  if(!S.sensor||S.fovSrc==='hand')return;const[c,r]=prof(d,w,h),p=cal.prev;cal.prev={t,c,r};if(!p||t-p.t>260)return;if(!poseAt(t,qb)||!poseAt(p.t,qa))return;
  if(qa.angleTo(qb)<.35*RAD||hist[hist.length-1].t<t-120)return;const sX=shift(p.c,c,w*.22|0),sY=shift(p.r,r,h*.16|0);if(sX==null||sY==null)return;
  // points away from the middle move a little more than f*angle: allow for that over the strip that was compared
  const f0=Math.max(w,h)/2/Math.tan(S.fov*RAD/2),gx=1+(.47*w/f0)**2/3,gy=1+(.47*h/f0)**2/3,RX=[],RY=[];
  for(let k=0;k<NT;k++){const o=k*20;poseAt(p.t-o,qa);poseAt(t-o,qb);qa.invert().multiply(qb);const s=qa.w<0?-2:2;RX[k]=qa.x*s*gy;RY[k]=qa.y*s*gx;if(Math.abs(qa.z*s)>.06||Math.hypot(RX[k],RY[k])>.16)return}
  if(Math.max(...RX)-Math.min(...RX)>.09||Math.max(...RY)-Math.min(...RY)>.09)return;
  if(cal.f){const e=Math.hypot(sX-cal.f*RY[cal.k],sY-cal.f*RX[cal.k]);if(e>1.6+.22*Math.hypot(sX,sY)){if(++cal.odd>40)cal=newCal();return}cal.odd=Math.max(0,cal.odd-1)}
  for(let k=0;k<NT;k++){cal.xy[k]+=sX*RY[k]+sY*RX[k];cal.xx[k]+=RY[k]**2+RX[k]**2;cal.yy[k]+=sX*sX+sY*sY}cal.n++;
  if(cal.n>=45&&cal.n%8===0){let b=0,br=0;const R=[];for(let k=0;k<NT;k++){R[k]=cal.xy[k]**2/(cal.xx[k]*cal.yy[k]+1e-9);if(R[k]>br){br=R[k];b=k}}
    const f=cal.xy[b]/cal.xx[b],fov=2*Math.atan(Math.max(w,h)/2/f)*DEG;if(br>.965&&cal.xx[b]*DEG*DEG>120&&fov>44&&fov<116){cal.f=f;cal.k=b;let o=b;if(b>0&&b<NT-1)o+=.5*(R[b-1]-R[b+1])/(R[b-1]-2*R[b]+R[b+1]);const was=S.fov;S.fov=S.fovSrc==='measured'?lerp(S.fov,fov,.4):fov;S.delay=clamp(o*.02,0,.2);S.fovSrc='measured';S.fit=br;mem.set('lens2',{k:screen.width+'x'+screen.height,fov:S.fov,delay:S.delay,src:'measured'});lens();if(Math.abs(was-S.fov)>1.2){const p=cal.prev;cal=newCal();cal.prev=p;return}}
    if(cal.n>400)for(const a of[cal.xy,cal.xx,cal.yy])for(let k=0;k<NT;k++)a[k]*=.5,cal.n=200}}
const sunHit=[];
function findSun(d,w,h){            // brightest round spot whose height above the horizon is right for the sun
  let s=0,cx=0,cy=0;for(let y=0;y<h;y++)for(let x=0;x<w;x++){const i=(y*w+x)*4;if(d[i]>247&&d[i+1]>247&&d[i+2]>235){s++;cx+=x;cy+=y}}
  const P=$('lineP');if(s<4){P.textContent='Point the phone at the sun. Look at the screen, not at the sun.';sunHit.length=0;return}cx/=s;cy/=s;let v=0;for(let y=0;y<h;y++)for(let x=0;x<w;x++){const i=(y*w+x)*4;if(d[i]>247&&d[i+1]>247&&d[i+2]>235)v+=(x-cx)**2+(y-cy)**2}
  const rr=Math.sqrt(v/s),f=Math.max(w,h)/2/Math.tan(S.fov*RAD/2);if(tkOn())qa.copy(TK.q);else poseAt(vt.t-S.delay*1e3,qa);const f2=tkOn()?TK.tr.f:f,r=new T.Vector3((cx+.5-w/2)/f2,-(cy+.5-h/2)/f2,-1).normalize().applyQuaternion(qa),el=Math.asin(r.y),az=Math.atan2(r.x,-r.z);
  if(rr>w*.2||Math.abs(el-sunNow.el)>6*RAD){P.textContent=rr>w*.2?'Too much bright sky. Put the sun in the middle of the picture.':'That bright spot is not the sun. Look for the sun '+Math.round(sunNow.el*DEG)+'° above the horizon.';sunHit.length=0;return}
  sunHit.push(wrap(sunNow.az-az));if(sunHit.length<7){P.textContent='Found the sun. Hold still.';return}const m=sunHit[3],q=sunHit.map(t=>wrap(t-m)).sort((a,b)=>a-b);if(q[6]-q[0]>1.6*RAD){sunHit.shift();return}
  if(tkOn()){TK.P.add({k:'sun',yaw:wrap(m+q[3]),s:.4*RAD});S.sunFind=false;sunHit.length=0;agree(0,'Lined up with the sun.');return}
  S.yawT=S.yaw=wrap(m+q[3]);keepFix('sun');S.sunFind=false;sunHit.length=0;$('sun').hidden=true;toast('Lined up with the sun.')}

/* ------------------------------------------------------------------ labels, arrow, messages */
const tagEl=[];for(let i=0;i<9;i++){const e=document.createElement('div');e.className='tag';e.hidden=true;e.append(document.createElement('b'),document.createElement('span'));$('tags').append(e);tagEl.push(e)}
const hereD=()=>{const c=S.here.c||[0,0],e=camera.matrix.elements;return Math.hypot(c[0]-e[12],c[1]-e[14])};
function anchors(){if(S.plan==='in')return[];if(S.plan==='here'){const c=S.here.c||[0,-S.here.dist];return[{id:'Showroom',x:c[0],z:c[1],y:S.eye+15.5,mid:5,d:Math.max(0,hereD()-28),v:true}]}
  const p=S.pos.show||S.pos;return planList().filter(b=>b.fp).map(b=>{const L=Math.hypot(b.cx-p.x,b.cz-p.z)||1,sx=-(b.cz-p.z)/L*18,sz=(b.cx-p.x)/L*18,a={id:b.id,x:b.cx,z:b.cz,y:b.top+.8,mid:b.y+5,d:Math.max(0,edgeDist(b.fp,p.x,p.z)),b,v:false};if(a.d<420)for(const k of[0,-1,1])if(seen(b.cx+sx*k,b.y+12,b.cz+sz*k,b)){a.v=true;a.x+=sx*k*.7;a.z+=sz*k*.7;break}return a})}
const pv=new T.Vector3(),toScr=(x,y,z)=>{pv.set(x,y,z).applyMatrix4(camera.matrixWorldInverse);const k=pv.z<-.5;pv.applyMatrix4(camera.projectionMatrix);return[(pv.x+1)/2*S.W,(1-pv.y)/2*S.H,k]};
const metres=d=>d<100?Math.round(d)+' m':d<1000?Math.round(d/5)*5+' m':(d/1e3).toFixed(1)+' km';
let AC=[],hudT=0;
function tags(){let n=0;const used=[];if(S.names&&$('start').hidden&&!S.in)for(const a of AC){if(n>=tagEl.length)break;if(a.d>420||a.d<2||!a.v)continue;const[x,y0,k]=toScr(a.x,a.y,a.z);if(!k||x<20||x>S.W-20||y0<-60||y0>S.H-120)continue;const e=tagEl[n],w=Math.max(74,a.id.length*8.4+20);let y=Math.max(y0-44,120);if(used.some(u=>Math.abs(u[0]-x)<(u[2]+w)/2+4&&Math.abs(u[1]-y)<42))continue;used.push([x,y,w]);
    if(e.dataset.k!==a.id+a.m){e.dataset.k=a.id+a.m;e.firstChild.textContent=a.id;e.lastChild.textContent=a.m}e.hidden=false;e.style.transform=`translate(-50%,0) translate(${x.toFixed(1)}px,${y.toFixed(1)}px)`;n++}
  for(;n<tagEl.length;n++)tagEl[n].hidden=true}
function hud(now){
  const live=$('start').hidden;$('bLine').classList.toggle('need',tkOn()&&S.plan==='new'&&TK.P.D.on&&!TK.P.fix.some(f=>f.k!=='stand'||f.s<1)&&!placed()&&!S.line);if(tkOn()){inCheck();if(TK.P.D.on!==TK.had){TK.had=TK.P.D.on;show()}if(S.line&&(EX.k==='road'?!TK.hold:TK.P.fix.length)&&now-(EX.t||0)>1500){EX.t=now;exact()}}AC=anchors();for(const a of AC)a.m=metres(a.d);AC.sort((a,b)=>a.d-b.d);if(!live)return;
  const p=S.pos,here=S.plan!=='new',near=AC[0];let any=false,best=null,bs=1e9;for(const a of AC){const[x,y,k]=toScr(a.x,a.mid||a.y-7,a.z);if(k&&x>-30&&x<S.W+30&&y>-S.H*.2&&y<S.H*1.15){any=true;const c=(Math.abs(x-S.W/2)+40)*(1+a.d/60)*(a.v?1:9);if(c<bs){bs=c;best=a}}}
  const aim=here?null:aimed();if(aim){const a=AC.find(a=>typeof aim.b==='string'?a.id===aim.b:a.b===aim.b);if(a){any=true;best=a.b?a:{...a,m:metres(aim.d)}}}
  const needComp=S.sensor&&!S.yawSrc&&!here,open=!!document.querySelector('.sheet:not([hidden])'),ed=$('edge');
  $('ring').toggleAttribute('hidden',!(needComp&&!gbAsk()&&p.has&&$('sMap').hidden));if(needComp)$('ringP').style.strokeDashoffset=365*(1-comp.prog);
  const gh=gbHint()||kStep()||S.line&&EX.k==='road'&&tkOn()&&S.plan==='new',nr=gh?{x:GATE.booth[0],z:GATE.booth[1],id:'Gate booth',m:metres(gbFar())}:near,ga=gh?Math.abs(wrap(Math.atan2(nr.x-camera.matrix.elements[12],-(nr.z-camera.matrix.elements[14]))-S.az))>22*RAD:false;if((gh?ga:!any&&!S.in&&near&&near.d>=2)&&near&&!needComp&&$('sMap').hidden&&!S.sunFind&&(gh||!S.line&&!linesOn())){const a=wrap(Math.atan2(nr.x-camera.matrix.elements[12],-(nr.z-camera.matrix.elements[14]))-S.az),r=a>0;$('edgeT').textContent=nr.id+', '+nr.m;$('edgeA').style.transform=r?'':'scaleX(-1)';ed.style.flexDirection=r?'row-reverse':'row';ed.style.left=r?'auto':'12px';ed.style.right=r?'12px':'auto';ed.style.top=S.H*.46+'px';ed.hidden=false}else ed.hidden=true;
  if(needComp&&gbAsk())say('Point at the gate booth','Its red roof, with the road in the picture. The page finds your place by itself.');
  else if(needComp&&p.has&&S.W>S.H)say('Hold the phone upright first','It reads the compass upright. Then you can turn it sideways.');
  else if(needComp&&p.has)say(comp.bad>20?'The compass needs a moment':comp.lean>25?'Hold the phone straight':'Tilt the phone down a little',comp.bad>20?'Move the phone in a figure of eight, away from cars and metal.':comp.lean>25?'It leans to one side. Keep it level, tilted as if reading a message.':'As if reading a message, and hold it still. It is reading the compass.');
  else if(S.plan==='in')say('Inside, '+floorName(),S.sensor?(tkOn()?'Walk, or use the round control. ':'Use the round control. ')+'Turn yourself to look around.':'Use the round control. Drag to look around.');
  else if(here)say('Showroom, '+metres(Math.max(0,hereD()-28)),S.sensor?'Slide it with one finger. Up is farther away.':'Drag to look around.');
  else if(vt.bad&&S.bg==='video')say('The camera has stopped',vt.bad>6?'End the call or close the other app, then tap the picture.':'It is being switched on again. Stay where you are.');
  else if(tkOn()&&TK.tr&&TK.tr.lost>40)say('The camera sees too little','Point it at trees, the ground or buildings.');
  else if(gbHint())say(gbSees()?'Booth found, now the road':'First look at the gate booth',gbSees()?'Hold still. Keep both edges of the road in the picture.':'Point the phone at its red roof, with the road in the picture. Then the showroom appears in its place.');
  else if(linesOn()&&!S.line)say('Place found','The yellow lines must lie on the edges of the real road. If not, tap Line up.');
  else if(S.line&&EX.k==='road')say(GB.n?'Found by itself':'Set it by hand',GB.n?'Check: the yellow lines lie on the edges of the road.':'The yellow lines must lie on the real ones.');
  else if(AU.miss>7&&AU.run<4&&TK.P.fix.some(f=>f.k==='line'))say('The street lines may not fit','Open Line up: the white lines must lie on the real ones. If not, tap Start again.');
  else if(!p.has)say('Where are you standing?','Tap Position.');
  else if(near&&near.d>1500)say('You are '+metres(near.d)+' from the site','The showroom only shows when you are near. Tap Position to choose a place on the map.');
  else if(S.in&&S.room)say('You are inside the showroom','For the other floors tap Showroom, then Walk inside.');
  else if(S.in)say('You are at the showroom',srcText());
  else if(Math.abs(S.lift||0)>.35&&!S.line&&placed())say('You are on the future '+(S.lift>0?'plaza':'ground'),'It will lie '+Math.abs(S.lift).toFixed(1)+' m '+(S.lift>0?'above':'below')+' the ground of today. '+srcText());
  else if(near&&near.d<2&&!here)say('You are at the showroom',srcText());
  else if(best)say(best.id+', '+best.m+' away',srcText());else say(S.bg==='sky'?'Standing at the site':'Turn towards the showroom',srcText());
  radar()}
const srcText=()=>{const p=S.pos;if(tkOn()&&TK.P.D.on){const o=offBy();return'Within about '+(o<3?o.toFixed(1):Math.round(o))+' m'+(o>2.2?placed()&&TK.tr&&!TK.tr.fk?'. Turn slowly to the side and back: the page then learns your camera.':gbFar()<130?'. Look at the gate booth again to make it exact.':'. Line up makes it exact.':'')}if(!S.sensor)return'Drag to look around.';return(p.src==='gps'?'GPS ±'+Math.max(3,Math.round(p.acc))+' m':'Place from the map')+(S.yawSrc==='compass'?', compass'+(comp.acc>0?' ±'+Math.round(comp.acc)+'°':''):S.yawSrc==='sun'?', lined up with the sun':S.yawSrc==='hand'?', lined up by hand':'')};

/* ------------------------------------------------------------------ small round map */
const rc=$('radar').firstElementChild,rx=rc.getContext('2d');
function radar(){const p=S.plan==='in'?{x:cp.x,z:cp.z}:S.pos.show||S.pos,here=S.plan==='here',c=here?{x:camera.matrix.elements[12],z:camera.matrix.elements[14]}:p,R=here?130:Math.max(90,Math.min(260,(AC[0]?AC[0].d:0)+90)),k=96/R*.92,x=rx;x.setTransform(1,0,0,1,0,0);x.clearRect(0,0,192,192);x.translate(96,96);const hf=Math.atan(S.W/2/S.f);x.fillStyle='rgba(255,255,255,.17)';x.beginPath();x.moveTo(0,0);x.arc(0,0,96,-Math.PI/2-hf,-Math.PI/2+hf);x.fill();
  x.rotate(-(S.az||0));x.scale(k,k);x.translate(-c.x,-c.z);const poly=(q,f)=>{x.beginPath();q.forEach((v,i)=>x[i?'lineTo':'moveTo'](v[0],v[1]));x.closePath();x.fillStyle=f;x.fill()};
  if(!here){x.strokeStyle='rgba(255,255,255,.35)';x.lineWidth=7;for(const[t,l]of H.map.roads)if(t==='primary'){x.beginPath();l.forEach((v,i)=>x[i?'lineTo':'moveTo'](v[0],v[1]));x.stroke()}for(const b of planList())if(b.fp)poly(b.fp,b===S.in?'#ffb648':'#fff');}
  else{const m=one[S.here.type].matrix.elements,g=(a,b)=>[m[0]*(a+CTR[0])+m[8]*(b+CTR[1])+m[12],m[2]*(a+CTR[0])+m[10]*(b+CTR[1])+m[14]];poly([g(-31,-26),g(31,-26),g(31,24),g(-31,24)],'#fff')}
  x.setTransform(1,0,0,1,96,96);x.fillStyle='#fff';x.beginPath();x.arc(0,0,10,0,TAU);x.fill();x.fillStyle='#2f8cff';x.beginPath();x.arc(0,0,7,0,TAU);x.fill();x.rotate(-(S.az||0));x.fillStyle='#ffb648';x.font='600 22px sans-serif';x.textAlign='center';x.fillText('N',0,-74)}

/* ------------------------------------------------------------------ site map */
const mc=$('map'),mx=mc.getContext('2d'),mv={x:0,z:0,k:1,W:1,H:1,pin:null};
function mapSize(){const b=$('mapbox').getBoundingClientRect(),r=Math.min(devicePixelRatio||1,2.5);if(!b.width)return;mv.W=b.width;mv.H=b.height;mc.width=b.width*r;mc.height=b.height*r;mv.r=r;mapDraw()}
const cont=H.map.contour.map(([l,p])=>({l,p,t:l%10===0})),px2=v=>[(v[0]-mv.x)*mv.k+mv.W/2,(v[1]-mv.z)*mv.k+mv.H/2];
function mapDraw(){const x=mx,r=mv.r||1;x.setTransform(r,0,0,r,0,0);x.fillStyle='#eceee4';x.fillRect(0,0,mv.W,mv.H);const path=(q,c)=>{x.beginPath();for(let i=0;i<q.length;i++){const X=(q[i][0]-mv.x)*mv.k+mv.W/2,Y=(q[i][1]-mv.z)*mv.k+mv.H/2;i?x.lineTo(X,Y):x.moveTo(X,Y)}if(c)x.closePath()};x.lineJoin=x.lineCap='round';
  
  for(const c of cont){if(!c.t&&mv.k<.9)continue;path(c.p);x.strokeStyle=c.t?'#a9b594':'#cbd3bb';x.lineWidth=c.t?1.2:.8;x.stroke()}
  for(const w of[1,0])for(const[k,l]of H.map.roads){const m=k==='primary'?7.8:k==='track'?3.2:5;path(l);x.strokeStyle=w?(k==='primary'?'#8e948f':'#b3b5a8'):(k==='primary'?'#c9cdc8':'#fbfbf6');x.lineWidth=Math.max(k==='primary'?4:2,m*mv.k)+(w?2:0);x.stroke()}
  for(const b of H.map.bld){path(b,1);x.fillStyle='#c3bcae';x.fill();x.strokeStyle='#9b9486';x.lineWidth=.8;x.stroke()}
  
  const pl='new';for(const b of BL)if(b.plan===pl&&b.fp){path(b.fp,1);x.fillStyle='#22302f';x.fill()}path(H.map.wall);x.strokeStyle='#1487a8';x.lineWidth=3;x.stroke();
  const lab=(t,X,Z,o={})=>{const[a,b]=px2([X,Z]);x.save();x.translate(a,b);x.rotate(o.r||0);x.font=(o.w||600)+' '+(o.s||13)+'px -apple-system,"Segoe UI",Roboto,sans-serif';x.textAlign='center';x.textBaseline='middle';x.lineWidth=3.5;x.strokeStyle=o.h||'rgba(243,244,238,.92)';if(o.h!==0)x.strokeText(t,0,0);x.fillStyle=o.c||'#26302f';x.fillText(t,0,0);x.restore()};
  if(mv.k>.75){for(const c of cont)if(c.t&&c.p.length>12){const v=c.p[c.p.length>>1],w=c.p[(c.p.length>>1)+1];let a=Math.atan2(w[1]-v[1],w[0]-v[0]);if(Math.abs(a)>Math.PI/2)a+=Math.PI;lab(c.l+' m',v[0],v[1],{r:a,s:11,w:500,c:'#7d8a68'})}}
  lab('Autopista Puerto Plata – Sosúa',95,-41,{r:.247,s:13});lab('Showroom',BL[0].cx,BL[0].cz,{c:'#fff',h:0,s:mv.k>1.7?15:12});if(mv.k>1.2){lab('Entrance wall',-46,-19,{s:11,c:'#0f6c87'});lab('Solar roof',12,56,{s:11,c:'#6b6353'})}if(mv.k>.7){lab('Substation',179,-23,{s:11,c:'#6b6353'});lab('Hangar',222,-9,{s:11,c:'#6b6353'})}
  const pt=mv.pin||(S.pos.has?S.pos:null);if(pt){const[a,b]=px2([pt.x,pt.z]);if(S.az!=null&&(S.yawSrc||!S.sensor)){const h=Math.atan(S.W/2/S.f);x.fillStyle='rgba(47,140,255,.24)';x.beginPath();x.moveTo(a,b);x.arc(a,b,70,S.az-Math.PI/2-h,S.az-Math.PI/2+h);x.fill()}
    if(!mv.pin&&S.pos.acc){x.fillStyle='rgba(47,140,255,.14)';x.beginPath();x.arc(a,b,S.pos.acc*mv.k,0,TAU);x.fill()}x.fillStyle='#fff';x.beginPath();x.arc(a,b,12,0,TAU);x.fill();x.fillStyle='#2f8cff';x.beginPath();x.arc(a,b,8.5,0,TAU);x.fill()}
  const m=[10,20,50,100,200].find(v=>v*mv.k>58)||200;x.strokeStyle='#26302f';x.lineWidth=2;x.beginPath();x.moveTo(16,mv.H-18);x.lineTo(16+m*mv.k,mv.H-18);x.stroke();x.fillStyle='#26302f';x.font='500 13px -apple-system,"Segoe UI",Roboto,sans-serif';x.textAlign='left';x.fillText(m+' m',16,mv.H-26);x.font='700 14px -apple-system,"Segoe UI",Roboto,sans-serif';x.textAlign='center';x.fillText('N',28,42);x.beginPath();x.moveTo(28,10);x.lineTo(22,26);x.lineTo(34,26);x.closePath();x.fill()}
const mpt=new Map();let mg=null;
mc.addEventListener('pointerdown',e=>{mc.setPointerCapture(e.pointerId);mpt.set(e.pointerId,[e.offsetX,e.offsetY]);mg={moved:mpt.size>1,sx:e.offsetX,sy:e.offsetY}});
mc.addEventListener('pointermove',e=>{const p=mpt.get(e.pointerId);if(!p)return;const n=[e.offsetX,e.offsetY];if(mpt.size===1){if(!mg.moved&&Math.hypot(n[0]-mg.sx,n[1]-mg.sy)<9)return;mg.moved=true;mv.x-=(n[0]-p[0])/mv.k;mv.z-=(n[1]-p[1])/mv.k}else{const o=[...mpt.entries()].find(q=>q[0]!==e.pointerId)[1],d0=Math.hypot(p[0]-o[0],p[1]-o[1]),d1=Math.hypot(n[0]-o[0],n[1]-o[1]);zoom(d1/Math.max(d0,1),(n[0]+o[0])/2,(n[1]+o[1])/2);mg.moved=true}mpt.set(e.pointerId,n);limit();mapDraw()});
const mUp=e=>{if(!mpt.delete(e.pointerId))return;if(e.type==='pointerup'&&mg&&!mg.moved&&!mpt.size){mv.pin={x:(e.offsetX-mv.W/2)/mv.k+mv.x,z:(e.offsetY-mv.H/2)/mv.k+mv.z};mapState();mapDraw()}};mc.addEventListener('pointerup',mUp);mc.addEventListener('pointercancel',mUp);mc.addEventListener('wheel',e=>{e.preventDefault();zoom(Math.exp(-e.deltaY*.0015),e.offsetX,e.offsetY);limit();mapDraw()},{passive:false});
function zoom(f,a,b){const k=clamp(mv.k*f,.35,9),X=(a-mv.W/2)/mv.k+mv.x,Z=(b-mv.H/2)/mv.k+mv.z;mv.k=k;mv.x=X-(a-mv.W/2)/k;mv.z=Z-(b-mv.H/2)/k}
const limit=()=>{mv.x=clamp(mv.x,-700,700);mv.z=clamp(mv.z,-600,600)};
$('mIn').onclick=()=>{zoom(1.5,mv.W/2,mv.H/2);mapDraw()};$('mOut').onclick=()=>{zoom(1/1.5,mv.W/2,mv.H/2);mapDraw()};
const SPOT=H.spot;
for(const[t,x,z]of SPOT){const b=document.createElement('button');b.type='button';b.textContent=t;b.onclick=()=>{mv.pin={x,z};mv.x=x;mv.z=z+20;mv.k=Math.max(mv.k,1.3);mapState();mapDraw()};$('spots').append(b)}
function mapState(){const g=gps.on&&!mv.pin;$('mapH').textContent=g&&gps.want?'You are here':'Where are you standing?';$('mapP').textContent=mv.pin?'Move the map if the blue dot is not exactly where you stand.':g?'From the phone’s GPS, ±'+Math.round(gps.acc)+' m. Tap the map to correct it.':'Tap your place on the map. Pinch to zoom in.';$('mapOK').textContent=mv.pin?'I am here':S.pos.has?'Continue':'Tap the map first';$('mapOK').disabled=!mv.pin&&!S.pos.has}
$('mapOK').onclick=()=>{if(mv.pin){gps.want=false;setPos(mv.pin.x,mv.pin.z,'map',0);const a=anchors().sort((a,b)=>a.d-b.d)[0];if(!S.sensor&&a)look.az=Math.atan2(a.x-mv.pin.x,-(a.z-mv.pin.z));mv.pin=null}closeSheets()};
function parseLL(s){const m=[...s.matchAll(/(\d+(?:\.\d+)?)\s*°\s*(?:(\d+(?:\.\d+)?)\s*['′’]\s*)?(?:(\d+(?:\.\d+)?)\s*["″”]\s*)?\s*([NSEWO])?/gi)];if(m.length>1){const v=m.slice(0,2).map(q=>(+q[1]+(+q[2]||0)/60+(+q[3]||0)/3600)*(/[SWO]/i.test(q[4]||'')?-1:1));return[v[0],-Math.abs(v[1])]}const n=s.match(/-?\d+[.,]\d+/g);return n&&n.length>1?[+n[0].replace(',','.'),-Math.abs(+n[1].replace(',','.'))]:null}
$('paste').onsubmit=e=>{e.preventDefault();const v=parseLL($('ll').value);if(!v||Math.abs(v[0]-LAT)>.6||Math.abs(v[1]-LON)>.6){toast('Those numbers are not near Sosúa. Example: 19.7480, -70.5416');return}const[a,b]=utm(...v);mv.pin={x:a-E0,z:-(b-N0)};mv.x=clamp(mv.pin.x,-700,700);mv.z=clamp(mv.pin.z,-600,600);mv.k=Math.max(mv.k,1.4);$('ll').blur();mapState();mapDraw()};

/* ------------------------------------------------------------------ panels */
const SH={Map:'bMap',Line:'bLine',Light:'bLight',Plan:'bPlan',Info:'',Photo:''};
function closeSheets(){for(const k in SH){$('s'+k).hidden=true;if(SH[k])$(SH[k]).setAttribute('aria-expanded','false')}if(S.line){S.line=false;stUp(false);setTimeout(show,0);S.sunFind=false;$('cross').hidden=true;$('sun').hidden=true;guides.visible=false;seeSet()}mv.pin=null;hudT=0}
function openSheet(k){const was=!$('s'+k).hidden;closeSheets();if(was)return;$('s'+k).hidden=false;if(SH[k])$(SH[k]).setAttribute('aria-expanded','true');
  if(k==='Map'){if(S.plan!=='new'){S.plan='new';show();panel()}const l=planList().filter(b=>b.fp),c=l.flatMap(b=>b.fp).concat(S.pos.has&&Math.hypot(S.pos.x,S.pos.z)<450?[[S.pos.x,S.pos.z]]:H.spot.map(s=>[s[1],s[2]]));$('sMap').offsetHeight;const b=$('mapbox').getBoundingClientRect(),x=c.map(v=>v[0]),z=c.map(v=>v[1]),x0=Math.min(...x)-10,x1=Math.max(...x)+10,z0=Math.min(...z)-12,z1=Math.max(...z)+12;mv.k=clamp(Math.min(b.width/(x1-x0),b.height/(z1-z0)),.4,5);mv.x=(x0+x1)/2;mv.z=(z0+z1)/2;mapState();mapSize()}
  if(k==='Line'){if(S.plan!=='new'||S.bg!=='video'){closeSheets();toast(S.bg!=='video'?'Line up needs the camera picture.':'Line up is for the real place. Choose In its place first.');return}S.line=true;SL.did={};ST.i=stNext();if(EX.k==='road')guess();guides.visible=EX.k!=='road';show();seeSet();$('fov').value=S.fov;S.sunFind=false;exact()}
  if(k==='Plan'||k==='Light')panel()}
for(const k in SH)if(SH[k])$(SH[k]).onclick=()=>openSheet(k);$('radar').onclick=()=>openSheet('Map');$('bInfo').onclick=()=>openSheet('Info');document.querySelectorAll('[data-close]').forEach(b=>b.onclick=closeSheets);
const lineText=()=>'Drag the picture until the lines lie on the real ones. White: painted lines of the Autopista and nearby roofs at ground level. Blue: the white entrance wall, tall at its road end. Yellow: surveyed outline of the showroom.';
const nudgeText=()=>{$('nT').textContent=tkOn()?'Turn a little':S.yawSrc==='sun'?'Lined up with the sun':S.yawSrc==='hand'?'Lined up by hand':S.yawSrc==='compass'?'From the compass':'Turn a little'};
const fovText=()=>{$('fovO').textContent=S.fov.toFixed(0)+'°'};
const keepFix=k=>{S.yawSrc=k;S.fix=comp.med==null?0:wrap(S.yawT-comp.med);S.fixSrc=comp.med==null?'':k};
const turnBy=(a,live)=>{if(tkOn()){const P=TK.P;if(!P.D.on)return;P.D.yaw=wrap(P.D.yaw-a);if(live)TK.hold=true;else P.add({k:'hand',yaw:P.D.yaw,s:.9*RAD,solo:true});exact();return}S.yawT=wrap(S.yawT-a);S.yaw=S.yawT;if(!S.sensor)look.az-=a;keepFix('hand');nudgeText();hudT=0};
$('nL').onclick=()=>nudge(-.3*RAD);$('nR').onclick=()=>nudge(.3*RAD);
$('fov').oninput=e=>{S.fov=+e.target.value;S.fovSrc='hand';mem.set('lens2',{k:screen.width+'x'+screen.height,fov:S.fov,delay:S.delay,src:'hand'});fovText();lens()};

/* ------------------------------------------------------------------ lock to the street: tap its painted edge lines and the ends of the white wall */
const RL=H.road,RMID=[-20,-51],camY=(x,z)=>groundAt(x,z)+S.eye,STEP=[['Red roof','a0',1],['On the kerb','k',1],['White pillar','a2',1],['Highway line',0,2],['Wall, highway end','a1',1],['Highway, far line',1,2]],ST={i:0},FZ=document.createElement('canvas'),fzx=FZ.getContext('2d',{willReadFrequently:true}),lo=$('loupe'),lox=lo.getContext('2d');
const stN=i=>Math.max(TK.P.fix.filter(f=>f.st===i).length,i===0&&GB.n?1:0),stNext=()=>{for(let k=0;k<STEP.length;k++)if(stN(k)<STEP[k][2])return k;return 0};
/* the very picture the tracker used is kept while the finger is down */
function grab(){const vw=video.videoWidth,vh=video.videoHeight;if(FZ.width!==vw||FZ.height!==vh){FZ.width=vw;FZ.height=vh}fzx.drawImage(video,0,0);const s=Math.max(S.W/vw,S.H/vh);TK.fz={R:Float64Array.from(TK.tr.R),f:TK.tr.f/TK.k,s,vw,vh,pose:0,bg:0};TK.want=false;if(ST.pt)aimAt()}
const grey=(x,y,w,h)=>{const d=fzx.getImageData(x,y,w,h).data,g=new Float32Array(w*h);for(let i=0;i<g.length;i++)g[i]=d[i*4]*.3+d[i*4+1]*.59+d[i*4+2]*.11;return g};
/* a painted line close to the finger: bright, narrow, straight */
/* direction in the picture that the known line should have near this spot, from the present place and turn */
function lineDir(L,u,v,z){const b=TK.P.B.x,c=Math.cos(b[2]),s=Math.sin(b[2]),cy=camY(b[0],b[1]),R=z.R,pr=q=>{const dx=q[0]-b[0],dy=q[1]-cy,dz=q[2]-b[1],a=dx*c+dz*s,e=-dx*s+dz*c,k=R[2]*a+R[5]*dy+R[8]*e;return k>-1.5?null:[z.vw/2-z.f*(R[0]*a+R[3]*dy+R[6]*e)/k,z.vh/2+z.f*(R[1]*a+R[4]*dy+R[7]*e)/k]};let bd=1e9,r=null;
  for(let i=0;i+1<L.length;i++)for(let k=0;k<8;k++){const m=t=>L[i].map((w,j)=>lerp(w,L[i+1][j],t)),A=pr(m(k/8)),B=pr(m((k+1)/8));if(!A||!B)continue;const d=Math.hypot((A[0]+B[0])/2-u,(A[1]+B[1])/2-v);if(d<bd){bd=d;r=Math.atan2(B[1]-A[1],B[0]-A[0])}}return bd<z.vw*.6?r:null}
function snapLine(u,v,z,L){const dir=lineDir(L,u,v,z);const n=141,h=70,x0=Math.round(u)-h,y0=Math.round(v)-h;if(x0<0||y0<0||x0+n>z.vw||y0+n>z.vh)return null;const g=grey(x0,y0,n,n),at=(x,y)=>{const i=x|0,j=y|0,a=x-i,b=y-j,k=j*n+i;return(g[k]*(1-a)+g[k+1]*a)*(1-b)+(g[k+n]*(1-a)+g[k+n+1]*a)*b},Rm=Math.min(19,Math.max(8,15/z.s));let best=0,B=null;
  for(let a=0;a<180;a+=5){if(dir!=null){let q=(a*RAD-dir)%Math.PI;q=Math.abs(q);q=Math.min(q,Math.PI-q);if(q>24*RAD)continue}const c=Math.cos(a*RAD),s=Math.sin(a*RAD);for(let o=-Rm;o<=Rm;o+=1)for(const w of[3,6]){let m=0,pos=0;for(let t=-42;t<=42;t+=6){const x=h-s*o+c*t,y=h+c*o+s*t,r=Math.min(at(x,y)-at(x-s*w,y+c*w),at(x,y)-at(x+s*w,y-c*w));m+=clamp(r,-20,30);if(r>2)pos++}m/=15;if(pos<11)continue;const q=m*(1-.35*Math.abs(o)/Rm);if(q>best){best=q;B=[x0+h-s*o,y0+h+c*o,c,s]}}}
  return best>5?B:null}
function aimAt(){const z=TK.fz,p=ST.pt;if(!z||!p)return;let u=(p[0]-S.W/2)/z.s+z.vw/2,v=(p[1]-S.H/2)/z.s+z.vh/2;const ln=typeof STEP[ST.i][1]==='number'?snapLine(u,v,z,RL[STEP[ST.i][1]]):null;ST.hit=ln?[ln[0],ln[1],true]:[u,v,false];
  const W=lo.width,k=3*W/140/z.s,x=lox;x.setTransform(1,0,0,1,0,0);x.fillStyle='#141a1b';x.fillRect(0,0,W,W);const r=W/2/(k*z.s)*z.s/1;x.imageSmoothingEnabled=true;const q=W/k/2;x.drawImage(FZ,u-q,v-q,2*q,2*q,0,0,W,W);x.lineWidth=2*W/140;
  if(ln){const cx=W/2+(ln[0]-u)*k,cy=W/2+(ln[1]-v)*k;x.strokeStyle='#ffb648';x.beginPath();x.moveTo(cx-ln[2]*W,cy-ln[3]*W);x.lineTo(cx+ln[2]*W,cy+ln[3]*W);x.stroke()}x.strokeStyle=ln?'rgba(255,255,255,.7)':'#ffb648';x.beginPath();x.moveTo(W/2-W*.12,W/2);x.lineTo(W/2+W*.12,W/2);x.moveTo(W/2,W/2-W*.12);x.lineTo(W/2,W/2+W*.12);x.stroke();
  const up_=p[1]>210;lo.hidden=false;lo.style.left=clamp(p[0]-70,8,S.W-148)+'px';lo.style.top=(up_?p[1]-190:p[1]+60)+'px'}
const stDown=e=>{if(STEP[ST.i][1]==='k')return;if(!tkOn()||!TK.P.hasPos||!TK.P.hasYaw){toast(!tkOn()?'The page needs the camera and the motion sensors for this.':!TK.P.hasPos?'First the place: wait for GPS or tap Position.':'First tilt the phone down a little, so it can read the compass.');return}ST.pt=[e.clientX,e.clientY];TK.want=true},stMove=e=>{if(ST.pt){ST.pt=[e.clientX,e.clientY];aimAt()}};
function stUp(ok){const z=TK.fz,h=ST.hit;TK.want=false;TK.fz=null;ST.pt=ST.hit=null;lo.hidden=true;if(!ok||!z||!h)return;const x=(h[0]-z.vw/2)/z.f,y=-(h[1]-z.vh/2)/z.f,n=Math.hypot(x,y,1),d=rotV(z.R,[x/n,y/n,-1/n]),i=ST.i,a=STEP[i][1],P=TK.P;if(P.fix.filter(f=>f.st===i).length>=STEP[i][2]){const j=P.fix.findIndex(f=>f.st===i);P.fix.splice(j,1)}
  let g;if(typeof a==='number')g=agree(P.add({k:'line',st:i,d,L:RL[a],cy:camY,mid:RMID,s:(h[2]?.18:.6)*RAD}),stN(i)>=STEP[i][2]?'Street line set.':'Good. Now the same line again, far from the first spot.');
  else{const q=H.aim[+a[1]];if(i===0)GB.n=Math.max(1,GB.n);g=agree(P.add({k:'aim',st:i,x:q[1],z:q[2],az:Math.atan2(d[0],-d[2]),s:Math.hypot(.5*RAD,q[3]/Math.max(4,Math.hypot(q[1]-S.pos.x,q[2]-S.pos.z)))}),STEP[i][0]+' set.')}
  if(g&&stN(i)>=STEP[i][2])ST.i=stNext();exact()}
const rotV=(R,v)=>[R[0]*v[0]+R[1]*v[1]+R[2]*v[2],R[3]*v[0]+R[4]*v[1]+R[5]*v[2],R[6]*v[0]+R[7]*v[1]+R[8]*v[2]];
const stText=()=>{const i=ST.i;return i===1?(stN(1)?'Set. Now turn to the showroom and walk where you like. ':(GB.n?'':'First point the phone at the red-roofed booth. ')+'Look at the gate booth and go to the left side of the road. Stand on the pale kerb there, look at the booth again, then tap the button. '):i===0?(GB.n?'The booth is already recognised. To help it, touch the middle of its red roof. ':'Touch the middle of the red roof of the gate booth. Hold, slide to be exact, then lift. '):i===2?'Touch the foot of the white gate pillar, just right of the booth. ':i===4?'Touch the foot of the white entrance wall at its end near the highway. ':'Only if you stand near the highway: touch its solid white line on the '+(i===5?'far':'near')+' side, one spot near you and one far away. Stay off the road. '};
function onKerb(){const P=TK.P;if(!P.hasPos||!P.hasYaw){toast(P.hasPos?'First tilt the phone down a little, so it can read the compass.':'First the place: wait for GPS.');return}if(!GB.n&&!P.fix.some(f=>f.st===0)){toast('First point the phone at the red-roofed gate booth, until the page says it is recognised.',5200);return}
  const o=Place.onLine(GATE.kerb,P.B.x[0],P.B.x[1]);if(o.d>25){toast('You seem to be '+Math.round(o.d)+' m from that kerb. It runs on the left side of the inner road, below the gate booth.',6000);return}P.fix=P.fix.filter(f=>f.k!=='onl');if(agree(P.add({k:'onl',st:1,L:GATE.kerb,s:.6}),'Place set on the kerb.'))ST.i=1;exact()}
/* ---- the street keeps correcting the place by itself: its lines are looked for again in the picture, close to where they should be */
const SG=document.createElement('canvas'),sgx=SG.getContext('2d',{willReadFrequently:true}),AU={t:0,ok:0,no:0,last:0,run:0,miss:0};
function street(now){const P=TK.P,tr=TK.tr;if(window.noAU||now-AU.t<700||TK.fz||S.plan!=='new'||!P.D.on||!TK.ok||tr.lost||Math.hypot(...tr.wc)>.6||!AU.on&&!(!EX.clash&&P.fix.filter(f=>f.k==='line').length>1&&P.fix.some(f=>f.k==='aim'||f.k==='stand'&&f.s<1)&&offBy()<3.5))return;AU.t=now;AU.on=true;
  const vw=video.videoWidth,vh=video.videoHeight,q=Math.min(1,960/Math.max(vw,vh)),w=Math.round(vw*q),h=Math.round(vh*q),f=tr.f/TK.k*q;let I=null;const b=P.B.x,R=tr.R,c=Math.cos(b[2]),s=Math.sin(b[2]),cy=camY(b[0],b[1]),
  see=(X,Y,Z)=>{const dx=X-b[0],dy=Y-cy,dz=Z-b[1],a=dx*c+dz*s,e=-dx*s+dz*c,p=R[0]*a+R[3]*dy+R[6]*e,r=R[1]*a+R[4]*dy+R[7]*e,z=R[2]*a+R[5]*dy+R[8]*e;return z>-3?null:[w/2-f*p/z,h/2+f*r/z,-z]},F=[];
  for(const L of RL){let run=[],bst=[];for(let i=0;i+1<L.length;i++)for(let k=0;k<16;k++){const t=k/16,A=L[i],B=L[i+1],l=Math.hypot(B[0]-A[0],B[2]-A[2]),X0=lerp(A[0],B[0],t),Z0=lerp(A[2],B[2],t),es=b[8]+b[9]*((X0-RMID[0])*(B[0]-A[0])+(Z0-RMID[1])*(B[2]-A[2]))/l,X=X0-(B[2]-A[2])/l*es,Y=lerp(A[1],B[1],t)+b[7],Z=Z0+(B[0]-A[0])/l*es,p=see(X,Y,Z),m=20;
      if(p&&p[2]<75&&p[0]>m&&p[1]>m&&p[0]<w-m&&p[1]<h-m){const e=see(X-(B[2]-A[2])/l*.075,Y,Z+(B[0]-A[0])/l*.075);run.push([p[0],p[1],Math.hypot(e[0]-p[0],e[1]-p[1])*2])}else run=[];if(run.length>bst.length)bst=run}
    if(bst.length<6)continue;const A=bst[0],B=bst[bst.length-1],len=Math.hypot(B[0]-A[0],B[1]-A[1]);if(len<130*q*vh/960)continue;
    if(!I){if(SG.width!==w||SG.height!==h){SG.width=w;SG.height=h}sgx.drawImage(video,0,0,w,h);const d=sgx.getImageData(0,0,w,h).data;I=new Uint8Array(w*h);for(let i=0;i<I.length;i++)I[i]=(d[i*4]*77+d[i*4+1]*151+d[i*4+2]*28)>>8}
    // even steps along the drawn line, brightness across it
    const n=48,Rg=Math.round(f*1.2*RAD),W=2*Rg+1,T_=new Float32Array(n*W),pt_=[];let j=0,acc=[0];for(let i=1;i<bst.length;i++)acc.push(acc[i-1]+Math.hypot(bst[i][0]-bst[i-1][0],bst[i][1]-bst[i-1][1]));const tot=acc[acc.length-1];
    for(let i=0;i<n;i++){const t=tot*(i+.5)/n;while(j<acc.length-2&&acc[j+1]<t)j++;const k=(t-acc[j])/Math.max(1e-6,acc[j+1]-acc[j]),A=bst[j],B=bst[j+1],l=Math.hypot(B[0]-A[0],B[1]-A[1]),nx=-(B[1]-A[1])/l,ny=(B[0]-A[0])/l,x=lerp(A[0],B[0],k),y=lerp(A[1],B[1],k),wd=lerp(A[2],B[2],k),d=Math.max(2.5,wd*.8+1.5);pt_.push([x,y,nx,ny]);
      const px=o=>{const X=x+nx*o,Y=y+ny*o;if(X<1||Y<1||X>w-3||Y>h-3)return 0;const i=X|0,j=Y|0,a=X-i,b=Y-j,k=j*w+i;return(I[k]*(1-a)+I[k+1]*a)*(1-b)+(I[k+w]*(1-a)+I[k+w+1]*a)*b};for(let o=-Rg;o<=Rg;o++){const m=px(o);T_[i*W+o+Rg]=clamp(Math.min(m-px(o-d),m-px(o+d)),-12,25)}}
    const N2=W*W,sc=new Float32Array(N2);let bs=-99,ba=0,bb=0;for(let a=0;a<W;a++)for(let e=0;e<W;e++){let v=0;for(let i=0;i<n;i++)v+=T_[i*W+Math.round(a+(e-a)*(i+.5)/n)];v/=n;sc[a*W+e]=v;if(v>bs){bs=v;ba=a;bb=e}}
    let s2=-99;for(let a=0;a<W;a++)for(let e=0;e<W;e++)if(Math.max(Math.abs(a-ba),Math.abs(e-bb))>4&&sc[a*W+e]>s2)s2=sc[a*W+e];let hit=0;for(let i=0;i<n;i++)if(T_[i*W+Math.round(ba+(bb-ba)*(i+.5)/n)]>2)hit++;
    AU.last=[+bs.toFixed(1),+s2.toFixed(1),+(hit/n).toFixed(2),ba-Rg,bb-Rg];if(bs<4||bs<s2*1.35||hit<n*.72||ba<2||bb<2||ba>W-3||bb>W-3)continue;
    for(const i of[Math.round(n*.12),Math.round(n*.88)]){const o=ba+(bb-ba)*(i+.5)/n-Rg,g=pt_[i],x=(g[0]+g[2]*o-w/2)/f,y=-(g[1]+g[3]*o-h/2)/f,m=Math.hypot(x,y,1);F.push({k:'line',d:rotV(R,[x/m,y/m,-1/m]),L,cy:camY,mid:RMID,s:.12*RAD})}}
  if(I){if(F.length){AU.run++;AU.miss=0}else AU.miss++}
  if(F.length){if(P.street(F))AU.ok++;else AU.no++}}

/* ------------------------------------------------------------------ the place, found by itself in the camera picture: the red-roofed gate booth,
   both edges of the inner road, the hedge island and the two gate pillars are compared with their measured map (road.js, roadmap.json) */
const GATE=H.gate,GB={t:0,n:0,no:0,miss:0,rej:0,step:0,skip:false,hand:false,hide:false,h0:0,r0:0,roofs:0,see:[],busy:0,id:0,cap:null,show:0,lk:null,cv:document.createElement('canvas')},gbx=GB.cv.getContext('2d',{willReadFrequently:true});
/* red, wide at the bottom, narrow at the top, a white wall under it. returns [left, right, eaves y, top y] of the best one */
function findRoof(d,w,h){for(const k of[.29,.37]){const r=roofAt(d,w,h,k);if(r)return r}return null}
function roofAt(d,w,h,kr){const m=new Uint8Array(w*h);for(let i=0,j=0;i<m.length;i++,j+=4){const r=d[j],g=d[j+1],b=d[j+2];if(r>88&&r-g>r*kr&&r-b>r*(kr-.07)&&Math.abs(g-b)<r*.28)m[i]=1}
  const st=[],out=[];for(let s=0;s<m.length;s++){if(m[s]!==1)continue;let x0=w,x1=0,y0=h,y1=0,n=0;const px=[];st.push(s);m[s]=2;while(st.length){const i=st.pop(),x=i%w,y=i/w|0;px.push(i);n++;if(x<x0)x0=x;if(x>x1)x1=x;if(y<y0)y0=y;if(y>y1)y1=y;for(let a=-2;a<=2;a++)for(let b=-2;b<=2;b++){const X=x+a,Y=y+b;if(X>=0&&Y>=0&&X<w&&Y<h&&m[Y*w+X]===1){m[Y*w+X]=2;st.push(Y*w+X)}}}
    const W=x1-x0+1,Hh=y1-y0+1;if(W<w*.028||W>w*.5||W/Hh<1.5||W/Hh>4||x0<3||x1>w-4||y0<3||n<W*Hh*.34||n>W*Hh*.88)continue;
    const L=new Int32Array(Hh).fill(1e9),R=new Int32Array(Hh).fill(-1);for(const i of px){const x=i%w,y=(i/w|0)-y0;if(x<L[y])L[y]=x;if(x>R[y])R[y]=x}const wid=(a,b)=>{let s=0,k=0;for(let y=a;y<b;y++)if(R[y]>=0){s+=R[y]-L[y]+1;k++}return k?s/k:0},q=Math.max(1,Math.round(Hh/4)),top=wid(0,q)/W,mid=wid(Math.floor(Hh*.4),Math.ceil(Hh*.6))/W,low=[];for(let y=Math.floor(Hh*.5);y<Hh;y++)low.push(R[y]>=0?R[y]-L[y]+1:0);low.sort((a,b)=>b-a);const bot=low[Math.min(low.length-1,2)]/W;if(top>.62||bot<.8||mid<top+.08||bot<mid)continue;
    let wh=0,k=0,red=0;const yb=Math.min(h-1,y1+Math.round(W*.62));for(let y=y1+2;y<yb;y+=1)for(let x=x0+(W>>3);x<x1-(W>>3);x++){const j=(y*w+x)*4,r=d[j],g=d[j+1],b=d[j+2],a=Math.max(r,g,b),c=Math.min(r,g,b);k++;if(c>105&&a-c<60)wh++;if(r-g>r*.29&&r>88)red++}if(!k||wh<k*.16||red>k*.15)continue;
    // the peak lies over the middle
    let tp=0,tn=0;for(let y=0;y<q;y++)if(R[y]>=0){tp+=(L[y]+R[y])/2;tn++}if(Math.abs(tp/tn-(x0+x1)/2)>W*.22)continue;out.push([x0,x1+1,y1,y0,wh/k])}
  out.sort((a,b)=>(b[1]-b[0])*b[4]-(a[1]-a[0])*a[4]);return out.length&&(out.length<2||(out[0][1]-out[0][0])*out[0][4]>1.6*(out[1][1]-out[1][0])*out[1][4])?out[0]:null}
/* one picture: the roof, then the whole place. Runs beside the page, so that the picture never stops */
function roadWork(q,M,gnd){const d=new Uint8ClampedArray(q.d),t0=Date.now(),r=findRoof(d,q.w,q.h),o={id:q.id,roof:r,T:null,fit:null,near:null};const C={R:q.R,f:q.f,w:q.w,h:q.h,k:Math.max(1,q.f/457),sf:q.sf},T=o.T=r?Road.roof(d,q.w,q.h,r):null,I=T||q.near?Road.green(d,q.w,q.h,C.k):null,cut=w=>w&&{p:w.p,L3:w.L3,ok:w.ok,v:w.v,second:w.second||0,left:w.left,right:w.right,h:w.h,s:w.s,o:w.o,sx:w.sx,re:w.re,sh:w.C?Math.sqrt(Math.max(0,w.C[2][2])):.2,ct:w.C&&w.pr?[w.C[4][4],w.C[5][5],w.pr.s[4]]:null};
  if(T)o.fit=cut(Road.find(I,{...C},T,M,gnd,q.eye));if(q.near&&!(o.fit&&o.fit.ok))o.near=cut(Road.near(I,{...C},T,M,gnd,q.near.p,q.near.s,.12));o.ms=Date.now()-t0;return o}
const RW=(()=>{const L={x0:-110,z0:-90,w:171,h:201,y:null};L.y=new Float32Array(L.w*L.h);for(let j=0;j<L.h;j++)for(let i=0;i<L.w;i++)L.y[j*L.w+i]=groundRaw(L.x0+i,L.z0+j);
  const mk=()=>{const L=self.L,gnd=(x,z)=>{const u=Math.min(L.w-1.001,Math.max(0,x-L.x0)),v=Math.min(L.h-1.001,Math.max(0,z-L.z0)),i=u|0,j=v|0,a=u-i,b=v-j,k=j*L.w+i,h=L.y;return(h[k]*(1-a)+h[k+1]*a)*(1-b)+(h[k+L.w]*(1-a)+h[k+L.w+1]*a)*b};return gnd};
  let w=null;try{const src='"use strict";const Road=('+RoadLib+')();'+findRoof+roofAt+roadWork+';let M,gnd;onmessage=e=>{const q=e.data;if(q.L){self.L=q.L;M=Road.prep(q.map);gnd=('+mk+')();return}let o;try{o=roadWork(q,M,gnd)}catch(x){o={id:q.id,err:String(x.stack||x).slice(0,300)}}postMessage(o)}';w=new Worker(URL.createObjectURL(new Blob([src],{type:'text/javascript'})));w.onmessage=e=>roadAnswer(e.data);w.onerror=()=>{RW.w=null;GB.busy=0};w.postMessage({L,map:H.roadmap})}catch(e){w=null}
  return{w,ask(q){if(RW.w){RW.w.postMessage(q,[q.d]);return}let o;try{o=roadWork(q,RM,groundRaw)}catch(x){o={id:q.id,err:String(x)}}setTimeout(()=>roadAnswer(o),0)}}})();
const gbFar=()=>{const p=S.pos;return Math.hypot(GATE.booth[0]-p.x,GATE.booth[1]-p.z)},placed=()=>GB.n>0||GB.hand;
/* take a picture now and then */
const gbCalm=()=>TK.ok&&TK.tr&&!TK.tr.lost&&TK.tr.wc&&Math.hypot(...TK.tr.wc)<=.4;
/* the large picture is taken together with the small one of the tracker, so that both show the same moment */
function boothPic(now){const P=TK.P,tr=TK.tr;GB.pic=null;if(GB.busy&&now-GB.busy<15000||now-GB.t<(placed()&&!GB.near?1700:300)||TK.fz||TK.hold||S.plan!=='new'||!gbCalm())return;if(P.hasPos&&gbFar()>170)return;
  // only when the booth can be in the picture
  const b=P.B.x,R=tr.R;if(placed()&&!GB.near&&P.sy<8*RAD){const want=Math.atan2(GATE.booth[0]-b[0],-(GATE.booth[1]-b[1])),az=Math.atan2(-R[2],R[8])+b[2];if(Math.abs(wrap(want-az))>46*RAD)return}
  const vw=video.videoWidth,vh=video.videoHeight,q=Math.min(1,1100/Math.max(vw,vh)),w=Math.round(vw*q),h=Math.round(vh*q);if(GB.cv.width!==w||GB.cv.height!==h){GB.cv.width=w;GB.cv.height=h}gbx.imageSmoothingQuality='high';gbx.drawImage(video,0,0,w,h);GB.pic={w,h,q}}
function booth(now){const P=TK.P,tr=TK.tr,b=P.B.x,R=tr.R,g=GB.pic;if(!g)return;GB.pic=null;if(!gbCalm()||S.plan!=='new'||TK.fz||TK.hold)return;const{w,h,q}=g,f=tr.f/TK.k*q,d=gbx.getImageData(0,0,w,h).data.buffer;
  GB.t=GB.busy=now;const c=GB.cap={id:++GB.id,tr,p:Array.from(tr.p),R:Array.from(R),B:Array.from(tr.B),f,w,h,sf:tr.fk?tr.fsd:tr.sf,t:now/1e3};let near=null;if(GB.near){const e=eyeY(b[0],b[1]);near={p:[b[0],b[1],e,b[2]],s:GB.near.s}}RW.ask({id:c.id,d,w,h,f,sf:.015,R:c.R,eye:S.eye,near})}
/* the camera sits a little crooked in every phone against its sensors, some tenths of a degree. The tracker learns that by itself, but only once the phone has turned a lot.
   The finder sees it with every picture of the booth: tilt and lean of the camera against the bare sensors go to the tracker as evidence, and are kept for the next visit.
   m: tilt and lean, i: how much is known, 1/rad2 */
const TL={m:[0,0],i:[0,0],k:null};
function tiltTo(tr){const k='tilt'+(Math.round(scrA()*DEG)+360)%360;if(TL.k!==k){TL.k=k;const m=mem.get(k,null),ok=m&&m.length===2&&m.every(v=>Math.abs(v)<.03);TL.m=ok?m.slice():[0,0];TL.i=ok?[1/(.35*RAD)**2,1/(.35*RAD)**2]:[0,0]}if(tr){tr.bz=TL.i[0]>0||TL.i[1]>0?[...TL.m,...TL.i]:null;tr.leanTo()}}
/* p: what the finder found, measured from the pose R of the tracker, held near 0 by its spread s; c: how sure it is with that. B: what the tracker had learned by then */
function tiltLearn(w,B){if(!w.ct||!B)return;const o=[(B[7]-B[5])/2,(B[3]-B[1])/2],top=1/(.2*RAD)**2;for(let k=0;k<2;k++){const c=1/w.ct[k],q=c-1/w.ct[2]**2;if(!(q>1/(3*RAD)**2))continue;const z=o[k]+w.p[4+k]*c/q;if(Math.abs(z)>2.2*RAD)continue;const n=Math.min(q,1/(.35*RAD)**2),I=TL.i[k]+n;TL.m[k]+=(z-TL.m[k])*n/I;TL.i[k]=Math.min(I,top)}tiltTo(TK.tr);mem.set(TL.k,TL.m.map(v=>+v.toFixed(5)))}
/* the answer comes a moment later: carried on to where the phone is now */
function roadAnswer(o){if(o.id===GB.id)GB.busy=0;const c=GB.cap;if(!c||c.id!==o.id||TK.tr!==c.tr||S.plan!=='new'||TK.hold)return;if(o.err){GB.err=o.err;return}const t=performance.now()/1e3,tr=TK.tr,P=TK.P;GB.ms=o.ms;hudT=0;
  if(o.roof){GB.seen=t;if(t-GB.r1>5)GB.roofs=0;GB.r1=t;if(!GB.roofs++)GB.r0=t}else GB.no++;if(o.T)GB.T={T:o.T,c};
  let w=o.fit&&o.fit.ok?o.fit:null,hand=false;if(!w&&GB.near){if(o.near&&o.near.ok){w=o.near;hand=true}else if(++GB.near.n>4)GB.near=null}if(o.fit)GB.last=o.fit;if(!w){if(o.T)GB.miss++;return}
  const yaw=w.p[3],cs=Math.cos(yaw),sn=Math.sin(yaw),go=(p,q)=>{const a=q[0]-p[0],b=q[2]-p[2];return[a*cs-b*sn,a*sn+b*cs]},m=go(c.p,tr.p),e={t,x:w.p[0]+m[0],z:w.p[1]+m[1],yaw,p:Array.from(tr.p)};
  // the first time, and when it does not fit what is known: two pictures must say the same
  GB.see=GB.see.filter(q=>t-q.t<9);const same=hand||GB.see.some(q=>{const m=go(q.p,tr.p);return Math.hypot(q.x+m[0]-e.x,q.z+m[1]-e.z)<1.3&&Math.abs(wrap(q.yaw-yaw))<1.6*RAD});GB.see.push(e);
  const L={x:e.x,z:e.z,yaw,L:w.L3};let ok=false;if(!placed()||hand){if(!same){GB.t=0;return}ok=P.lock({...L,first:true})}else{ok=P.lock(L);if(!ok){GB.rej++;GB.t=0;if(same&&GB.see.length>2)ok=P.lock({...L,first:true})}}
  if(!ok)return;const first=!GB.n;GB.n++;tiltLearn(w,c.B);GB.near=null;GB.hand=false;{const m=Math.max(c.w,c.h);GB.lk={T:!!o.T,h:clamp(w.h,.3,2.2),p1:c.p[1],way:P.way,g:groundAt(w.p[0],w.p[1]),f:c.f/m,sf:o.T?c.sf:0,b:[w.p[0]-GATE.booth[0],w.p[1]-GATE.booth[1]],u:o.T?((o.T.l[0]+o.T.r[0])/2-c.w/2)/m:0}}if(window.__gb)window.__gb(w,e);
  if(o.T){const h=GB.lk.h-(groundAt(e.x,e.z)-GB.lk.g)+(tr.p[1]-c.p[1]),k=tkGround();if(k&&h>.4&&h<2.2){const v=clamp(h-tr.p[1]+k(tr.p[0],tr.p[2]),.4,2.3);tr.ep=tr.ep?tr.ep+(v-tr.ep)*.4:v;tr.es=clamp(Math.hypot(.03,(w.sh||.1)/h),.035,.12)}}
  if(first){GB.step=2;GB.skip=false;TK.y=null;GB.show=t+3.2;toast('Place found. The yellow lines lie on the edges of the road.',3400);show();if(S.line)exact()}}
/* height of the phone over the ground: measured with the place, followed by the tracker, and slowly back to the usual height as one walks on */
const eyeNow=(x,z)=>{const k=GB.lk;if(!k)return S.eye;const a=Math.exp(-Math.max(0,TK.P.way-k.way)/15);return clamp(S.eye+(k.h+(TK.p[1]-k.p1)-(groundAt(x,z)-k.g)-S.eye)*a,.25,2.3)},eyeY=(x,z)=>groundAt(x,z)+eyeNow(x,z);
/* until the place is known the showroom is not drawn near the gate: it would stand several metres wrong */
const gbHint=()=>{const on=tkOn()&&S.plan==='new'&&!placed()&&!GB.skip&&(!S.pos.has||gbFar()<130)&&!TK.P.fix.some(f=>f.k!=='stand'||f.s<1);if(on&&!GB.h0)GB.h0=performance.now();if(!on)GB.h0=0;return on},gbAsk=gbHint;
const gbSees=()=>GB.roofs>1&&performance.now()/1e3-GB.r1<2.5;
/* the measured lines of the road, drawn over everything: they must lie on the real ones */
const roadL=(()=>{const g=new T.Group(),yel=new T.MeshBasicMaterial({color:0xffd21f,side:T.DoubleSide,transparent:true,opacity:.95,depthTest:false,depthWrite:false}),blk=new T.MeshBasicMaterial({color:0x101414,side:T.DoubleSide,transparent:true,opacity:.45,depthTest:false,depthWrite:false}),M=H.roadmap;
  const add=(P,I,m,o)=>{const q=new T.BufferGeometry();q.setAttribute('position',new T.Float32BufferAttribute(P,3));q.setIndex(I);const e=new T.Mesh(q,m);e.frustumCulled=false;e.renderOrder=o;g.add(e)};
  const rib=(L,w,m,o,up)=>{const P=[],I=[],K=[];for(let i=0;i+1<L.length;i++){const n=Math.max(1,Math.ceil(Math.hypot(L[i+1][0]-L[i][0],L[i+1][2]-L[i][2])/.7));for(let k=0;k<n;k++)K.push([0,1,2].map(j=>lerp(L[i][j],L[i+1][j],k/n)))}K.push(L[L.length-1]);K.forEach((q,i)=>{const a=K[Math.max(0,i-1)],b=K[Math.min(K.length-1,i+1)],l=Math.hypot(b[0]-a[0],b[2]-a[2])||1,nx=-(b[2]-a[2])/l*w,nz=(b[0]-a[0])/l*w,y=groundAt(q[0],q[2])+up;P.push(q[0]+nx,y,q[2]+nz,q[0]-nx,y,q[2]-nz);if(i)I.push(2*i-2,2*i-1,2*i,2*i,2*i-1,2*i+1)});add(P,I,m,o)};
  const tube=(A,B,r,m,o)=>{const a=new T.Vector3(...A),b=new T.Vector3(...B),e=new T.Mesh(new T.CylinderGeometry(r,r,a.distanceTo(b),6,1),m);e.position.copy(a).lerp(b,.5);e.quaternion.setFromUnitVectors(new T.Vector3(0,1,0),b.clone().sub(a).normalize());e.renderOrder=o;e.frustumCulled=false;g.add(e)};
  for(const l of M.lines)if(l.k!=='isl')for(const[w,m,o]of[[.15,blk,50],[.075,yel,51]])rib(l.p,w,m,o,l.k==='left'?.08:.03);for(const[w,m,o]of[[.12,blk,50],[.06,yel,51]])rib(M.rim,w,m,o,.12);
  const B=M.booth,n=6,c=k=>[B.x+B.r*Math.cos(k*TAU/n+.35),B.e,B.z+B.r*Math.sin(k*TAU/n+.35)];for(let k=0;k<n;k++)for(const[r,m,o]of[[.075,blk,50],[.04,yel,51]]){tube(c(k),c(k+1),r,m,o);tube(c(k),[B.x,B.t,B.z],r,m,o)}for(const z of M.bars)for(const s of[-1,1])for(const[r,m,o]of[[.05,blk,50],[.028,yel,51]])tube([z[0]+s*z[4]/2*.89,z[1],z[2]-s*z[4]/2*.455],[z[0]+s*z[4]/2*.89,z[3],z[2]-s*z[4]/2*.455],r,m,o);
  g.visible=false;scene.add(g);return g})();
const linesOn=()=>S.bg==='video'&&S.plan==='new'&&TK.P.D.on&&(S.line&&EX.k==='road'||GB.show>performance.now()/1e3&&placed());
/* by hand: take hold of the booth to turn, of the road to move sideways or along it. What the finger holds stays under the finger */
const SL={m:null,did:{}};
function slideStart(x,y){const D=TK.P.D;SL.m=null;SL.x=x;SL.y=y;SL.on=D.on;const b=GATE.booth,s=toScr(b[0],GATE.booth[2]+1.2,b[1]);SL.far=!s[2]||y<s[1]+Math.max(26,S.f*2/Math.max(8,gbFar()))}
function slideBy(dx,dy,x,y){const P=TK.P,D=P.D;if(!D.on)return;if(!SL.m){if(Math.hypot(x-SL.x,y-SL.y)<7)return;SL.m=SL.far?'turn':Math.abs(y-SL.y)>1.6*Math.abs(x-SL.x)?'along':'side'}TK.hold=true;const bx=GATE.booth[0]-D.x,bz=GATE.booth[1]-D.z,L=Math.hypot(bx,bz),a=Math.atan2(bx,-bz);
  if(SL.m==='turn'){D.yaw=wrap(D.yaw-dx/S.f);return}
  // depth of the ground under the finger
  fw.set((x-S.W/2)/S.f,-(y-S.H/2)/S.f,-1).applyQuaternion(cq);const h=cp.y-groundAt(D.x,D.z),t=fw.y<-.02?h/-fw.y:40,d=clamp(t*Math.hypot(fw.x,fw.z),2.2,16);
  if(SL.m==='side'){const v=-dx*d/S.f,nx=-bz/L,nz=bx/L;D.x+=nx*v;D.z+=nz*v}else{const v=clamp(dy*d*d/S.f/Math.max(.5,h),-1.2,1.2);if(L-v>9&&L-v<120){D.x+=bx/L*v;D.z+=bz/L*v}}
  D.yaw=wrap(D.yaw+Math.atan2(GATE.booth[0]-D.x,-(GATE.booth[1]-D.z))-a)}
/* what was set by hand is now as good as a finger is; what was not touched stays as unsure as it was */
function slideEnd(){TK.hold=false;const P=TK.P,D=P.D;if(!SL.m||!D.on)return;SL.did[SL.m]=true;handLock(SL.did);SL.m=null;exact()}
function handLock(did){const P=TK.P,D=P.D,a=Math.atan2(GATE.booth[0]-D.x,-(GATE.booth[1]-D.z)),c=Math.cos(a),n=Math.sin(a),M_=P.B.P,W=Math.round(Math.sqrt(M_.length)),va=c*c*M_[0]+2*c*n*M_[1]+n*n*M_[W+1],vl=n*n*M_[0]-2*c*n*M_[1]+c*c*M_[W+1],e=Math.max(1.6,.055*Math.hypot(GATE.booth[0]-D.x,GATE.booth[1]-D.z)),s=[did.side?.5:clamp(Math.sqrt(va),.5,9),did.along?e:clamp(Math.sqrt(vl),e,9),Math.max(.8*RAD,did.turn||did.side?1*RAD:Math.min(P.sy,9*RAD))],i0=1/s[0]**2,i1=1/s[1]**2;   // across and along the line to the booth; along it the eye sees no better than some 5 % of the distance
  P.lock({x:D.x,z:D.z,yaw:D.yaw,first:true,L:[[c*c*i0+n*n*i1,c*n*(i0-i1),0],[c*n*(i0-i1),n*n*i0+c*c*i1,0],[0,0,1/(s[2]*30)**2]]});GB.hand=true;GB.lk=null;GB.cap=null;GB.see=[];GB.near={n:0,s:[Math.min(1.2,s[0]*1.4),Math.min(1.5,s[1]),1.2*RAD]};GB.t=0}
/* is the drawn booth on the screen, so that one can judge it */
const boothSeen=()=>{const b=GATE.booth,q=toScr(b[0],GATE.booth[2]+1.2,b[1]);return q[2]&&q[0]>-10&&q[0]<S.W+10&&q[1]>0&&q[1]<S.H*.7};
function fits(){if(!TK.P.D.on||!boothSeen()){toast('First point the phone at the red-roofed gate booth, so that you see if the lines fit.',3600);return false}if(!GB.n)handLock({side:true,along:true,turn:true});GB.show=0;return true}
const nudge=a=>{const D=TK.P.D;if(!tkOn()||!D.on)return;D.yaw=wrap(D.yaw-a);SL.m='turn';slideEnd()};
/* a first place from the roof alone: its direction and size, and the middle of the road */
function guess(){const q=GB.T,P=TK.P;if(placed()||!q||q.c.tr!==TK.tr||performance.now()/1e3-q.c.t>8)return;const T=q.T,c=q.c,B=RM.booth,u=RM.dir,ray=p=>{const a=(p[0]-c.w/2)/c.f,b=-(p[1]-c.h/2)/c.f,n=Math.hypot(a,b,1);return rotV(c.R,[a/n,b/n,-1/n])},hz=d=>Math.atan2(d[0],-d[2]),l=hz(ray(T.l)),r=hz(ray(T.r)),aw=wrap(r-l),d=B.r/Math.sin(Math.abs(aw)/2);if(!(d>10&&d<110))return;const b0=(B.x-RM.o[0])*u[0]+(B.z-RM.o[1])*u[1],b1=(B.x-RM.o[0])*u[2]+(B.z-RM.o[1])*u[3],o=4.5,s=b0-Math.sqrt(Math.max(1,d*d-(o-b1)**2)),x=RM.o[0]+u[0]*s+u[2]*o,z=RM.o[1]+u[1]*s+u[3]*o;
  P.lock({x,z,yaw:wrap(Math.atan2(B.x-x,-(B.z-z))-wrap(l+aw/2)),first:true,L:[[.12,0,0],[0,.12,0],[0,0,1/(5*RAD*30)**2]]});TK.y=null}
const roadText=()=>GB.n?'Found by itself from the booth and the road. The yellow lines must lie on the real ones. If they do not, point at the booth again, or drag them. ':TK.P.D.on?'Drag the yellow booth onto the real booth. Then drag the yellow road lines sideways onto both edges of the road. ':'Point the phone at the red-roofed gate booth, with the road in the picture. The page finds the place by itself. ';
/* the card for when the page cannot do it alone */
const kStep=()=>gbHint()&&S.bg==='video'&&!S.line&&(GB.roofs>3&&performance.now()/1e3-GB.r0>9&&gbSees()||performance.now()-GB.h0>32e3);
$('kOk').onclick=()=>{EX.k='road';openSheet('Line')};$('kNo').onclick=()=>{GB.skip=true;hudT=0;show()};
let gbWas=false,lnWas=false;setInterval(()=>{lensFix();const k=kStep(),a=S.plan==='new'&&S.bg==='video'&&gbHint(),l=linesOn();$('kStep').hidden=!k||!!document.querySelector('.sheet:not([hidden])');if(k)$('kStepP').textContent=gbSees()?'The booth is found, but not both edges of the road. Step back or lower the phone a little. Or set it by hand.':'The red-roofed booth is not found yet. Go to the inner road below the gate and point at it. Or set it by hand.';GB.hide=a||l;if(l!==lnWas){lnWas=l;roadL.visible=l;TK.y=null;show();hudT=0}if(GB.hide!==gbWas){gbWas=GB.hide;TK.y=null;show();hudT=0}},200);

/* ------------------------------------------------------------------ make it exact */
const EX={k:'road',i:0};
function crossY(){const r=$('sLine').getBoundingClientRect();return S.W>S.H?S.H*.45:Math.max(90,Math.min(S.H*.42,r.top*.62))}
function exText(){const P=TK.P,n=P.fix.filter(f=>f.k!=='hand').length;return n?'Showroom within about '+offBy().toFixed(offBy()<3?1:0)+' m.':''}
function exact(){const tk=tkOn(),k=EX.k;guides.visible=S.line&&k!=='road'&&(k!=='street'||TK.P.fix.filter(f=>f.k==='line').length>1);$('exSeg').querySelectorAll('button').forEach(b=>b.setAttribute('aria-pressed',String(b.dataset.v===k)));$('handR').hidden=k!=='road';const L=k==='street'?STEP:k==='aim'?H.aim:k==='stand'?H.stand:[];const c=$('picks');c.hidden=!L.length;c.replaceChildren(...L.map((q,i)=>{const b=document.createElement('button');b.type='button';b.textContent=(k==='street'&&stN(i)>=q[2]?'✓ ':'')+q[0];b.setAttribute('aria-pressed',String(i===(k==='street'?ST.i:EX.i)));b.onclick=()=>{if(k==='street')ST.i=i;else EX.i=i;exact()};if(k==='street'&&i===ST.i)setTimeout(()=>{c.scrollLeft=b.offsetLeft-c.offsetLeft-12},0);return b}).slice(k==='street'?2:0));
  $('did').hidden=k==='hand'||k==='street'&&STEP[ST.i][1]!=='k';$('did').textContent=k==='road'?'They fit':k==='aim'?'It is in the cross':k==='stand'?'I am standing there':S.sunFind?'Looking for the sun…':'Find the sun';$('undo').hidden=!TK.P.fix.length;const x=$('cross');x.hidden=k!=='aim';x.style.top=crossY()+'px';
  $('lineP').textContent=(k==='road'?roadText():k==='street'?stText():k==='aim'?'Choose something real that you can see. Put the cross on its foot and tap the button. Two things far apart are best. ':k==='stand'?'Go to one of these points and hold the phone above it. Then aim at the other end of the wall. ':k==='sun'?'Point the phone at the sun. Look at the screen, not at the sun. ':'Drag left or right until the lines lie on the real ones. Blue: white entrance wall. White: road lines and roofs. Yellow: outline of the showroom. ')+exText();if(!tk)$('lineP').textContent='The page needs the camera and the motion sensors for this.';nudgeText();fovText()}
function agree(q,what){const P=TK.P;if(P.fix.some(f=>Math.abs(f.r)>3.2)){const last=P.fix[P.fix.length-1],li=P.fix.some(f=>f.k==='line'&&f!==last);P.undo();EX.clash=true;AU.on=false;toast(li&&last.k!=='line'?'The wall and the street line do not agree. Try this point again. If it happens twice, tap Start again: maybe the other street line was touched.':'That does not agree with the points before. Check the point and try again.',7000);exact();return false}EX.clash=false;toast(what);setTimeout(()=>{if(S.line&&!ST.pt)exact()},1800);exact();hudT=0;return true}
$('exSeg').querySelectorAll('button').forEach(b=>b.onclick=()=>{EX.k=b.dataset.v;EX.i=0;show();S.sunFind=false;$('sun').hidden=true;exact()});
$('did').onclick=()=>{if(!tkOn())return;if(EX.k==='road'){if(!fits())return;closeSheets();toast('Now turn to the showroom.',2600);return}const P=TK.P;if(EX.k==='sun'){if(sunNow.el<4*RAD){toast('The sun is too low. Use the white wall instead.');return}S.sunFind=!S.sunFind;sunHit.length=0;exact();return}
  if(EX.k==='stand'){const q=H.stand[EX.i];gps.want=true;agree(P.add({k:'stand',x:q[1],z:q[2],s:Math.hypot(.35,q[3])}),'Your place is set.');return}
  const q=H.aim[EX.i],R=TK.tr.R,x=0,y=(S.H/2-crossY())/S.f,az=Math.atan2(R[0]*x+R[1]*y-R[2],-(R[6]*x+R[7]*y-R[8]));if(!P.hasPos){toast('First the place: wait for GPS, tap Position or stand on a known point.');return}
  const d=Math.max(4,Math.hypot(q[1]-S.pos.x,q[2]-S.pos.z));agree(P.add({k:'aim',x:q[1],z:q[2],az,s:Math.hypot(.35*RAD,q[3]/d)}),'Lined up with: '+q[0].toLowerCase()+'.')};
$('undo').onclick=()=>{AU.miss=AU.run=0;AU.on=false;TK.P.undo();ST.i=stNext();toast('Last point removed.');exact()};
const readAgain=()=>{S.yawSrc='';comp.d.length=0;comp.prog=0;comp.since=0;comp.lean=0;hudT=0};
$('useComp').onclick=()=>{comp.med=null;readAgain();tkRestart();closeSheets()};
const segs=(id,get,set)=>{$(id).querySelectorAll('button').forEach(b=>b.onclick=()=>{set(b.dataset.v);panel()});segs.l.push(()=>$(id).querySelectorAll('button').forEach(b=>b.setAttribute('aria-pressed',String(b.dataset.v===get()))))};segs.l=[];
segs('planSeg',()=>S.plan,v=>{S.plan=v;S.in=null;if(v==='here')S.here.set=false;if(v==='in')goIn(0);show();inCheck();hudT=0;if(v==='in'){closeSheets();toast(S.bg==='video'?'Look where you walk: the real place is still around you.':'Use the round control to walk.',4500)}if(v==='new'&&TK.P.D.on)TK.y=null;if(v==='new'&&!gps.on)startGPS();if(v==='new'&&!S.sensor&&S.pos.has&&S.bg!=='photo'){const l=anchors().sort((a,b)=>a.d-b.d);if(l.length){const m=l[0];look.az=Math.atan2(m.x-S.pos.x,-(m.z-S.pos.z))}}if(v==='new'&&!S.pos.has&&S.bg!=='photo'&&!gps.on)setTimeout(()=>{if(S.plan==='new'&&!S.pos.has)openSheet('Map')},2500)});
segs('lightSeg',()=>S.light.mode,v=>{S.light.mode=v;setLight()});
const sw=(id,k,f)=>{$(id).onclick=()=>{S[k]=!S[k];f&&f();panel()};segs.l.push(()=>$(id).setAttribute('aria-checked',String(S[k])))};sw('tStreet','street',show);sw('tNames','names');sw('tHills','hills',show);
$('dist').oninput=e=>{hereNow();S.here.dist=+e.target.value;placeHere();fitShadow();panel()};$('turn').oninput=e=>{S.here.turn=+e.target.value;placeHere();fitShadow();panel()};$('see').oninput=e=>{S.see=e.target.value/100;if(S.see>=.7)S.see1=S.see;seeSet();panel()};$('hour').oninput=e=>{S.light.hour=+e.target.value;setLight();panel()};
function panel(){segs.l.forEach(f=>f());const h=S.plan==='here',wi=S.plan==='in';$('distR').hidden=$('turnR').hidden=!h;$('tStreet').hidden=h||wi;$('tNames').hidden=h||wi;$('tHills').hidden=h||wi||S.bg==='sky';$('rooms').hidden=!wi;$('planP').textContent=wi?'Real size, anywhere. Every step you take moves you inside. The round control moves you where there is no room to walk. Choose where to start:':h?'The showroom in front of you at true size, for showing it anywhere. It does not use the real place.':'The showroom at its surveyed place, ground floor 34.85 m above sea level.';
  $('dist').value=S.here.dist;$('distO').textContent=Math.round(S.here.dist)+' m';$('turn').value=S.here.turn;$('turnO').textContent=S.here.turn+'°';$('see').value=S.see*100;$('seeO').textContent=Math.round(S.see*100)+'%';$('hourR').hidden=S.light.mode!=='time';$('hour').value=S.light.hour;const q=S.light.hour;$('hourO').textContent=Math.floor(q)+':'+String(Math.round(q%1*60)).padStart(2,'0');
  $('lightP').textContent=S.light.mode==='now'?(sunNow.el>0?'The sun is '+Math.round(sunNow.el*DEG)+'° above the horizon now. Shadows match it.':'The sun is down. Choose an hour to see the showroom by day.'):S.light.mode==='time'?'Sun and shadows for today’s date at this hour.':'Soft light without sun shadows.'}

/* ------------------------------------------------------------------ fingers on the picture */
const pt=new Map();let pin0=0;
const hereNow=()=>{const h=S.here,c=h.c,e=camera.matrix.elements;if(!c||!tkOn())return;const dx=c[0]-e[12],dz=c[1]-e[14];const a=Math.atan2(dx,-dz);h.turn=Math.round(((h.turn+(h.az-a)*DEG+540)%360-180));h.ox=e[12];h.oz=e[14];h.az=a;h.dist=Math.hypot(dx,dz)};
gl.addEventListener('pointerdown',e=>{if(S.line&&EX.k==='road'&&!pt.size)slideStart(e.clientX,e.clientY);if(S.line&&EX.k==='street'){if(!ST.pt){gl.setPointerCapture(e.pointerId);ST.id=e.pointerId;stDown(e)}return}if(S.plan==='here')hereNow();gl.setPointerCapture(e.pointerId);pt.set(e.pointerId,[e.clientX,e.clientY]);if(!document.querySelector('.sheet:not([hidden])'))return;if(!S.line)closeSheets()});
gl.addEventListener('pointermove',e=>{if(ST.pt){if(e.pointerId===ST.id)stMove(e);return}const p=pt.get(e.pointerId);if(!p||S.bg==='photo')return;const n=[e.clientX,e.clientY],dx=n[0]-p[0],dy=n[1]-p[1];
  if(pt.size===2&&S.line&&!tkOn()){const o=[...pt.entries()].find(q=>q[0]!==e.pointerId)[1],a=Math.hypot(p[0]-o[0],p[1]-o[1]),b=Math.hypot(n[0]-o[0],n[1]-o[1]);const f=S.f*b/Math.max(a,1),vw=S.bg==='video'?video.videoWidth:S.W,vh=S.bg==='video'?video.videoHeight:S.H,s=Math.max(S.W/vw,S.H/vh);S.fov=clamp(2*Math.atan(Math.max(vw,vh)*s/2/f)*DEG,45,115);S.fovSrc='hand';$('fov').value=S.fov;fovText();lens()}
  else if(pt.size===1){const a=dx/S.f,b=dy/S.f;if(S.line&&S.sensor){if(EX.k==='road'&&tkOn())slideBy(dx,dy,n[0],n[1])}else if(S.plan==='in'&&S.sensor){IN.yaw=wrap(IN.yaw-a)}else if(S.plan==='here'&&S.sensor){S.here.az=wrap(S.here.az+a);S.here.dist=clamp(S.here.dist*Math.exp(-dy*.005),45,200);placeHere();fitShadow()}else if(!S.sensor){look.az=wrap(look.az-a);look.el=clamp(look.el+b,-1.3,1.3)}}
  pt.set(e.pointerId,n)});
for(const t of['pointerup','pointercancel','lostpointercapture'])gl.addEventListener(t,e=>{if(ST.pt&&e.pointerId===ST.id){stUp(t==='pointerup');return}pt.delete(e.pointerId);if(TK.hold&&!pt.size)slideEnd()});

/* ------------------------------------------------------------------ switching on */
let perms=null,permOK=false,permMo=false,stream=null,lock=null;
const permRead=async()=>{const a=await perms.state('camera'),b=await perms.state('motion');permOK=a==='granted'&&b==='granted';permMo=b==='granted';return a};
if(inClaude)claude.use('permissions').then(async p=>{perms=p;try{if(p&&p.state){const a=await permRead();if(permOK)$('goT').textContent='Camera allowed. Tap to start';if(a==='unavailable'){$('go').hidden=$('goHere').hidden=true;$('goSky').className='btn main';$('note').classList.add('must');$('note').textContent='The camera does not work inside the Claude app. Copy the link of this page and open it in Safari.'}}}catch{}}).catch(()=>{});
const askMotion=async()=>{const l=[window.DeviceOrientationEvent,window.DeviceMotionEvent].filter(c=>c&&c.requestPermission).map(c=>c.requestPermission());if(!l.length)return true;try{return(await Promise.all(l)).every(r=>r==='granted')}catch{return false}};
function listen(){if(listen.on)return;listen.on=true;addEventListener('deviceorientation',onOri);addEventListener('deviceorientationabsolute',onAbs);addEventListener('devicemotion',onMot)}
const camHelp=e=>{const n=e&&e.name||'';return(n==='NotAllowedError'||n==='SecurityError'?(/iP(hone|ad)/.test(navigator.userAgent)&&!/Safari\//.test(navigator.userAgent)?'This app blocks the camera. Copy the address and open it in Safari.':'The camera is blocked. In Safari tap the page menu beside the address, then Website Settings, and set Camera to Allow. Then reload the page.'):n==='NotReadableError'||n==='AbortError'?'Another app is using the camera. Close it and reload the page.':'The camera did not start. Reload the page in Safari.')+(n?' ('+n+')':'')};
let opening=null;
/* the camera anew, never twice at the same time */
function reopen(){return opening||(opening=(async()=>{try{if(stream)stream.getTracks().forEach(q=>q.stop());await openCamera()}finally{opening=null}})())}
async function openCamera(){if(!navigator.mediaDevices)throw{name:'SecurityError'};stream=await navigator.mediaDevices.getUserMedia({audio:false,video:{facingMode:{ideal:'environment'},width:{ideal:1920},height:{ideal:1080}}});video.srcObject=stream;video.hidden=false;await video.play().catch(()=>{});vt.at=performance.now()}
async function start(mode,here){
  const b=[$('go'),$('goIn'),$('goHere'),$('goSky')];b.forEach(e=>e.disabled=true);let cam=mode==='video',msg='',st='';if(cam)$('goT').textContent='Opening the camera…';
  try{let mot;if(inClaude&&cam&&!permOK&&perms){$('goT').textContent='Allow the camera and motion';try{await perms.request(['camera','motion'])}catch{}try{st=await permRead()}catch{}if(permOK){$('goT').textContent='Camera allowed. Tap to start';return}}
    mot=inClaude&&!cam&&!permMo?Promise.resolve(true):askMotion();if(cam)try{await openCamera()}catch(e){cam=false;msg=e&&e.name==='NotFoundError'?'No camera found here, so this is the land without the camera.':st==='denied'?'The camera is not allowed, so this is the land without the camera. To change it, open the menu beside the page title and choose Permissions.':camHelp(e)}
    const ok=await mot;if(!inClaude||permMo||cam)listen();for(let i=0;i<20&&!S.sensor;i++)await new Promise(r=>setTimeout(r,60));if(!S.sensor&&!ok)msg=msg||'The motion sensors are off, so drag to look around. To use them, reload the page and allow motion.'}
  finally{b.forEach(e=>e.disabled=false)}
  S.bg=cam?'video':'sky';photo.hidden=true;$('start').hidden=true;$('hud').hidden=false;S.plan=here==='in'?'in':here?'here':'new';if(here==='in')goIn(0);if(here)S.here.set=false;video.hidden=!cam;
  if(cam){if(video.requestVideoFrameCallback)video.requestVideoFrameCallback(onFrame);else setInterval(onFrame,80);video.addEventListener('resize',lens);video.addEventListener('loadedmetadata',lens)}
  try{lock=await navigator.wakeLock.request('screen')}catch{}
  if(!here){startGPS();if(!S.pos.has){const p=mem.get('pos',null);if(mode==='sky'||(!cam&&!S.sensor)){setPos(SPOT[0][1],SPOT[0][2],'map',0);look.az=Math.atan2(BL[0].cx-SPOT[0][1],-(BL[0].cz-SPOT[0][2]));look.el=.08}else{if(p)mv.last=p;if(!gps.on)setTimeout(()=>{if(!S.pos.has)openSheet('Map')},inClaude||!navigator.geolocation?0:2500)}}}else look.el=.06;
  lens();show();inCheck();hudT=0;if(msg)toast(msg,9000)}
$('go').onclick=()=>start('video',false);$('goHere').onclick=()=>start('video',true);$('goIn').onclick=()=>start('video','in');$('goSky').onclick=()=>start('sky',false);
setInterval(()=>{const w=performance.now();if(S.bg!=='video'||document.hidden||vt.busy||!vt.at||w-vt.at<3e3||vt.bad>6||w-vt.try<[0,3,7,10,15,20,30][vt.bad]*1e3)return;vt.try=w;vt.bad++;vt.busy=true;hudT=0;
  const t=stream&&stream.getVideoTracks()[0],late=new Promise(o=>setTimeout(o,9e3));Promise.race([vt.bad===1&&t&&t.readyState==='live'&&!t.muted?video.play():reopen(),late]).catch(()=>{}).then(()=>{vt.busy=false;if(vt.bad===3)toast('The camera does not come back. End the call or close the other app.',6000)})},700);
addEventListener('pointerdown',()=>{if(vt.bad>6){vt.bad=1;vt.try=-1e9}},true);
document.addEventListener('visibilitychange',async()=>{if(document.hidden||S.bg!=='video')return;vt.at=performance.now();vt.pic=vt.bad=0;const t=stream&&stream.getVideoTracks()[0];if(!t||t.readyState==='ended'||t.muted)try{await reopen()}catch{}else video.play().catch(()=>{});try{lock=await navigator.wakeLock.request('screen')}catch{}});
document.addEventListener('visibilitychange',()=>{if(document.hidden||S.bg==='photo'||!S.sensor)return;hist.length=0;comp.med=null;readAgain();if(S.bg==='video')tkRestart()});


/* ------------------------------------------------------------------ photo */
let shotBlob=null,dl=null;if(inClaude)claude.use('downloads').then(d=>dl=d).catch(()=>{});
$('thru').onclick=()=>{if(S.see<.7)S.see=S.see1||1;else{S.see1=S.see;S.see=.35}seeSet();panel();toast(S.see<.7?'You see the real ground through the showroom. Tap again for the full picture.':'The showroom is solid again. Look where you walk.',3000)};
$('shot').onclick=async()=>{const r=Math.min(devicePixelRatio||1,3),c=document.createElement('canvas');c.width=S.W*r;c.height=S.H*r;const x=c.getContext('2d');if(S.bg==='video'&&video.videoWidth){const vw=video.videoWidth,vh=video.videoHeight,s=Math.max(c.width/vw,c.height/vh);x.drawImage(video,(c.width-vw*s)/2,(c.height-vh*s)/2,vw*s,vh*s)}
  draw();x.globalAlpha=+gl.style.opacity||1;x.drawImage(gl,0,0,c.width,c.height);const f=$('flash');f.style.transition='none';f.style.opacity=.8;requestAnimationFrame(()=>{f.style.transition='opacity .4s';f.style.opacity=0});
  shotBlob=await new Promise(o=>c.toBlob(o,'image/jpeg',.92));closeSheets();const i=$('phImg');if(i.src)URL.revokeObjectURL(i.src);i.src=URL.createObjectURL(shotBlob);$('phSave').hidden=inClaude&&!dl;$('sPhoto').hidden=false};
$('phSave').onclick=async()=>{const n='Showroom '+new Date().toISOString().slice(0,16).replace('T',' ').replace(':','.')+'.jpg';if(dl){try{await dl.save({filename:n,data:shotBlob});toast('Photo saved.')}catch(e){if(e&&e.code!=='declined')toast('Could not save here. Press and hold the picture to save it.')}return}
  const f=new File([shotBlob],n,{type:'image/jpeg'});if(navigator.canShare&&navigator.canShare({files:[f]})){try{await navigator.share({files:[f]})}catch{}return}const a=document.createElement('a');a.href=URL.createObjectURL(shotBlob);a.download=n;a.click()};

/* ------------------------------------------------------------------ run */
function draw(){if(S.bg!=='video')bgQ.visible=false;seeSet();renderer.render(scene,camera);if(!guides.visible)return;renderer.autoClear=false;renderer.clearDepth();camera.layers.set(1);renderer.render(scene,camera);camera.layers.set(0);renderer.autoClear=true}
photo.decode&&await photo.decode().catch(()=>{});show();panel();let last=performance.now(),lightT=last,ex=1.12;gl.style.opacity=0;requestAnimationFrame(()=>requestAnimationFrame(()=>gl.style.opacity=1));
let seenT=-1;const EXI=1.42;         // brightness inside: always the same, the lamps are on
function frame(now){requestAnimationFrame(frame);if(document.hidden)return;const tn=performance.now();if(S.bg==='video'&&video.requestVideoFrameCallback&&vt.t===seenT&&tn-vt.t<160&&now-last<95)return;seenT=vt.t;const dt=Math.min(.1,(now-last)/1e3);last=now;pose(performance.now(),dt);
  if(now-lightT>6e4){lightT=now;if(S.light.mode==='now')setLight()}deepNow(dt);U.uNear.value=tkOn()&&S.plan==='new'?.78:0;if(U.uNear.value)carFade();else U.uCarK.value.set(1,1);doors(dt);nearSet(BL[0].o,U.uNear.value>0,cp.setFromMatrixPosition(camera.matrixWorld));ex=lerp(ex,S.bg==='video'?S.cam:S.bg==='photo'?1.12:1,.06);U.uExp.value=.62*lerp(ex*(S.gain||1),EXI,S.k);dome.position.setFromMatrixPosition(camera.matrixWorld);
  if(now-hudT>120){hudT=now;hud(now)}draw();tags();
  if(S.line&&S.bg!=='photo'){const d=dirOf(sunNow.az,sunNow.el),e=camera.matrixWorld.elements,[x,y,k]=toScr(e[12]+d.x*1e3,e[13]+d.y*1e3,e[14]+d.z*1e3),s=$('sun');s.hidden=!k||sunNow.el<2*RAD||S.bg!=='video'||EX.k!=='sun';s.style.transform=`translate(${x}px,${y}px)`}}
/* behind the start page everything is drawn once in every way it will be needed: nothing is left to prepare during the walk */
function warm(){const t0=performance.now(),all=[];scene.traverse(e=>{all.push([e,e.visible,e.frustumCulled]);e.visible=true;e.frustumCulled=false});for(const q of NEARBY)q.warm();const un=U.uNear.value;U.uNear.value=.78;camera.layers.enable(1);
  for(const v of[0,1]){for(const k in MOD){const q=MOD[k];for(const[e,i]of q.swap)e.material=i?(v?q.far2:q.two):(v?q.far:q.mat)}renderer.render(scene,camera)}
  camera.layers.set(0);U.uNear.value=un;for(const k in MOD)MOD[k].v=-1;nearOn=null;for(const[e,v,f]of all){e.visible=v;e.frustumCulled=f}for(const q of NEARBY)q.geo.forEach(g=>g.setDrawRange(0,0));renderer.shadowMap.needsUpdate=true;S.warm=performance.now()-t0}
try{warm()}catch(e){console.error(e)}
requestAnimationFrame(frame);for(const i of['go','goIn','goHere','goSky'])$(i).disabled=false;if($('goT').textContent.startsWith('Loading'))$('goT').textContent='Turn on the camera';
})().catch(e=>{console.error(e);const n=document.getElementById('note');if(n)n.classList.add('must');if(n)n.textContent=e&&e.net?'The showroom did not arrive. Check the signal and open the page again.':'The 3D showroom could not open on this phone. Update iOS to 16.4 or newer and open the page again in Safari. Reason: '+(e&&e.message||e)+'.';for(const i of['go','goHere','goSky']){const b=document.getElementById(i);if(b)b.hidden=true}});
