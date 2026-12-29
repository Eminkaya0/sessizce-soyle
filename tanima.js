// Dudak noktalarından kelime tanıma. cekirdek.py içindeki ozellik() ile aynı hesap; sınıflama burada "en benzer kayıtlar".
export const DUDAK=[61,146,91,181,84,17,314,405,321,375,291,409,270,269,267,0,37,39,40,185,78,95,88,178,87,14,317,402,318,324,308,415,310,311,312,13,82,81,80,191];
export const CENE=[152,148,377,176,400,150,379], YANAK=[50,280,205,425,57,287], SABIT=[33,133,263,362,168,6,197,195,10,151,9,8];
export const SEC=[...DUDAK,...CENE,...YANAK,...SABIT], NS=SEC.length, NA=NS-SABIT.length, ND=DUDAK.length, NC=CENE.length, SURE=2;
export const KOMUT={kaydet:"Kaydet",hatirla:"Hatırla",dur:"Dur",devam:"Devam",kapat:"Kapat",bune:"Bu ne",notal:"Not al",ozetle:"Özetle"};
const KALIP=[[-4.4459,-2.664,-3.1734],[-1.8564,-2.5852,-3.7579],[4.4459,-2.664,-3.1734],[1.8564,-2.5852,-3.7579],[0,-3.271,-5.236],[0,-2.4733,-5.7886],[0,-1.7284,-6.3168],[0,-1.0594,-6.7746],[0,-8.2618,-4.4815],[0,-6.5454,-5.0273],[0,-4.886,-5.3853],[0,-4.019,-5.2848]];
const ort=[0,1,2].map(e=>KALIP.reduce((a,p)=>a+p[e],0)/KALIP.length), Q=KALIP.map(p=>p.map((v,e)=>v-ort[e]));
const medyan=a=>{const b=[...a].sort((x,y)=>x-y),n=b.length;return n%2?b[(n-1)/2]:(b[n/2-1]+b[n/2])/2};

/** Bir karenin noktalarını (NS x 3) baş hareketinden arındırır: göz, burun ve alın noktalarını kalıba oturtur. */
export function hizala(N){
  const m=[0,0,0],S=[[0,0,0],[0,0,0],[0,0,0]];let pp=0;
  for(let i=NA;i<NS;i++)for(let e=0;e<3;e++)m[e]+=N[3*i+e]/SABIT.length;
  for(let i=NA;i<NS;i++)for(let a=0;a<3;a++){const p=N[3*i+a]-m[a];pp+=p*p;for(let b=0;b<3;b++)S[a][b]+=p*Q[i-NA][b]}
  const [[xx,xy,xz],[yx,yy,yz],[zx,zy,zz]]=S;                       // Horn: en iyi dönüş = 4x4 matrisin en büyük özvektörü
  const M=[[xx+yy+zz,yz-zy,zx-xz,xy-yx],[yz-zy,xx-yy-zz,xy+yx,zx+xz],[zx-xz,xy+yx,-xx+yy-zz,yz+zy],[xy-yx,zx+xz,yz+zy,-xx-yy+zz]];
  const kay=Math.sqrt(M.flat().reduce((a,v)=>a+v*v,0));let q=[1,.01,.01,.01];
  for(let t=0;t<200;t++){const r=M.map((s,i)=>s.reduce((a,v,j)=>a+v*q[j],kay*q[i])),n=Math.hypot(...r);q=r.map(v=>v/n)}
  const [w,x,y,z]=q,R=[[1-2*(y*y+z*z),2*(x*y-w*z),2*(x*z+w*y)],[2*(x*y+w*z),1-2*(x*x+z*z),2*(y*z-w*x)],[2*(x*z-w*y),2*(y*z+w*x),1-2*(x*x+y*y)]];
  let iz=0;for(let a=0;a<3;a++)for(let b=0;b<3;b++)iz+=R[b][a]*S[a][b];
  const o=iz/pp,H=new Float64Array(3*NA);
  for(let i=0;i<NA;i++)for(let b=0;b<3;b++)H[3*i+b]=o*(R[b][0]*(N[3*i]-m[0])+R[b][1]*(N[3*i+1]-m[1])+R[b][2]*(N[3*i+2]-m[2]));
  return H}

function ara(h,t,A){return h.map(u=>{let i=0;while(i<t.length-2&&t[i+1]<=u)i++;const w=Math.min(1,Math.max(0,(u-t[i])/(t[i+1]-t[i]+1e-9)));return A[i].map((v,k)=>v*(1-w)+A[i+1][k]*w)})}
const esit=(a,b,n)=>Array.from({length:n},(_,i)=>a+(b-a)*i/(n-1));

/** kareler: her biri NS*3 sayı, zaman: saniye. Üç satır döner: olduğu gibi, biraz erken, biraz geç. */
export function ozellik(kareler,zaman){
  const P=kareler.map(hizala),t=zaman.map(z=>z-zaman[0]),g=esit(0,SURE,41);
  let L=P.map(p=>{const s=new Float64Array(2*ND+2);let ax=0,ay=0;for(let i=0;i<ND;i++){ax+=p[3*i]/ND;ay+=p[3*i+1]/ND}
    for(let i=0;i<ND;i++){s[2*i]=p[3*i]-ax;s[2*i+1]=p[3*i+1]-ay}for(let i=0;i<NC;i++){s[2*ND]+=p[3*(ND+i)]/NC;s[2*ND+1]+=p[3*(ND+i)+1]/NC}return s});
  const H=ara(g,t,P),v=[];for(let i=0;i<40;i++)v.push(Math.sqrt(H[i].reduce((a,x,k)=>a+(H[i+1][k]-x)**2,0)));
  const mv=medyan(v);let pay=0,top=0;v.forEach((x,i)=>{const y=Math.max(0,x-mv)+1e-6;pay+=y*(g[i]+g[i+1])/2;top+=y});const orta=pay/top;
  L=ara(g,t,L);L=L.map((s,i)=>s.map((x,k)=>.25*L[Math.max(0,i-1)][k]+.5*x+.25*L[Math.min(40,i+1)][k]));
  const n=L[0].length,med=Array.from({length:n},(_,k)=>medyan(L.map(s=>s[k])));
  const durgun=L.map((s,i)=>[s.reduce((a,x,k)=>a+Math.abs(x-med[k]),0),i]).sort((a,b)=>a[0]-b[0]).slice(0,12).map(x=>L[x[1]]);
  const taban=Array.from({length:n},(_,k)=>medyan(durgun.map(s=>s[k])));L=L.map(s=>s.map((x,k)=>x-taban[k]));
  const W=[0,-.08,.08].map(s=>{const w=ara(esit(-.75,.75,30).map(x=>x+orta+s),g,L),o=[];
    w.forEach((r,i)=>{r.forEach(x=>o.push(x));const a=w[Math.max(0,i-1)],b=w[Math.min(29,i+1)],d=i&&i<29?2:1;r.forEach((_,k)=>o.push(6*(b[k]-a[k])/d))});return o});
  const boy=Math.sqrt(W[0].reduce((a,x)=>a+x*x,0))+1e-6;return W.map(w=>Float32Array.from(w,x=>x/boy))}

const benzer=(a,b)=>{let s=0,n=0;for(let i=0;i<a.length;i++){s+=a[i]*b[i];n+=b[i]*b[i]}return s/Math.sqrt(n)};
/** ornekler: [{s:sinif, w:ozellik()}]. En benzer iki kaydının ortalaması en yüksek olan sınıfı seçer. */
export function tahmin(ornekler,w){
  const puan={};for(const o of ornekler)(puan[o.s]??=[]).push(Math.max(...o.w.map(x=>benzer(w[0],x))));
  return Object.entries(puan).map(([s,p])=>{p.sort((a,b)=>b-a);const k=p.slice(0,2);return[s,k.reduce((a,b)=>a+b,0)/k.length]}).sort((a,b)=>b[1]-a[1])[0][0]}

/** Ağız hareketinin özeti (50 ms adımlarla): en hızlı an, ilk ve son hareket, hareketli sürenin oranı, baş ile son arasındaki fark */
export function olcu(kareler,zaman){
  const P=kareler.map(hizala),t=zaman.map(z=>z-zaman[0]),g=esit(0,SURE,41);
  let L=ara(g,t,P.map(p=>{const s=new Float64Array(2*ND);let ax=0,ay=0;for(let i=0;i<ND;i++){ax+=p[3*i]/ND;ay+=p[3*i+1]/ND}for(let i=0;i<ND;i++){s[2*i]=p[3*i]-ax;s[2*i+1]=p[3*i+1]-ay}return s}));
  L=L.map((s,i)=>s.map((x,k)=>.25*L[Math.max(0,i-1)][k]+.5*x+.25*L[Math.min(40,i+1)][k]));
  const fark=(a,b)=>Math.sqrt(a.reduce((q,x,k)=>q+(x-b[k])**2,0)/ND),v=[];for(let i=0;i<40;i++)v.push(fark(L[i],L[i+1]));
  const tepe=Math.max(...v),esik=Math.max(.02,.2*tepe),h=v.map((x,i)=>x>esik?i:-1).filter(i=>i>=0);
  return{tepe,bas:h[0]??40,son:h.at(-1)??0,oran:h.length/40,acik0:fark(L[0],L[40])}}

/** Kelime bir kez ve zamanında söylendi mi? Tamamsa null, değilse kişiye söylenecek söz. Sınırlar 29.12.2026'da 80 düzgün, 40 karışık kayda bakılarak kondu. */
export function denetle(kareler,zaman){const o=olcu(kareler,zaman);
  if(o.tepe<.045)return"Ağzın hiç oynamadı, dudağını oynatarak söyle";
  if(o.bas===0&&o.acik0>.12)return"Biraz erken başladın, yeşili bekle";
  if(o.son>=38||o.oran>.65)return"Bir kez söyle, sonra ağzını kapat";
  return null}
