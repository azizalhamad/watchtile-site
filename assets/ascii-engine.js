/* ASCII ENGINE v3. The Vault's own. Source of truth: ours/_kit/ascii/engine.js (tools/ascii.py stamp copies it into pieces).
   You paint a tiny picture with the ordinary canvas API; the engine turns it into characters.
   Each character cell is 2 samples wide and 3 tall, and those samples are square, so circles stay round.
   Brightness in the picture = how much ink the cell gets. Colour in the picture = the colour of the character.
   v2: edges sharpened against their neighbours before the character is chosen, a character keeps its place until a
   clearly better one appears, even-grained dither, two-colour mosaic cells, a soft light layer, and it rests off screen.
   v3: gpu:true draws the whole grid on the graphics chip in one pass, so far finer grids stay smooth (cells: sets the limit).
   weight:true adds the weight of the letter as a third tone: every glyph is measured light, regular and heavy, and tone ramps use all three. */
const Ascii=(()=>{
const MONO='"JetBrains Mono",ui-monospace,"SF Mono",Menlo,monospace',AX=.6,AY=.9;
const clamp=(v,a=0,b=1)=>v<a?a:v>b?b:v,lerp=(a,b,t)=>a+(b-a)*t;
const hash=(x,y=0)=>{const s=Math.sin(x*127.1+y*311.7)*43758.5453;return s-Math.floor(s)};
const noise=(x,y=0)=>{const i=Math.floor(x),j=Math.floor(y),f=x-i,g=y-j,u=f*f*(3-2*f),v=g*g*(3-2*g);return lerp(lerp(hash(i,j),hash(i+1,j),u),lerp(hash(i,j+1),hash(i+1,j+1),u),v)};
const fbm=(x,y=0,o=4)=>{let a=.5,s=0;for(let i=0;i<o;i++){s+=a*noise(x,y);x=x*2.02+17;y=y*2.02+9;a*=.5}return s};
const ease={io:t=>t<.5?4*t*t*t:1-Math.pow(-2*t+2,3)/2,out:t=>1-Math.pow(1-t,3),in:t=>t*t*t,expo:t=>t>=1?1:1-Math.pow(2,-10*t),back:t=>1+2.70158*Math.pow(t-1,3)+1.70158*Math.pow(t-1,2)};
/* a damped spring: s={x,v}. Call every frame; it has weight and settles. */
const spring=(s,to,dt,k=170,d=26)=>{s.v+=((to-s.x)*k-s.v*d)*dt;s.x+=s.v*dt;return s.x};
const rgb=h=>{const n=parseInt(String(h).slice(1),16);return[n>>16&255,n>>8&255,n&255]};
/* an even, fixed grain for dither: the same cell always gets the same threshold, and neighbours never clump */
const grain=(c,r)=>{const v=c*.7548776662+r*.5698402909;return v-Math.floor(v)};
/* text that arrives: p 0..1. Characters lock left to right behind a narrow front of a few changing glyphs. */
const SCR='/\\|-_=+<>[]{}:;*#';
const scramble=(s,p,t=0,seed=0)=>{let o='';const a=[...String(s)],n=a.length||1;a.forEach((ch,i)=>{const at=i/n*.75;o+=ch===' '||p>=at+.25?ch:p>at?SCR[(hash(i+seed,Math.floor(t*12))*SCR.length)|0]:' '});return o};

/* distance fields: negative inside. Combine with Math.min (join), Math.max (cut), sdf.blend (melt together). */
const sdf={circle:(x,y,r)=>Math.hypot(x,y)-r,box:(x,y,w,h)=>{const a=Math.abs(x)-w,b=Math.abs(y)-h;return Math.hypot(Math.max(a,0),Math.max(b,0))+Math.min(Math.max(a,b),0)},
 seg:(x,y,ax,ay,bx,by)=>{const px=x-ax,py=y-ay,dx=bx-ax,dy=by-ay,h=clamp((px*dx+py*dy)/(dx*dx+dy*dy||1));return Math.hypot(px-dx*h,py-dy*h)},
 blend:(a,b,k)=>{const h=Math.max(k-Math.abs(a-b),0)/k;return Math.min(a,b)-h*h*k*.25}};

/* Every glyph is measured, never guessed: its ink in six regions (2 across, 3 down) and overall. */
let M=new Map(),mc,mx,sets={},shaped=null,cache=null;
const WTS=[300,500,800],WK=['\uE000','','\uE002'];
function measure(ch,wt=500){const mk=wt+ch;let m=M.get(mk);if(m)return m;if(!mc){mc=document.createElement('canvas');mc.width=24;mc.height=36;mx=mc.getContext('2d',{willReadFrequently:true})}
 mx.fillStyle='#000';mx.fillRect(0,0,24,36);mx.fillStyle='#fff';mx.font=wt+' 40px '+MONO;mx.textAlign='center';mx.textBaseline='middle';mx.fillText(ch,12,19);
 const d=mx.getImageData(0,0,24,36).data;m=new Float32Array(7);for(let y=0;y<36;y++)for(let x=0;x<24;x++)m[(y/12|0)*2+(x/12|0)]+=d[(y*24+x)*4]/36720;
 m[6]=(m[0]+m[1]+m[2]+m[3]+m[4]+m[5])/6;M.set(mk,m);return m}
/* a ramp: any characters, sorted by measured ink, then spread so each brightness picks the nearest ink */
function ramp(chars,wt){const k=(wt?'w':'r')+chars;if(sets[k])return sets[k];const u=[...new Set([' ',...chars])].map(c=>[c,measure(c)[6]]).sort((a,b)=>a[1]-b[1]),top=u.at(-1)[1]||1,lut=[];lut.w=new Uint8Array(64).fill(1);
 for(let i=0;i<64;i++){const v=i/63*top;let b=0,bd=9;u.forEach((g,j)=>{const d=Math.abs(g[1]-v);if(d<bd){bd=d;b=j}});lut.push(u[b][0]);
  /* with weight on, the glyph stays the one the plain ramp picks, so the bands keep their shape; its weight is the one whose measured ink is nearest */
  if(wt&&u[b][0]!==' '){let be=9;WTS.forEach((w,j)=>{const e=Math.abs(measure(u[b][0],w)[6]-v);if(e<be){be=e;lut.w[i]=j}})}}return sets[k]=lut}
const ALL=Array.from({length:95},(_,i)=>String.fromCharCode(32+i)).join('');
/* shape table: each region is scaled by the most ink any glyph puts there, so the six numbers use their whole range */
/* the default edge set leaves letters and digits out: an edge should look drawn, never like a stray word */
const EDGE=[...ALL].filter(c=>!/[A-Za-z0-9]/.test(c)).join(''),shapes={};
function shape(set){const key=set||EDGE;if(shapes[key]){shaped=shapes[key].s;cache=shapes[key].c;return shaped}const g=[...new Set([' ',...key])].map(c=>[c,measure(c)]),top=[0,0,0,0,0,0];g.forEach(([,m])=>{for(let i=0;i<6;i++)top[i]=Math.max(top[i],m[i])});
 shaped=g.map(([c,m])=>[c,Float32Array.from({length:6},(_,i)=>m[i]/(top[i]||1))]);cache=new Uint8Array(262144);shapes[key]={s:shaped,c:cache};return shaped}
function nearest(q){const key=q[0]|q[1]<<3|q[2]<<6|q[3]<<9|q[4]<<12|q[5]<<15;let i=cache[key];if(i)return i-1;let bd=1e9;i=0;
 for(let j=0;j<shaped.length;j++){const v=shaped[j][1];let d=0;for(let n=0;n<6;n++){const e=v[n]-q[n]/7;d+=e*e}if(d<bd){bd=d;i=j}}cache[key]=i+1;return i}
const RAMPS={Classic:' .:-=+*#%@',Dense:ALL,Blocks:' ░▒▓█',Digits:' 1732546908',Binary:' 01',Letters:' ILTJCYVXFZAEPSUOKHDGRNBQWM'};
const LOOKS=['Shaped','Textmode','Classic','Dense','Dots','Mosaic','Blocks','Squares','Braille','Lines','Digits','Binary','Letters','Own'];
/* which neighbours each of the six samples listens to when an edge is sharpened */
const NB=[[0,1,2,4],[0,1,3,5],[2,4,6],[3,5,7],[4,6,8,9],[5,7,8,9]];

const VS='#version 300 es\nvoid main(){vec2 p=vec2((gl_VertexID<<1)&2,gl_VertexID&2);gl_Position=vec4(p*2.-1.,0,1);}';
const FS=`#version 300 es
precision highp float;precision highp int;uniform sampler2D A,B,T,P;uniform vec2 o,cs,gr,ts;uniform float H,pad,glow;uniform vec3 paper;out vec4 c;
float cov(ivec2 q,vec2 p,out vec3 f){f=vec3(0);if(q.y<0||q.y>=int(gr.y))return 0.;vec4 a=texelFetch(A,q,0);int i=int(a.a*255.+.5)+(int(texelFetch(B,q,0).a*255.+.5)&3)*256;float y=p.y+pad;if(i==0||y<0.||y>=ts.y)return 0.;f=a.rgb;return texelFetch(T,ivec2(i%32,i/32)*ivec2(ts)+ivec2(p.x,y),0).a;}
void main(){vec2 f=vec2(gl_FragCoord.x,H-gl_FragCoord.y)-o;vec3 col=paper;ivec2 q=ivec2(floor(f/cs));
if(f.x>=0.&&f.y>=0.&&q.x<int(gr.x)&&q.y<int(gr.y)){vec2 p=f-vec2(q)*cs;if(glow>0.)col+=texture(P,f/(gr*cs)).rgb*glow;vec4 b=texelFetch(B,q,0);if(b.a>.5)col=b.rgb;
vec3 fg,g2;float k=cov(q,p,fg),k2=cov(q-ivec2(0,1),p+vec2(0,cs.y),g2);if(k2>k){k=k2;fg=g2;}k2=cov(q+ivec2(0,1),p-vec2(0,cs.y),g2);if(k2>k){k=k2;fg=g2;}col=mix(col,fg,k);}
c=vec4(col,1);}`;
function mount(cv,o){
 let gl=null;if(o.gpu){try{gl=cv.getContext('webgl2',{alpha:false,antialias:false,powerPreference:'high-performance'})}catch(e){}}
 const g=gl?null:cv.getContext('2d'),pic=document.createElement('canvas'),px=pic.getContext('2d',{willReadFrequently:true}),still=matchMedia('(prefers-reduced-motion:reduce)');
 const get=(k,d)=>typeof o[k]==='function'?o[k]():o[k]===undefined?d:o[k];
 let lastSet='',W=0,H=0,dpr=1,fs=12,cw=7,ch=11,cols=0,rows=0,ox=0,oy=0,t=0,last=0,dirty=2,seen=true,first=true,out=[],ovC=[],ovK=[],colStr=new Map();
 let prevW=new Uint8Array(0),def=[[],[],[]],prevQ=new Uint8Array(0),prevG=new Int16Array(0),acc=new Float32Array(0),Lm=new Float32Array(0),xs=new Float32Array(0),ys=new Float32Array(0);
 /* the graphics-chip path: each cell is one entry in two small textures, each glyph one tile in an atlas, the whole grid one draw.
    A tile is taller than its cell so tall glyphs reach into the rows above and below, as they do when drawn as text. */
 let Ad=new Uint8Array(0),Bd=new Uint8Array(0),tiles=new Map(),tn=0,tw=0,th=0,pad=0,cD=0,hD=0,atl=null,ax=null,atDirty=true,U=null,lastC='',nums=new Map(),nc=null,dat=!!gl; /* dat: cells are being written as data (always on the chip path; for one frame during a coloured export) */
 const CAP=gl?clamp(+o.cells||24000,2000,90000):11000;
 function glInit(){const sh=(t,s)=>{const x=gl.createShader(t);gl.shaderSource(x,s);gl.compileShader(x);return x},p=gl.createProgram();
  gl.attachShader(p,sh(gl.VERTEX_SHADER,VS));gl.attachShader(p,sh(gl.FRAGMENT_SHADER,FS));gl.linkProgram(p);gl.useProgram(p);U={};
  ['A','B','T','P','o','cs','gr','ts','H','pad','glow','paper'].forEach(n=>U[n]=gl.getUniformLocation(p,n));
  [0,1,2,3].forEach(i=>{gl.activeTexture(gl.TEXTURE0+i);gl.bindTexture(gl.TEXTURE_2D,gl.createTexture());const f=i===3?gl.LINEAR:gl.NEAREST;gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,f);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MAG_FILTER,f);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_S,gl.CLAMP_TO_EDGE);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_T,gl.CLAMP_TO_EDGE);gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA,1,1,0,gl.RGBA,gl.UNSIGNED_BYTE,new Uint8Array(4))});
  gl.uniform1i(U.A,0);gl.uniform1i(U.B,1);gl.uniform1i(U.T,2);gl.uniform1i(U.P,3);atDirty=true;cv.dataset.gpu=gl.getProgramParameter(p,gl.LINK_STATUS)?'1':'0'}
 function tile(k){let i=tiles.get(k);if(i)return i;if(tn>=1023)return 0;i=++tn;tiles.set(k,i);const x=(i%32)*tw,y=(i/32|0)*th;ax.save();ax.beginPath();ax.rect(x,y,tw,th);ax.clip();ax.translate(x,y+pad);ax.fillStyle='#fff';
  if(k[0]==='\0'){const v=+k.slice(2),K=k[1],hx=Math.round(tw/2);
   if(K==='m'){for(let n=0;n<6;n++)if(v>>((n&1)*3+(n>>1))&1){const a=n&1,b=n>>1,y0=Math.round(hD*b/3);ax.fillRect(a?hx:0,y0,a?tw-hx:hx,Math.round(hD*(b+1)/3)-y0)}}
   else if(K==='b'){for(let n=0;n<6;n++)if(v>>((n&1)*3+(n>>1))&1){ax.beginPath();ax.arc(tw/2+((n&1)-.5)*tw*.5,hD/2+((n>>1)-1)*hD*.31,tw*.17,0,6.2832);ax.fill()}}
   else if(K==='d'){ax.beginPath();ax.arc(tw/2,hD/2,tw*.56*v/31,0,6.2832);ax.fill()}
   else{const a=tw*.98*v/31;ax.fillRect(tw/2-a/2,hD/2-a/2,a,a)}}
  else{let w=500,c=k;const z=k.charCodeAt(k.length-1);if(z>=0xE000&&z<0xE003){w=WTS[z-0xE000];c=k.slice(0,-1)}ax.font=`${w} ${fs*dpr}px ${MONO}`;ax.textAlign='center';ax.textBaseline='middle';ax.fillText(c,tw/2,hD/2+fs*dpr*.03)}
  ax.restore();atDirty=true;return i}
 const num=s=>{let v=nums.get(s);if(v===undefined){if(nums.size>4000)nums.clear();nc=nc||document.createElement('canvas').getContext('2d');nc.fillStyle='#000';nc.fillStyle=s;const f=nc.fillStyle;if(f[0]==='#')v=parseInt(f.slice(1,7),16);else{const m=f.match(/[\d.]+/g);v=m[0]<<16|m[1]<<8|+m[2]}nums.set(s,v)}return v};
 const cell=(ci,k,c)=>{const j=ci*4,i=gl?tile(k):0;Ad[j]=c>>16;Ad[j+1]=c>>8&255;Ad[j+2]=c&255;Ad[j+3]=i&255;Bd[j+3]|=i>>8};
 const bg=(c,ci,x0,y0)=>{if(dat){const j=ci*4;Bd[j]=c>>16;Bd[j+1]=c>>8&255;Bd[j+2]=c&255;Bd[j+3]|=128}else{g.fillStyle=c;lastC='';g.fillRect(xs[x0],ys[y0],xs[x0+2]-xs[x0],ys[y0+3]-ys[y0])}};
 const S={w:0,h:0,cols:0,rows:0,t:0,dt:0,px:-1,py:-1,over:false,down:false,demo:false,frame:0,now:0,rdt:0,idle:0, /* now, rdt: real seconds, not scaled by speed. idle: seconds since the pointer last did anything */
  
  put(c,r,s,k){c|=0;r|=0;if(c>=0&&c<cols&&r>=0&&r<rows){ovC[r*cols+c]=s;ovK[r*cols+c]=k||null}},
  text(c,r,s,k){c|=0;let i=0;for(const x of String(s))S.put(c+i++,r,x,k)},
  /* a drawing made of lines of characters; spaces are see-through */
  sprite(c,r,lines,k){(Array.isArray(lines)?lines:String(lines).split('\n')).forEach((l,j)=>{let i=0;for(const x of l){if(x!==' ')S.put((c|0)+i,(r|0)+j,x,k);i++}})},
  /* a frame in box-drawing characters; heavy=true for the thick set */
  box(c,r,w,h,k,heavy){const B=heavy?'\u250f\u2501\u2513\u2503\u2517\u251b':'\u250c\u2500\u2510\u2502\u2514\u2518';c|=0;r|=0;w|=0;h|=0;if(w<2||h<2)return;
   for(let i=1;i<w-1;i++){S.put(c+i,r,B[1],k);S.put(c+i,r+h-1,B[1],k)}for(let j=1;j<h-1;j++){S.put(c,r+j,B[3],k);S.put(c+w-1,r+j,B[3],k)}S.put(c,r,B[0],k);S.put(c+w-1,r,B[2],k);S.put(c,r+h-1,B[4],k);S.put(c+w-1,r+h-1,B[5],k)},
  hash,noise,fbm,ease,spring,clamp,lerp,grain,scramble,sdf};
 function size(){const b=cv.getBoundingClientRect();W=b.width;H=b.height;if(!(W>0&&H>0))return false;dpr=Math.min(devicePixelRatio||1,2);
  fs=clamp(+get('cell',12),gl?3.5:5,40);while(Math.ceil(W/(fs*AX))*Math.ceil(H/(fs*AY))>CAP)fs+=gl?.25:1;cw=fs*AX;ch=fs*AY;const bw=Math.round(W*dpr),bh=Math.round(H*dpr);
  if(gl){cD=Math.max(3,Math.round(cw*dpr));hD=Math.max(4,Math.round(ch*dpr));cw=cD/dpr;ch=hD/dpr;cols=Math.max(1,Math.floor(bw/cD));rows=Math.max(1,Math.floor(bh/hD));ox=((bw-cols*cD)>>1)/dpr;oy=((bh-rows*hD)>>1)/dpr; /* whole device pixels per cell, so every glyph lands exactly on its texels */
   const p=Math.ceil(fs*dpr*.3);if(tw!==cD||th!==hD+2*p){tw=cD;pad=p;th=hD+2*p;atl=atl||document.createElement('canvas');atl.width=tw*32;atl.height=th*32;ax=atl.getContext('2d');tiles.clear();tn=0;atDirty=true}}
  else{cols=Math.max(1,Math.floor(W/cw));rows=Math.max(1,Math.floor(H/ch));ox=(W-cols*cw)/2;oy=(H-rows*ch)/2}
 if(cv.width!==bw||cv.height!==bh){cv.width=bw;cv.height=bh}
  if(pic.width!==cols*2||pic.height!==rows*3){pic.width=cols*2;pic.height=rows*3;const n=cols*rows;prevQ=new Uint8Array(n*6);prevG=new Int16Array(n).fill(-1);prevW=new Uint8Array(n).fill(1);acc=new Float32Array(n*6);if(gl){Ad=new Uint8Array(n*4);Bd=new Uint8Array(n*4)}Lm=new Float32Array(cols*2*rows*3);ovC=new Array(n);ovK=new Array(n);S.w=cols*2;S.h=rows*3;S.cols=cols;S.rows=rows;o.resize&&o.resize(S)}
  if(xs.length!==cols*2+1||ys.length!==rows*3+1){xs=new Float32Array(cols*2+1);ys=new Float32Array(rows*3+1)}
  for(let i=0;i<xs.length;i++)xs[i]=Math.round((ox+i*cw/2)*dpr)/dpr;for(let i=0;i<ys.length;i++)ys[i]=Math.round((oy+i*ch/3)*dpr)/dpr;
  S.w=cols*2;S.h=rows*3;S.cols=cols;S.rows=rows;S.cw=cw;S.ch=ch;S.ox=ox;S.oy=oy;return true} /* cw,ch,ox,oy: cell size and grid offset in CSS px, to line page elements up with cells */
 const css=(r,gg,b)=>{if(dat)return Math.min(255,r)<<16|Math.min(255,gg)<<8|Math.min(255,b);const k=(r>>3)<<10|(gg>>3)<<5|b>>3;let s=colStr.get(k);if(!s){s=`rgb(${r|7},${gg|7},${b|7})`;colStr.set(k,s)}return s};
 function render(){
  if(!size())return;const look=get('look','Shaped'),paper=get('paper','#0b0b0c'),ink=rgb(get('ink','#f2efe8')),own=get('colour',true),gain=+get('gain',1),P0=rgb(paper),light=(P0[0]*.2126+P0[1]*.7152+P0[2]*.0722)>140;
  const con=clamp(+get('contrast',.45)),eD=1+con*2.5,eG=1+con*1.7,calm=clamp(+get('calm',0),0,.95),ground=clamp(+get('ground',0)),glow=clamp(+get('glow',0)),dth=clamp(+get('dither',1),0,2),flo=+get('floor',.035);
  ovC.fill(undefined);px.setTransform(1,0,0,1,0,0);px.globalAlpha=1;px.globalCompositeOperation='source-over';const keep=still.matches?0:clamp(+get('persist',0),0,.98);px.fillStyle=keep>0?`rgba(0,0,0,${(1-Math.pow(keep,Math.max(S.dt,.004)*60)).toFixed(4)})`:'#000';px.fillRect(0,0,S.w,S.h);px.save();o.draw(px,S);px.restore();
  const d=px.getImageData(0,0,S.w,S.h).data,w=S.w,h=S.h,k255=gain/255;for(let i=0,j=0;i<Lm.length;i++,j+=4){const l=(d[j]*.2126+d[j+1]*.7152+d[j+2]*.0722)*k255;Lm[i]=l>1?1:l}
  if(dat){Ad.fill(0);Bd.fill(0)}if(!gl&&!dat){g.setTransform(dpr,0,0,dpr,0,0);g.globalAlpha=1;g.globalCompositeOperation='source-over';g.fillStyle=paper;g.fillRect(0,0,W,H);
  /* the light layer: the picture itself, soft, under the characters */
  if(glow>0&&!light){g.globalCompositeOperation='lighter';g.globalAlpha=glow*.55;g.imageSmoothingEnabled=true;g.drawImage(pic,ox,oy,cols*cw,rows*ch);g.globalAlpha=1;g.globalCompositeOperation='source-over'}
  g.font=`500 ${fs}px ${MONO}`;g.textAlign='center';g.textBaseline='middle'}
  const tm=look==='Textmode',sh=tm||look==='Shaped',tmK=ground>0?ground:.62; /* in Textmode, ground sets how strong the picture is behind the characters */const wt=!!get('weight',false),lut=sh?null:look==='Own'?ramp(String(get('chars','')||' .:*#'),wt):RAMPS[look]?ramp(RAMPS[look],wt):null;if(sh){const gs=String(get('glyphs','')||'');if(gs!==lastSet){lastSet=gs;prevG.fill(-1)}shape(gs)}const tone=ramp(RAMPS.Classic,wt);
  const s6=[0,0,0,0,0,0],q=[0,0,0,0,0,0],e6=[0,0,0,0,0,0],oo=[0,0,0,0,0,0,0,0,0,0];lastC='';out.length=rows;
  for(let r=0;r<rows;r++){let line='';const y=oy+(r+.5)*ch,y0=r*3;for(let c=0;c<cols;c++){const x=ox+(c+.5)*cw,ci=r*cols+c,x0=c*2,i0=y0*w+x0,b6=ci*6;
    s6[0]=Lm[i0];s6[1]=Lm[i0+1];s6[2]=Lm[i0+w];s6[3]=Lm[i0+w+1];s6[4]=Lm[i0+2*w];s6[5]=Lm[i0+2*w+1];
    if(calm>0)for(let n=0;n<6;n++){const a=acc[b6+n],df=Math.abs(s6[n]-a);s6[n]=acc[b6+n]=a+(s6[n]-a)*Math.min(1,1-calm+df*3)}
    let R=0,G=0,B=0,L=0,mx_=0,mn=1,Ru=0,Gu=0,Bu=0;for(let n=0;n<6;n++){const i=(i0+(n>>1)*w+(n&1))*4,l=s6[n],wt=l+.02;L+=l;if(l>mx_)mx_=l;if(l<mn)mn=l;R+=d[i]*wt;G+=d[i+1]*wt;B+=d[i+2]*wt;Ru+=d[i];Gu+=d[i+1];Bu+=d[i+2]}
    L/=6;const ov=ovC[ci];let glyph=' ',col,wi=1;
    if(ov!==undefined){glyph=ov;col=ovK[ci]?(dat?num(ovK[ci]):ovK[ci]):css(ink[0],ink[1],ink[2]);if((look==='Mosaic'||(tm&&!light))&&mx_>flo){const k=(tm?tmK:1)/6;bg(own||!tm?css(Ru*k|0,Gu*k|0,Bu*k|0):css(ink[0]*L*tmK|0,ink[1]*L*tmK|0,ink[2]*L*tmK|0),ci,x0,y0)}}
    else if(mx_<flo){line+=' ';prevG[ci]=-1;continue}
    if(ov===undefined){
     if(look==='Mosaic'){ /* two colours per cell: the six samples split into a lit group and a dark group, each with its own true colour */
      const th=(mx_+mn)/2,flat=mx_-mn<.07;let r1=0,g1=0,b1=0,n1=0,r0=0,g0=0,b0=0,n0=0,bits=0;
      for(let n=0;n<6;n++){const i=(i0+(n>>1)*w+(n&1))*4;if(flat||s6[n]>th){r1+=d[i];g1+=d[i+1];b1+=d[i+2];n1++;bits|=1<<((n&1)*3+(n>>1))}else{r0+=d[i];g0+=d[i+1];b0+=d[i+2];n0++}}
      const X0=xs[x0],X1=xs[x0+1],X2=xs[x0+2];
      if(n0&&(r0+g0+b0)/n0>12)bg(css(r0/n0|0,g0/n0|0,b0/n0|0),ci,x0,y0);
      if(dat)cell(ci,'\0m'+(n1===6?63:bits),css(r1/n1|0,g1/n1|0,b1/n1|0));else{g.fillStyle=css(r1/n1|0,g1/n1|0,b1/n1|0);lastC='';
      if(n1===6)g.fillRect(X0,ys[y0],X2-X0,ys[y0+3]-ys[y0]);else for(let n=0;n<6;n++)if(flat||s6[n]>th){const a=n&1,b=n>>1;g.fillRect(a?X1:X0,ys[y0+b],(a?X2:X1)-(a?X1:X0),ys[y0+b+1]-ys[y0+b])}}
      line+=n1===6?'█':String.fromCharCode(0x2800+bits);continue}
     if(own){const m=Math.max(R,G,B)||1,k=(light?lerp(175,70,Math.sqrt(mx_)):255*(.42+.58*Math.sqrt(mx_)))/m;col=css(Math.min(255,R*k)|0,Math.min(255,G*k)|0,Math.min(255,B*k)|0)}
     else{const k=.38+.62*Math.sqrt(mx_);col=css(lerp(P0[0],ink[0],k)|0,lerp(P0[1],ink[1],k)|0,lerp(P0[2],ink[2],k)|0)}
     if(tm&&!light){const k=tmK/6;bg(own?css(Ru*k|0,Gu*k|0,Bu*k|0):css(ink[0]*L*tmK|0,ink[1]*L*tmK|0,ink[2]*L*tmK|0),ci,x0,y0)}
     else if(ground>0&&!light&&!tm){const m=Math.max(R,G,B)||1,k=255*L*ground*.5/m;bg(css(R*k|0,G*k|0,B*k|0),ci,x0,y0)}
     if(!dat&&col!==lastC){g.fillStyle=col;lastC=col}
     if(look==='Dots'){if(dat){const v=Math.round(Math.sqrt(L)*31);if(v>0)cell(ci,'\0d'+v,col)}else{const rad=cw*.56*Math.sqrt(L);if(rad>.35){g.beginPath();g.arc(x,y,rad,0,6.2832);g.fill()}}line+=' .∙•●'[Math.min(4,L*5|0)];continue}
     if(look==='Squares'){if(dat){const v=Math.round(Math.sqrt(L)*31);if(v>0)cell(ci,'\0q'+v,col)}else{const a=cw*.98*Math.sqrt(L);if(a>.6)g.fillRect(x-a/2,y-a/2,a,a)}line+=' .+■█'[Math.min(4,L*5|0)];continue}
     if(look==='Braille'){let bits=0;const rr=cw*.17;for(let n=0;n<6;n++)if(s6[n]>grain(x0+(n&1),y0+(n>>1))*.86+.05){bits|=1<<((n&1)*3+(n>>1));if(!dat){g.beginPath();g.arc(x+((n&1)-.5)*cw*.5,y+((n>>1)-1)*ch*.31,rr,0,6.2832);g.fill()}}if(dat&&bits)cell(ci,'\0b'+bits,col);line+=bits?String.fromCharCode(0x2800+bits):' ';continue}
     if(look==='Lines'){const gx=(s6[1]+s6[3]+s6[5])-(s6[0]+s6[2]+s6[4]),gy=(s6[4]+s6[5])-(s6[0]+s6[1]),m=Math.hypot(gx,gy);
      if(m<.22)glyph=L>.6?'=':L>.3?'-':L>.12?'.':' ';else{const a=((Math.atan2(gy,gx)/Math.PI*4+8.5)|0)%4;glyph='|/-\\'[a]}}
     else if(lut){const ix=Math.min(63,clamp(L+(grain(c,r)-.5)*.06*dth)*63.99|0);glyph=lut[ix];wi=lut.w[ix]}
     else if(mx_-mn<.16){const ix=Math.min(63,clamp(L+(grain(c,r)-.5)*.08*dth)*63.99|0);glyph=tone[ix];wi=tone.w[ix];prevG[ci]=-1}
     else{ /* an edge runs through this cell: sharpen it against its neighbours, then against itself, then match the shape */
      const up=y0>0,dn=y0+3<h,lf=x0>0,rt=x0+2<w;
      oo[0]=up?Lm[i0-w]:s6[0];oo[1]=up?Lm[i0-w+1]:s6[1];oo[2]=lf?Lm[i0-1]:s6[0];oo[3]=rt?Lm[i0+2]:s6[1];oo[4]=lf?Lm[i0+w-1]:s6[2];oo[5]=rt?Lm[i0+w+2]:s6[3];oo[6]=lf?Lm[i0+2*w-1]:s6[4];oo[7]=rt?Lm[i0+2*w+2]:s6[5];oo[8]=dn?Lm[i0+3*w]:s6[4];oo[9]=dn?Lm[i0+3*w+1]:s6[5];
      let top=0;for(let n=0;n<6;n++){let m=s6[n];const nb=NB[n];for(let j=0;j<nb.length;j++)if(oo[nb[j]]>m)m=oo[nb[j]];const v=m>0?Math.pow(s6[n]/m,eD)*m:0;e6[n]=v;if(v>top)top=v}
      for(let n=0;n<6;n++){const v=top>0?Math.pow(e6[n]/top,eG)*top:0,u=Math.pow(v,.8);e6[n]=u;const p=prevQ[b6+n],f=u*7;q[n]=Math.abs(f-p)>.62?Math.round(f):p;prevQ[b6+n]=q[n]}
      let gi=nearest(q);const pg=prevG[ci];
      if(pg>=0&&pg!==gi){const a=shaped[pg][1],b=shaped[gi][1];let eo=0,en=0;for(let n=0;n<6;n++){const u=e6[n];eo+=(a[n]-u)*(a[n]-u);en+=(b[n]-u)*(b[n]-u)}if(en>eo*.82)gi=pg}
      prevG[ci]=gi;glyph=shaped[gi][0];
      if(wt){let p=prevW[ci];if(p===0){if(L>.32)p=L>.64?2:1}else if(p===1){if(L<.24)p=0;else if(L>.64)p=2}else if(L<.56)p=L<.24?0:1;prevW[ci]=wi=p}} /* an edge is light, regular or heavy by how bright its cell is, and holds until clearly past the line */
    }else if(!dat&&col!==lastC){g.fillStyle=col;lastC=col}
    if(glyph!==' '){if(dat)cell(ci,wi===1?glyph:glyph+WK[wi],col);else if(wt)def[wi].push(glyph,x,y+fs*.03,col);else g.fillText(glyph,x,y+fs*.03)}line+=glyph}
   out[r]=line}
  if(wt&&!dat)for(let i=0;i<3;i++){const a=def[i];g.font=`${WTS[i]} ${fs}px ${MONO}`;let lc='';for(let j=0;j<a.length;j+=4){if(a[j+3]!==lc)g.fillStyle=lc=a[j+3];g.fillText(a[j],a[j+1],a[j+2])}a.length=0}
  if(gl){gl.viewport(0,0,cv.width,cv.height);const up=(u,a,b,dd)=>{gl.activeTexture(gl.TEXTURE0+u);gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA,a,b,0,gl.RGBA,gl.UNSIGNED_BYTE,dd)};up(0,cols,rows,Ad);up(1,cols,rows,Bd);
   if(atDirty){atDirty=false;gl.activeTexture(gl.TEXTURE2);gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA,gl.RGBA,gl.UNSIGNED_BYTE,atl)}
   const gw=glow>0&&!light;if(gw){gl.activeTexture(gl.TEXTURE3);gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA,gl.RGBA,gl.UNSIGNED_BYTE,pic)}
   gl.uniform2f(U.o,Math.round(ox*dpr),Math.round(oy*dpr));gl.uniform2f(U.cs,cD,hD);gl.uniform2f(U.gr,cols,rows);gl.uniform2f(U.ts,tw,th);gl.uniform1f(U.H,cv.height);gl.uniform1f(U.pad,pad);gl.uniform1f(U.glow,gw?glow*.55:0);gl.uniform3f(U.paper,P0[0]/255,P0[1]/255,P0[2]/255);gl.drawArrays(gl.TRIANGLES,0,3)}
  S.frame++;if(first){first=false;cv.dataset.ready='1'}}
 function loop(now){requestAnimationFrame(loop);const dt=Math.min(.05,(now-last)/1000||0);last=now;if(document.hidden||!seen)return;S.rdt=dt;S.now+=dt;S.idle+=dt;
  if(still.matches){if(dirty>0){dirty--;S.t=t=+get('still',4);S.dt=0;render()}return}
  const sp=+get('speed',1);S.dt=dt*sp;t+=S.dt;S.t=t;render()}
 const at=e=>{const b=cv.getBoundingClientRect();S.px=(e.clientX-b.left-ox)/cw*2;S.py=(e.clientY-b.top-oy)/ch*3;S.over=true;S.idle=0};
 /* pointer:'window' follows the pointer even when page content lies over the canvas */
 (o.pointer==='window'?window:cv).addEventListener('pointermove',at);cv.addEventListener('pointerdown',e=>{at(e);S.down=true;o.press&&o.press(S)});addEventListener('pointerup',()=>{S.down=false});cv.addEventListener('pointerleave',()=>{S.over=false});
 new ResizeObserver(()=>{dirty=2}).observe(cv);still.addEventListener&&still.addEventListener('change',()=>{dirty=2});
 /* off screen it rests */
 if(window.IntersectionObserver)new IntersectionObserver(es=>{seen=es.some(e=>e.isIntersecting||!(e.rootBounds&&e.rootBounds.width>0));if(seen)dirty=2}).observe(cv);
 if(document.fonts&&document.fonts.load)Promise.all((o.weight===undefined?[500]:WTS).map(w=>document.fonts.load(w+' 40px "JetBrains Mono"'))).then(()=>{M=new Map();sets={};for(const k in shapes)delete shapes[k];shaped=null;prevG.fill(-1);tiles.clear();tn=0;if(ax)ax.clearRect(0,0,atl.width,atl.height);atDirty=true;dirty=2}).catch(()=>{});
 /* the Vault asks for the frame as plain text (Copy as text) */
 addEventListener('message',e=>{if(e.source===parent&&e.data&&e.data.vault==='text')parent.postMessage({from:'vault-piece',type:'text',as:e.data.as||'text',text:e.data.as?api.export(e.data.as):api.text()},'*')});
 /* the frame with its colours: 'html' (a pre block), 'ansi' (true-colour terminal text) or 'svg' (a vector picture). One extra frame is worked out as data; the soft light layer is not part of it. */
 function exp(kind){if(!cols)return'';const n=cols*rows,was=dat,sdt=S.dt;if(Ad.length!==n*4){Ad=new Uint8Array(n*4);Bd=new Uint8Array(n*4)}dat=true;S.dt=0;render();dat=was;S.dt=sdt;if(!gl)dirty=2;
  const hx=(a,j)=>'#'+((1<<24)|a[j]<<16|a[j+1]<<8|a[j+2]).toString(16).slice(1),paper=get('paper','#0b0b0c'),esc=t=>t.replace(/[&<>]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;'}[c])),runs=[];
  for(let r=0;r<rows;r++){const L=[...(out[r]||'')],row=[];let cur=null;for(let c=0;c<cols;c++){const j=(r*cols+c)*4,chr=L[c]||' ',b=Bd[j+3]&128?hx(Bd,j):'',f=chr===' '?(cur?cur.f:''):hx(Ad,j);if(cur&&cur.f===f&&cur.b===b)cur.t+=chr;else row.push(cur={f,b,t:chr,c})}
   while(row.length&&!row.at(-1).b&&!row.at(-1).t.trim())row.pop();runs.push(row)}
  if(kind==='ansi'){const a=h=>[1,3,5].map(i=>parseInt(h.slice(i,i+2),16)).join(';');return runs.map(row=>row.map(u=>(u.f?`\x1b[38;2;${a(u.f)}m`:'')+(u.b?`\x1b[48;2;${a(u.b)}m`:'\x1b[49m')+u.t).join('')+'\x1b[0m').join('\n')}
  if(kind==='svg'){let o=`<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${cols*6} ${rows*9}" font-family="'JetBrains Mono',ui-monospace,Menlo,monospace" font-size="10" font-weight="500"><rect width="100%" height="100%" fill="${paper}"/>`;
   runs.forEach((row,r)=>row.forEach(u=>{if(u.b)o+=`<rect x="${u.c*6}" y="${r*9}" width="${u.t.length*6}" height="9" fill="${u.b}"/>`}));
   runs.forEach((row,r)=>row.forEach(u=>{const t=u.t.replace(/\s+$/,'');if(t.trim())o+=`<text x="${u.c*6}" y="${r*9+7.6}" fill="${u.f}" textLength="${[...t].length*6}" xml:space="preserve">${esc(t)}</text>`}));return o+'</svg>'}
  return`<pre style="margin:0;background:${paper};color:${get('ink','#f2efe8')};font:500 12px/.9 'JetBrains Mono',ui-monospace,Menlo,monospace;letter-spacing:0;overflow:auto">`+runs.map(row=>row.map(u=>u.f||u.b?`<span style="${u.f?'color:'+u.f:''}${u.f&&u.b?';':''}${u.b?'background:'+u.b:''}">${esc(u.t)}</span>`:esc(u.t)).join('')).join('\n')+'</pre>'}
 if(gl){glInit();cv.addEventListener('webglcontextlost',e=>e.preventDefault());cv.addEventListener('webglcontextrestored',()=>{glInit();dirty=2})}
 const api={S,gpu:!!gl,export:exp,redraw(){dirty=2},text:()=>out.map(l=>(l||'').replace(/\s+$/,'')).join('\n'),demo(){S.demo=true}};
 requestAnimationFrame(loop);return api}
return{mount,LOOKS,MONO,hash,noise,fbm,ease,spring,clamp,lerp,rgb,grain,scramble,sdf}})();
