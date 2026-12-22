// Independent arithmetic checks in a worker. No proof terms are evaluated here.
async function finiteWorker(){
 const ok=(flag,msg)=>{if(!flag)throw Error(msg)}
 const progress=(i,t)=>postMessage({i,t})
 onmessage=async({data})=>{
 try{
 progress(1,'Checking the archived coordinates and proposed witnesses')
 const bytes=b=>Uint8Array.from(atob(b),x=>x.charCodeAt(0))
 const raw=bytes(data[0]),cert=bytes(data[1])
 const digest=Array.from(new Uint8Array(await crypto.subtle.digest('SHA-256',raw)),b=>b.toString(16).padStart(2,'0')).join('')
 ok(digest==='8045019f6a77bd75a98fcfaa2c30115221086677e46c191b1374aa9372525e4e','Finite input hash mismatch')
 const read=b=>new Response(new Blob([b]).stream().pipeThrough(new DecompressionStream('gzip'))).text()
 // Preserve the full decimal string of every seed before JSON parsing.
 const {points,faces,source:s,target:t}=JSON.parse((await read(raw)).replace(/-?\d{16,}/g,'"$&"'))
 const [labels,path]=JSON.parse(await read(cert))
 const n=points.length,scale=10n**40n
 ok(n===104949&&labels.length===n&&s===49345&&t===98689&&4n*BigInt(n)**7n<scale,'Unexpected instance')
 const p=points.map(([x,y],i)=>{const k=BigInt(i+1);return [BigInt(x)*scale+k,BigInt(y)*scale+k*k]})
 const L=labels.map(BigInt)
 const area=([x,y],[u,v],[a,b])=>(u-x)*(b-y)-(v-y)*(a-x)
 const sq=([x,y],[u,v])=>(x-u)*(x-u)+(y-v)*(y-v)
 const valid=i=>Number.isInteger(i)&&i>=0&&i<n
 progress(2,'Reconstructing the convex hull and checking all faces')
 const order=p.map((_,i)=>i).sort((a,b)=>p[a][0]<p[b][0]?-1:1)
 for(let i=1;i<n;i++)ok(p[order[i-1]][0]<p[order[i]][0],'Duplicate x coordinate')
 function half(a){
 let h=[]
 for(let i of a){while(h.length>1&&area(p[h.at(-2)],p[h.at(-1)],p[i])<=0n)h.pop();h.push(i)}
 h.pop();return h}
 const hull=half(order).concat(half(order.reverse())),h=hull.length
 ok(h===26238&&faces.length===2*n-2-h,'Unexpected hull or face count')
 const rim=new Set(),opp=new Map(),seen=new Set()
 let sum=0n
 for(let i=0;i<h;i++){
 let a=hull[i],b=hull[(i+1)%h];rim.add(a*n+b);sum-=area([0n,0n],p[a],p[b])}
 function add(a,b,c){ok(!opp.has(a*n+b),'Repeated directed edge');opp.set(a*n+b,c);seen.add(a)}
 for(let [a,b,c] of faces){
 ok(valid(a)&&valid(b)&&valid(c),'Invalid vertex')
 let v=area(p[a],p[b],p[c]);ok(v>0n,'Invalid orientation');sum+=v
 add(a,b,c);add(b,c,a);add(c,a,b)}
 ok(sum===0n&&seen.size===n,'Area or vertex mismatch')
 progress(3,'Checking 262,368 incircle signs and 288,606 edge inequalities')
 let inner=0,edges=0
 for(let [id,k] of opp){
 const i=Math.floor(id/n),j=id%n,other=opp.get(j*n+i)
 if(other===undefined)ok(rim.delete(id),'Unexpected boundary edge')
 else{
 if(i>j)continue
 const a=p[i],b=p[j],c=p[k],d=p[other]
 ok(sq(a,d)*area(d,b,c)+sq(b,d)*area(d,c,a)+sq(c,d)*area(d,a,b)<0n,'Delaunay test failed')
 inner++}
 ok((L[i]-L[j])**2n<=sq(p[i],p[j]),'An edge violates the distance labels');edges++}
 ok(!rim.size&&edges===288606&&inner===262368,'Edge counts disagree')
 progress(4,'Checking the 8,544-edge walk and strict bounds on the ratio')
 function root(a){let b=1n<<BigInt(Math.ceil(a.toString(2).length/2)),c=(b+a/b)/2n;while(c<b){b=c;c=(b+a/b)/2n}return b}
 ok(path.length===8545&&path[0]===s&&path.at(-1)===t&&L[s]===0n&&L[t]>0n,'Invalid endpoints')
 let upper=0n
 for(let i=1;i<path.length;i++){
 const a=path[i-1],b=path[i]
 ok(valid(a)&&valid(b)&&(opp.has(a*n+b)||opp.has(b*n+a)),'Walk uses a missing edge')
 const w=sq(p[a],p[b]),u=root(w)+1n
 ok(u*u>w,'Invalid upper rounding');upper+=u}
 const unit=10n**16n,D=sq(p[s],p[t])
 ok(15934984961922005n**2n*D<(unit*L[t])**2n&&(unit*upper)**2n<15934984961922006n**2n*D,'Ratio check failed')
 progress(5,'Finite witness verified on this device')
 }catch(e){postMessage({error:e.message||'Verification stopped'})}
 }
}
function verifyPanel(){
 return `<section class="checks"><div class="verifyhead"><small class="label">Verification　 /　 Main theorem · v4</small>
<h1>How to verify the proof</h1><p>The recorded Lean 4 replay accepted <a href="#lean/DT.Paper.main">DT.Paper.main</a>. To read the Lean statement without installing anything, choose 01. To rerun the full theorem, choose 03. The nonattainment addendum is a <a href="https://github.com/MercuryOM/delaunay-stretch/releases/tag/v4.1">separate extension</a>.</p></div>
<div class="approaches"><a href="#verify/inspect"><small>01　/　No installation</small><strong>Read the statement</strong>Definitions and evidence ↓</a><a href="#verify/example"><small>02　/　In this browser</small><strong>Check a finite example</strong>Exact integer arithmetic ↓</a><a href="#verify/replay"><small>03　/　On your computer</small><strong>Replay the theorem</strong>Lean kernel · about 49 min* ↓</a><a href="#verify/rebuild"><small>04　/　From source</small><strong>Rebuild from scratch</strong>Lean, Lake and Mathlib ↓</a></div>
<section class="quick" id="example"><div class="quicktitle"><div><small class="label">In your browser　 ·　 8.7 MB</small><h2>Verify the 104,949-site example</h2></div><button id="runFinite" class="solid">Run finite check</button></div>
<p>One click checks a single lower-bound example. No upload, no installation. This calculation cannot establish the universal upper bound or the exact supremum.</p>
<div class="checkline"><progress value="0" max="5" id="checkprogress"></progress><div role="status" id="checkstatus" aria-live="polite">Ready · no local result yet</div></div>
<div id="witnessresult" hidden><div class="eq">1.5934984961922005 &lt; ρ &lt; 1.5934984961922006</div><p>All 183,658 triangles passed orientation and coverage checks. All 262,368 interior edges passed strict local Delaunay tests. Distance labels bound every path from below, and an 8,544-edge walk bounds the shortest distance from above.</p></div>
<details><summary>What runs on my device?</summary><p>The worker checks the SHA-256 of the archived seed data, reconstructs the perturbed points, and checks the hull, mesh, incircle determinants, all 288,606 label inequalities and the walk using BigInt. The supplied labels and path are proposals. Use a recent browser with BigInt, Web Workers, Web Crypto and gzip DecompressionStream support. The digest checks input identity against the pinned value. It does not authenticate this site. No search algorithm needs to be trusted. For the mathematical reduction, see <a href="FINITE.md">FINITE.md</a>.</p><a href="verify.js">Browser code</a> · <a href="finite_graph.py">Reference Python checker</a> · <a href="finite-seeds.json.gz" download>Seeds</a> · <a href="network.html">Explore this graph</a></details></section>
<section class="quick" id="replay"><small class="label">Full formal theorem　 /　 Local replay</small><h2>Run the Lean kernel on your computer</h2>
<p>Checks both bounds in the archived v4 proof stream. No Mathlib build required. GitHub Pages cannot run your installed Lean kernel.</p>
<div class="row"><a class="btn solid" download href="Atlas-Replay-v4.zip">Download replay kit · 12 MB ↓</a> <a href="replay.py">Python script</a> · <a href="Verify.cmd" download>Windows script</a> · <a href="replay.sha256">SHA-256</a></div>
<ol><li><b>Prepare once.</b> Install <a href="https://www.python.org/downloads/">Python 3.10+</a> and <a href="https://github.com/leanprover/elan">Elan</a>. In a terminal run <code>elan toolchain install leanprover/lean4:v4.38.0-rc1</code>. The toolchain must include <code>leanchecker-paranoid</code>. Allow at least 2 GB free for the temporary proof and ZIP.</li>
<li><b>Extract the kit</b> to a new writable directory with a short path. It includes the source ZIP and a readable Python launcher. Review the script before running it.</li>
<li><b>Start once.</b> On Windows double-click <code>Verify.cmd</code>. On macOS or Linux open a terminal in the extracted folder and run <code>python3 -I -B replay.py</code>. Do not disable operating-system protections. The launcher downloads the <a href="https://github.com/MercuryOM/delaunay-stretch/releases/download/v4/Delaunay-Kernel.zip">214 MB kernel ZIP</a> if missing. For offline use, place that ZIP beside replay.py first.</li></ol>
<details><summary>Expected output and how to recover</summary><p>The launcher checks both archives, audits sources, inspects the 1.30 GB stream, then calls the pinned checker. Look for the final line below. Any earlier message, including “Static checks completed”, is insufficient.</p><pre>PASS: Lean kernel accepted the v4 export rooted at DT.Paper.main.</pre><p>To keep output, run <code>python -I -B replay.py &gt; replay.log 2&gt;&amp;1</code> on Windows, or substitute <code>python3</code> on macOS/Linux. After redirection, look in replay.log for progress.</p><p>*The original recorded kernel run took 2,937 seconds. Runtime and memory vary. If a download fails, download both ZIPs manually. If a hash differs, stop and obtain the original files. For a missing checker confirm the toolchain version and prefix. If the process exits early, check memory and free space and retry. A failed or interrupted run does not establish a result.</p></details>
</section></section>`}
let finiteTask
function setupVerify(where){
 document.querySelectorAll('.checks code, .wide>pre').forEach(el=>{
  if(!/^(elan toolchain|python3? -|cd work)/.test(el.textContent)||el.textContent.includes('> replay.log'))return
  const button=document.createElement('button');button.textContent='Copy';button.className='copyline'
  button.onclick=()=>copyText(el.textContent,button);el.after(button)
 })
 const run=$('runFinite'),progress=$('checkprogress'),status=$('checkstatus'),result=$('witnessresult')
 function end(){if(finiteTask)finiteTask.terminate();finiteTask=null;run.disabled=false;run.textContent='Run again'}
 function fail(s){status.textContent='Stopped · '+s;result.hidden=true;progress.value=0;end()}
 run.onclick=async()=>{
 run.disabled=true;run.textContent='Checking…';result.hidden=true;progress.value=0;status.textContent='Loading local witness data…'
 try{
 if(!window.Worker||!window.DecompressionStream||!window.crypto?.subtle)throw Error('Use a recent browser on HTTPS or localhost, or use the Python checker.')
 if(!window.atlasWitness)await new Promise((resolve,reject)=>{let s=document.createElement('script');s.src='finite-data.js';s.onload=resolve;s.onerror=()=>reject(Error('Witness data unavailable. Check the download.'));document.head.append(s)})
 if(!run.isConnected)return
 const url=URL.createObjectURL(new Blob(['('+finiteWorker.toString()+')()'],{type:'text/javascript'}))
 const w=finiteTask=new Worker(url);URL.revokeObjectURL(url)
 w.onerror=e=>fail(e.message||'Worker unavailable')
 w.onmessage=({data})=>{if(data.error){fail(data.error);return}progress.value=data.i;status.textContent=data.t;if(data.i===5){result.hidden=false;end()}}
 w.postMessage(window.atlasWitness)
 }catch(e){fail(e.message)}
 }
 if(['inspect','replay','example','rebuild'].includes(where))requestAnimationFrame(()=>$(where)?.scrollIntoView())
}
