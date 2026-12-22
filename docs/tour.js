// Storyboard for the v4 manuscript. Each entry cites a paper key, not a trace edge.
window.tour=(()=>{
const M=window.model,pi=Math.PI,{sin,cos,abs,sqrt,hypot,min,max,round,floor}=Math
const titles=['Detour','Disks','Saturation','Potential','Switch','Tracks','Copies','Guards','Limit']
const cards=[
['The question','How far can the mesh send you?','Scale the direct distance to 100 km. The orange walk is a shortest route along the edges of a triangulation with 104,949 sites. Even that walk takes almost 159.35 km.','ρ = <i>shortest walk</i> / <i>direct distance</i>','The sharp ceiling in the preprint is U ≈ 1.59349860184618 for all finite planar Euclidean Delaunay triangulations. To pin it down, we need both a universal bound and examples that approach it.','Play the walk or drag across the diagram. The moving point advances by path length.','A single graph demonstrates a lower bound only. The certified ratio for these terminals lies strictly between 1.5934984961922005 and 1.5934984961922006. The plot uses rounded coordinates and a sample of the edges. <a href="network.html">Inspect the full mesh ↗</a>','R2',1,0,1,'Finite witness','Shortest walk|Direct segment|Sampled edges'],
['Upper bound  /  Reduction','Replace the mesh with a chain','Follow a segment from p to q. Each crossed edge is a gate between two successive circumdisks. A gate has two ends, so the proof keeps two prefix distances.','pᵢ⁺ = min(pᵢ₋₁⁺ + cᵢ⁺, pᵢ₋₁⁻ + cᵢ⁻ + 2hᵢ)','Reach the upper end along its rail, or arrive below and pay the gate length 2hᵢ to cross. Charging circular arcs for rail steps bounds the cost of straight edges from above.','Scrub the segment to reveal the ordered disks. The highlighted chord is the next gate.','The example is a ten-site triangulation with strictly empty circumdisks. The recurrence is exact for forward rail travel. The reduction handles tied circles, collapsed gates and a query through intermediate sites separately.','D2',7,3,.48,'A crossed mesh','Exit gate|Query segment|Active disk'],
['Upper bound  /  Extremality','Why a slack gate cannot persist','Suppose a shortest forward route loses nothing by staying on its rail. At a slack gate, crossing costs more than the gap between the two arrival prices. This leaves room to move.','|p⁺ − p⁻| = 2|t| ≤ |AB| = 1.6','Rotate the two exterior pieces together. Each rail gains exactly what it loses on the other disk. The price stays fixed while the terminals move closer. After rescaling, the ratio rises.','Move to the right until the slack vanishes. The extra crossing route then ties.','This is the ordinary-neighbor variation in §4, illustrated with two unit disks. Here D(t) = 2√(1.36 + 1.2 cos t). The price stays 2(π − arccos 0.6) for |t| ≤ 0.8. The theorem is conditional on a minimum-count violating chain at a balanced maximum. Internal contacts require their own arguments.','C4',11,4,.56,'A two-disk variation','Gate AB|Moving terminals|Initial positions'],
['Upper bound  /  Accounting','Carry the saving forward','Once each internal gate is tight, its distance difference has only two signs. Follow one sign inside a unit disk. As the half-angle a falls, g changes to keep g + sin a fixed.','Q = r(a + F<sub>K</sub>)　 ·　 Q₀ − Q ≥ r(a₀ − a)','The drop in charge pays at least the mean rail cost. At a disk change the charge can rise by at most U times the horizontal advance of the centers. Add all steps and the intermediate charges cancel.','Scrub to compare the cost with the charge drop. The difference must stay nonnegative.','This slice uses r = 1, θ = 1, Z = 0, 0.65 ≤ a ≤ 1.5. Here y ≤ 0 so the analytic envelope is disabled. The plot evaluates all 1,000 coefficients of the published Chebyshev array. Other regions require a minimum over analytic translates and the polynomial, plus the separate switch test.','P1',14,5,.73,'Fixed sign · polynomial region','Moving gate|Fixed entry|Arc travelled'],
['Upper meets lower  /  Contact','The cheaper side changes','At the critical contact the upper endpoint T stays fixed. The other endpoint travels from V to W along the circle. The labels start with T above V in value and finish with W above T.','B − A = sin B + sin A','The full arc length equals the two chord lengths added together. This is where the switch inequality must allow equality. The zero-minimum condition selects U so that the comparison is sharp. Open Contact map to inspect the angle box.','Watch the label gap change sign. Intermediate points illustrate the arc, not new saturated gates.','In §6 the outgoing half-angle is increased to its contact value A. In §7 the same contact is read in reverse to design the turn. Here B ≈ 0.712253 and A ≈ 0.029358 radians. The endpoint differences are 2R sin B and 2R sin A. The global inequality also needs the outer and mixed cases.','W4',18,6,.86,'The critical contact','Switch arc|Endpoint chords|Circle through T, V, W'],
['Lower bound  /  Calibration','Run equality backwards','A sharp upper estimate suggests how to make a difficult example. Solve the differential equation for ξ. It determines a moving circle and two tracks whose labels grow at unit speed along their arcs.','ℓ₊ − ℓ₋ = 2r ξ(g) = |P₊P₋|','Every transverse chord spends exactly its length in label difference. The two tracks end at T and V, the entry to the critical switch.','Drag to move the generating circle. Compare its chord with the independently integrated labels.','The coordinates use §7 and the manuscript plotting parameters, with a dense DOP853 integration. Here a = arcsin ξ, P± = O + r exp(i(g ± a)), ℓ₊′ = r(1/cos a − 1), ℓ₋′ = r(1/cos a + 1). Their difference decreases at rate 2r. Only the right strip is shown.','L1',20,7,.64,'Calibrated strip','Tight chord|Upper track|Lower track'],
['Lower bound  /  Similarity','A turn inside a turn','The switch ends at a much smaller gate TW. It matches a reflected copy of the final part of the strip. Repeat the same attachment, shrinking by a factor of about 0.037 each time.','S(z) = E + k · <span style="text-decoration:overline">z − E</span>','The copies accumulate at E. The label there is fixed by a matching affine recursion. Mirror the construction to get the other terminal. Their label difference divided by their distance is U.','Zoom toward E. At each integer scale the same pattern returns with the vertical orientation reversed.','The plotted copies start at H, not at the beginning of the first strip. The map sends P₋(H) to T and P₊(H) to W. Labels transform by ℓ ↦ ℓ(T) + k(ℓ − ℓ₋(H)). The illustration truncates the infinite sequence. Guard sites are hidden.','L2',21,8,.3333333333,'Nested copies · moving scale','Switch arcs|Track pairs|Gate chords'],
['Lower bound  /  Exclusion','Block an expensive shortcut','The proposed edge AB is too short for its label jump. For AB to be legal, some open disk through A and B must contain no other site. Every possible center lies on one perpendicular bisector.','AB legal ⇒ lower limit ≤ center ≤ upper limit','One track site Q forces the center to one side. The actual guard d₀ forces it to the other. Their allowed intervals are disjoint, so no such disk exists.','Sweep the center along the bisector. Toggle d₀ to see what this extra site rules out.','This is a sampled local example from §7–8. Translate A to 0 and divide by B − A. Centers are ½ + it. Each other site x + iy requires 2yt ≤ x² + y² − x. Passing these two tests alone would not prove that AB exists. The full proof also tests the guards themselves, using 584 comparisons.','G7',26,9,.5,'Two witnesses · chord coordinates','Forbidden edge|Allowed by Q|Allowed by d₀'],
['Conclusion  /  General position','Why finite samples suffice','Approximate the labelled compact set by finite nets and perturb the sites into general position while protecting the required spokes. Long edges inherit the limiting comparisons. Short edges present a different risk.','sup ℛ<sub>gp</sub> ≤ sup ℛ ≤ U ≤ sup ℛ<sub>gp</sub>','An error per edge could accumulate without bound. A first-passage argument instead charges travel over controlled patches of a limiting path. This recovers the terminal label gap. The same two terminals work throughout.','Refine a sample of the tracks. The spacing illustrates approximation only. The plotted sites are neither the perturbed sets nor a certificate.','Read §§9–10 for the finite-net construction, first passages and countable cover. The equality specifies the supremum. The v4.1 nonattainment argument is separate. <a href="#audit">Review the formal statement →</a>','F8',29,10,.45,'Sampling the limit','Sampled sites|Underlying set|Terminal segment']
]
const $=s=>document.getElementById(s),mix=(a,b,t)=>a+(b-a)*t,at=(a,b,t)=>[mix(a[0],b[0],t),mix(a[1],b[1],t)],dist=(a,b)=>hypot(a[0]-b[0],a[1]-b[1]),polar=(o,r,a)=>[o[0]+r*cos(a),o[1]+r*sin(a)],fix=(x,n=4)=>x.toFixed(n),numbers=v=>String(v).padStart(2,'0')
let cur=0,t=0,frame,watch,guard=true,playing=false,pen,W,H,S,ox,oy,unit
const orange='#ff9c5c',mint='#84e5ce',chalk='#edf7f4',ice='#83b9e7',gray='#88a9b1',dim='#4b747d',ink='#0b2930'
let lengths=[0];M.route.slice(1).forEach((p,i)=>lengths.push(lengths[i]+dist(p,M.route[i])))
function frameAt(a,b,width,height){S=min(W/width,H/height);ox=W/2-S*a;oy=H/2+S*b}
function pos(p){return [ox+S*p[0],oy-S*p[1]]}
function stroke(arr,c,w=1.6,dash=[],fill=null){pen.beginPath();arr.forEach((p,i)=>pen[i?'lineTo':'moveTo'](...pos(p)));pen.lineWidth=w;pen.setLineDash(dash);if(fill){pen.fillStyle=fill;pen.fill()}pen.strokeStyle=c;pen.stroke();pen.setLineDash([])}
function disk(p,r,c=dim,fill=null,w=1.25){pen.beginPath();pen.arc(...pos(p),r*S,0,2*pi);if(fill){pen.fillStyle=fill;pen.fill()}pen.strokeStyle=c;pen.lineWidth=w;pen.stroke()}
function dot(p,c=mint,r=4){disk(p,r*unit/S,ink,c,1.4)}
function textAt(x,y,s,c=chalk,size=15,align='center',ser=false){pen.font=(ser?'italic ':'')+size*unit+'px '+(ser?'Georgia':'Consolas, monospace');pen.textAlign=align;pen.textBaseline='middle';pen.fillStyle=c;pen.lineWidth=3;pen.strokeStyle=ink;pen.strokeText(s,x,y);pen.fillText(s,x,y)}
function label(p,s,dx=0,dy=-18,c=chalk){let [x,y]=pos(p);textAt(x+dx*unit,y+dy*unit,s,c,18,'center',true)}
function arc(o,r,a,b,c,w){stroke(Array.from({length:100},(_,i)=>polar(o,r,mix(a,b,i/99))),c,w)}
function stats(...values){$('nums').innerHTML=values.map(([k,v])=>'<div class="datum"><label>'+k+'</label><strong>'+v+'</strong></div>').join('')}
function spot(p,c=orange){disk(p,12*unit/S,'transparent',c+'35');dot(p,c,6)}
function witness(){
 frameAt(0,-.09,3.05,2.56)
 pen.beginPath();for(let [a,b,c,d] of M.edges){pen.moveTo(...pos([a,b]));pen.lineTo(...pos([c,d]))}
 pen.lineWidth=.75;pen.strokeStyle='#75bfb937';pen.stroke()
 let route=M.route,a=route[0],b=route.at(-1),value=t*lengths.at(-1),i=max(1,lengths.findIndex(v=>v>=value)),p=at(route[i-1],route[i],(value-lengths[i-1])/(lengths[i]-lengths[i-1]))
 stroke(route,dim,2);stroke([a,b],mint,1.6,[6,6]);stroke([...route.slice(0,i),p],orange,3.6);dot(a,chalk);dot(b,chalk);label(a,'s',-17,0);label(b,'t',17,0);spot(p)
 label([0,a[1]],'100 km',0,18,mint)
 if(W>590){textAt(20,24,'104,949 sites',gray,13,'left');textAt(20,45,'288,606 edges',gray,13,'left');textAt(W-18,H-21,'Sampled mesh',gray,12,'right')}
 stats(['Walked',fix(t*159.34984961922,2)+' km'],['Total route','159.34985 km'],['Ratio','1.5934984962'])
}
function chain(){
 frameAt(3.3,0,7.8,3.35)
 const pts=M.mesh,N=M.disks,i=min(7,floor(t*8)),[o,r,f]=N[i]
 for(let [j,[center,rad,face]] of N.entries()){
 if(j<=i)disk(center,rad,j===i?ice:dim,j===i?'#76bfea1f':null)
 stroke([...face,face[0]].map(v=>pts[v]),j<=i?mint:dim,1.4,[],j===i?'#8adcc332':null)
 }
 let gates=[[0,0]]
 for(let k=1;k<N.length;k++)gates.push(N[k][2].filter(n=>N[k-1][2].includes(n)))
 gates.push([9,9])
 let cross=([j,k])=>j===k?pts[j]:at(pts[j],pts[k],pts[j][1]/(pts[j][1]-pts[k][1]))
 stroke([pts[0],pts[9]],gray,1,[5,5]);stroke([pts[0],at(cross(gates[i]),cross(gates[i+1]),t*8-i)],mint,3)
 let [a,b]=gates[i+1].map(k=>pts[k]).sort((a,b)=>b[1]-a[1])
 stroke([a,b],orange,3.5);pts.forEach(z=>dot(z,chalk));dot(o,ice,3);label(o,'O',8,-14,ice)
 if(i<7){label(a,'A',0,-16,orange);label(b,'B',0,17,orange);dot(a,orange);dot(b,orange)}
 label(pts[0],'p',-16,0);label(pts[9],'q',16,0)
 stats(['Disk',i+1+' / 8'],['Radius',fix(r,3)],['Gate length',i===7?'Terminal':fix(dist(a,b),3)])
}
function slack(){
 frameAt(0,0,4.05,2.55)
 let b=.8*t,a=Math.acos(.6),L=[-.6,0],R=[.6,0],p=polar(L,1,pi+b),q=polar(R,1,b),A=[0,.8],B=[0,-.8]
 for(let z of [L,R]){disk(z,1,dim,'#457b8222');dot(z,gray,3)}
 stroke([[-1.6,0],[1.6,0]],gray,1.3,[6,5]);stroke([p,q],mint,1.7,[7,4])
 stroke([p,L],dim);stroke([q,R],dim)
 arc(L,1,pi+b,a,mint,3);arc(R,1,pi-a,b,mint,3);arc(L,1,pi+b,2*pi-a,ice,3);arc(R,1,pi+a,2*pi+b,ice,3)
 stroke([A,B],orange,3)
 for(let z of [p,q])spot(z,mint)
 dot(A,orange);dot(B,orange);label(A,'A',0,-18);label(B,'B',0,18);label(p,'p',-18,6);label(q,'q',18,-6)
 let X=pi-a
 label(polar(L,1,2.14),fix(X+b,3),-25,-16,mint);label(polar(L,1,-1.88),fix(X-b,3),-20,17,ice)
 label([0,0],t===1?'Tight':'Slack',34,-13,orange)
 stats(['Slack',fix(1.6-2*b)],['Terminal gap',fix(dist(p,q))],['Price / gap',fix(2*X/dist(p,q),6)])
}
function potential(){
 frameAt(0,0,3.5,2.6)
 let [a,g,y,Q]=M.potential[round(t*400)],c=[0,0],start=M.potential[0],entry=[start[1]+1.5,start[1]-1.5],top=polar(c,1,g+a),bot=polar(c,1,g-a)
 disk(c,1,dim,'#45859317');stroke([[-1.2,0],[1.2,0]],dim,1.2,[4,5])
 stroke(entry.map(b=>polar(c,1,b)),mint,2,[6,4])
 arc(c,1,entry[0],g+a,ice,4);arc(c,1,entry[1],g-a,ice,4)
 stroke([top,c,bot],gray,1.2);arc(c,.24,g-a,g+a,gray,1.5);stroke([c,polar(c,1.18,g)],mint,1.3,[4,5]);stroke([top,bot],orange,3);dot(c,gray,3);dot(top,orange);dot(bot,orange);label(top,'A',6,-15);label(bot,'B',9,14)
 label([-.52,.15],'a = '+fix(a,3));label([-.52,-.14],'g = '+fix(g,3))
 let cost=start[0]-a,drop=start[3]-Q
 stats(['Mean cost',fix(cost)],['Charge drop',fix(drop)],['Surplus',fix(drop-cost)])
}
let boxMode=false,row=50,heat
function contact(){
 const n=min(H-60,W-85),x=(W-n)/2,y=(H-n)/2,ix=round(t*100),g=x+ix*n/100,b=y+(100-row)*n/100
 if(!heat){
 heat=document.createElement('canvas');heat.width=heat.height=101;const h=heat.getContext('2d')
 M.box.forEach((line,j)=>line.forEach((v,i)=>{
 const w=sqrt(max(0,v)/162),b=round(w*10)/10
 h.fillStyle='rgb('+[mix(11,122,b),mix(53,206,b),mix(64,184,b)].join(',')+')';h.fillRect(i,100-j,1,1)
 }))
 }
 pen.drawImage(heat,x,y,n,n)
 pen.setLineDash([4,3]);pen.strokeStyle=chalk;pen.lineWidth=1
 pen.beginPath();pen.moveTo(g,y);pen.lineTo(g,y+n);pen.moveTo(x,b);pen.lineTo(x+n,b);pen.stroke();pen.setLineDash([])
 pen.fillStyle=orange;pen.beginPath();pen.arc(g,b,5,0,pi*2);pen.fill()
 textAt(W/2,H-8,'g − g₀   (µrad)',chalk,13)
 textAt(W/2,14,'b − b₀   (µrad)',chalk,13)
 for(let v of [-20,0,20]){textAt(x+n*(.5+v/40),H-23,v,gray,12);textAt(x-13,y+n*(.5-v/40),v,gray,12,'right')}
 stats(['g − g₀',fix(.4*(ix-50),1)+' µrad'],['b − b₀',fix(.4*(row-50),1)+' µrad'],['(M − M₀) × 10¹²',fix(M.box[row][ix],3)])
}
function mapAt(e){
 const rect=$('plot').getBoundingClientRect(),n=min(H-60,W-85)
 let x=e.clientX-rect.left,y=e.clientY-rect.top
 row=round(100*max(0,min(1,.5-(y-H/2)/n)));seek(.5+(x-W/2)/n)
}
function modeSwitch(){
 boxMode=!boxMode;row=50;seek(boxMode?.5:.86)
 $('contact').textContent=boxMode?'Switch arc':'Contact map'
 $('bval').hidden=!boxMode
 $('explainMap').hidden=!boxMode
 $('colorkey').hidden=boxMode
 $('figtitle').textContent=boxMode?'Fig. 05b  /  Zero minimum':'Fig. 05  /  The critical contact'
 if(boxMode)$('bval').value=50
}

function turn(){
 if(boxMode){contact();return}
 let {O,R,T,V,W:B,G,A}=M,angle=G-M.B+2*t*(M.B-A),p=polar(O,R,angle),change=2*R*(M.B-A)*t-dist(V,T)
 frameAt(...O,1.84,1.5);disk(O,R,dim,'#31656e27')
 stroke([V,T,B],mint,1.8,[5,4]);stroke([O,p],gray);stroke([T,p],gray,1,[4,4])
 arc(O,R,G-M.B,G+M.B-2*A,gray,2)
 arc(O,R,G-M.B,angle,orange,4);dot(O,gray,3);dot(T);dot(B);dot(V);spot(p)
 label(O,'O*',-18,0);label(T,'T',7,-18);label(B,'W',20,12);label(V,'V',6,18)
 label([O[0]-.18,O[1]+.07],change<-.000001?'T higher':change>.000001?'Arc higher':'Equal',0,0)
 textAt(...pos([O[0]-.18,O[1]-.06]),'Δ = '+fix(change,4),orange,14)
 stats(['Arc travelled',fix(dist(V,T)+change)],['|TV| + |TW|',fix(dist(V,T)+dist(T,B))],['Label gap',fix(change,5)])
}
function tracks(){
 let a=M.tracks,i=round(t*(a.length-1)),[g,u,v,o,r,l,b]=a[i]
 frameAt(.24,-.22,2.78,2.19)
 disk(o,r,dim,'#598e9b16')
 for(let j=0;j<a.length;j+=20)stroke([a[j][1],a[j][2]],'#91b8bc55',.9)
 for(let j of [1,2]){stroke(a.map(d=>d[j]),gray,1.2);stroke(a.slice(0,i+1).map(d=>d[j]),j==1?mint:ice,4)}
 stroke([u,o,v],gray,1.1,[5,4]);dot(o,gray,3);label(o,'O',-14,-12)
 stroke([u,v],orange,3);spot(u,mint);spot(v,ice);label(u,'P₊',13,-16,mint);label(v,'P₋',15,12,ice)
 label(at(u,v,.5),'2rξ',26,0,orange)
 stats(['Angle g',fix(g,4)],['Chord length',fix(dist(u,v),7)],['Label gap',fix(l-b,7)])
}
function copies(){
 let s=3*t,k=M.k,origin=M.E
 frameAt(-.08,-.15*cos(pi*s),2.65,2.54)
 function pt(p,n){return [(p[0]-origin[0])*k**(n-s),(p[1]-origin[1])*k**(n-s)*(n%2?-1:1)]}
 for(let j=0;j<6;j++){
 let rows=j===0?M.tracks:M.tail
 for(let i=0;i<rows.length;i+=j===0?28:12)stroke([pt(rows[i][1],j),pt(rows[i][2],j)],'#77adca88',1)
 for(let i of [1,2])stroke(rows.map(r=>pt(r[i],j)),mint,2.6)
 let turn=Array.from({length:90},(_,i)=>pt(polar(M.O,M.R,M.G-M.B+2*(M.B-M.A)*i/89),j))
 stroke(turn,orange,3)
 for(let v of [M.V,M.W])stroke([pt(M.T,j),pt(v,j)],ice,1.4)
 if(abs(j-s)<.38){label(pt(M.V,j),'V'+j,-24,-4);label(pt(M.T,j),'T'+j,-39,-16)}
 }
 spot([0,0],chalk);label([0,0],'E',18,0)
 stats(['Zoom',fmtScale(1/k**s)+'×'],['Scale factor',fix(k,6)],['ℓ(E) / Re E',fix(M.ellE/M.E[0],9)])
}
function fmtScale(n){return n>=100?n.toFixed(0):n.toFixed(2)}
function block(){
 let [[a,b,z,q],l,u,lo,hi]=M.blocked
 function norm(p){let [x,y]=[b[0]-a[0],b[1]-a[1]],d=x*x+y*y;return [((p[0]-a[0])*x+(p[1]-a[1])*y)/d,((p[1]-a[1])*x-(p[0]-a[0])*y)/d]}
 let v=t*1.1-.55,c=[.5,v],r=hypot(.5,v)
 frameAt(.5,0,2.13,2.84)
 stroke([[.5,-1.3],[.5,1.3]],gray,1,[5,6])
 stroke([[.5,lo],[.5,1.22]],mint,5)
 if(guard)stroke([[.5,-1.22],[.5,hi]],ice,5)
 disk(c,r,chalk,'#6fbebc16');stroke([[0,0],[1,0]],orange,3)
 dot([0,0],orange);dot([1,0],orange);dot(c,chalk)
 label([0,0],'A',-24,-21);label([1,0],'B',15,-15);label(c,'O',-18,9)
 for(let [p,name,on] of [[q,'Q',true],[z,'d₀',guard]])if(on){let f=norm(p),inside=dist(f,c)<r;dot(f,inside?'#ff8073':mint,5);label(f,name,-12,name==='Q'?25:-22)}
 label([.5,lo],'t ≥ '+fix(lo,3),57,-5,mint)
 if(guard)label([.5,hi],'t ≤ '+fix(hi,3),58,4,ice)
 stats(['Center t',fix(v,3)],['Jump / length',fix(abs(l-u)/dist(a,b),4)],['Inside disk',[v<lo?'Q':'',guard&&v>hi?'d₀':''].filter(Boolean).join(' + ')||'Neither'])
}
function limit(){
 frameAt(0,-.04,3.25,2.5)
 let N=round(3*2**(t*5))
 for(let f of [-1,1]){
 let mirror=([x,y])=>[f*x,y],e=mirror(M.E)
 let curves=[Array.from({length:201},(_,i)=>polar([0,0],1,pi/2-2*M.X*i/200)),M.tracks.map(r=>r[1]),M.tracks.map(r=>r[2]),Array.from({length:201},(_,i)=>polar(M.O,M.R,M.G-M.B+2*(M.B-M.A)*i/200))]
 for(let arr of curves){let mesh=Array.from({length:N+1},(_,i)=>mirror(arr[round(i*(arr.length-1)/N)]));stroke(arr.map(mirror),mint,2);stroke(mesh,orange,1);for(let z of mesh)dot(z,orange,N<15?3.6:2.3)}
 spot(e,chalk);label(e,f===1?'E':'E′',f*18,-8)
 }
 stroke([[-M.E[0],M.E[1]],M.E],ice,1.5,[5,5])
 let a=2*M.X;stats(['Steps per arc',N],['Arc length',fix(a,6)],['Polygon length',fix(2*N*sin(a/(2*N)),6)])
}
const draw=[witness,chain,slack,potential,turn,tracks,copies,block,limit]
function paint(){
 let c=$('plot');if(!c)return
 let rect=c.getBoundingClientRect();W=rect.width;H=rect.height;if(!W||!H)return
 let d=min(3,window.devicePixelRatio||1);if(c.width!==round(W*d)||c.height!==round(H*d)){c.width=round(W*d);c.height=round(H*d)}
 pen=c.getContext('2d');pen.setTransform(d,0,0,d,0,0);pen.clearRect(0,0,W,H);pen.lineJoin='round';pen.lineCap='round';unit=min(1.12,max(.8,W/600))
 draw[cur]();$('progress').value=round(t*1000);$('pct').value=round(t*100)+'%'
}
function stop(){cancelAnimationFrame(frame);playing=false;if($('play'))$('play').textContent=t===1?'↻ Replay':'▶ Play'}
function toggle(){if(playing){stop();return}
 if(t>=.999)t=0;playing=true;$('play').textContent='Ⅱ Pause'
 let prev=performance.now();function loop(now){if(!playing)return;t=min(1,t+speed*min(65,now-prev)/1000/(cur===6?14:8));prev=now;paint();if(t<1)frame=requestAnimationFrame(loop);else stop()}
 frame=requestAnimationFrame(loop)}
function seek(v){t=max(0,min(1,v));stop();paint()}
function leave(){stop();watch?.disconnect()}

function open(a){
 boxMode=false;cur=max(0,min(8,parseInt(a||'1',10)-1||0));guard=true
 let [part,title,desc,formula,explain,hint,more,key,page,step,start,cap,legend]=cards[cur]
 t=start
 const addr=i=>'#tour/'+(i+1),num=numbers(cur+1)
 $('app').innerHTML=`<section id="tour"><div class="mast"><div><div class="mono">Visual proof　 /　 Euclidean plane　 ·　 v4 preprint</div><h1>The exact stretch factor of planar Delaunay triangulations</h1><div class="byline">MercuryOM <i></i> Not peer reviewed <i></i> <a href="#audit">Lean replay record</a><i></i> <a href="Review-guide.pdf" target="_blank">Review guide ↗</a></div></div><a class="btn" href="Delaunay.pdf" target="_blank">Full paper ↗</a></div>
<div class="proofnav" aria-label="Scenes" id="tseq">${titles.map((name,i)=>'<a href="'+addr(i)+'" '+(i===cur?'class="chosen" aria-current="step"':'')+'><small>'+numbers(i+1)+'</small>'+name+'</a>').join('')}</div>
<div class="deck">
<section class="figure" id="figure"><div class="fighead"><span id="figtitle">Fig. ${num}　/　${cap}</span>${cur===4?'<button id="contact">Contact map</button>':''}<button id="expand" aria-label="Fullscreen diagram">⛶</button></div>
<div class="stage"><canvas id="plot" role="img" aria-label="${title}. ${hint}"></canvas></div>
<div class="readouts" id="nums"></div>
<input hidden type="range" id="bval" aria-label="Vertical coordinate b" min="0" max="100" style="width:90%;margin:5px auto"><div class="toolbar"><button class="play" id="play">▶ Play</button><button id="reset" title="Return to start" aria-label="Return to start">↤</button><label class="scrub"><input type="range" min="0" max="1000" value="${t*1000}" id="progress" aria-label="Animation progress"></label><output id="pct"></output>${cur===7?'<button id="guard">Hide d₀</button>':''}<button id="speed" aria-label="Playback speed">1×</button></div>
</section>
<article class="reading"><div class="noteid">${num} / 09　 ·　 ${part}</div><h2>${title}</h2><p>${desc}</p><div class="identity">${formula}</div><p>${explain}</p><div class="hint">${hint}</div>${cur===4?'<div class="hint" id="explainMap" hidden><hr>Drag in the angle box or use the two sliders. Darker bands indicate less margin. Each reading subtracts the value at the box center. The map samples the analytic comparison in Definition 2.1, not the full switch proof. <a href="Delaunay.pdf#page=3" target="_blank">Definition ↗</a></div>':''}<details class="notes"><summary>Assumptions &amp; derivation</summary><p>${more}</p><p>${anchor(key)}</p></details>
<div class="stepfoot">${cur?'<a href="'+addr(cur-1)+'" class="outline" aria-label="Previous step">←</a>':''}<a href="Delaunay.pdf#page=${page}" target="_blank">p. ${page} ↗</a> · <a href="#atlas/${step}">Map</a> · <a href="${slug(cur===0?0:keys[key][2][0])}">${key} Lean</a><a class="btn solid" href="${cur===8?'#audit':addr(cur+1)}">${cur===8?'Audit':titles[cur+1]} →</a></div>
</article></div>
<div class="keyline" id="colorkey">${legend.split('|').map((s,i)=>'<b style="--legend:'+['#ec8039','#239989','#6297c8'][i]+'">'+s+'</b>').join('')}<span>Numerical illustration · see paper for proof</span></div>
<div class="method"><div><small class="noteid">Research context</small><h3>What changes in this proof?</h3><p>Disk chains and two-sided accounting build on Xia, Xia–Zhang and Mo–Cheng–Ding. The argument restricts the prefix gap at a selected extremum, then follows equality backwards to build matching examples.</p><a href="#overview">Prior work and references →</a></div><div><small class="noteid">Sharp value　 /　 Definition 2.1</small><h3>U ≈ 1.59349860184618149762</h3><p>A scalar differential equation and a zero minimum specify U. The construction and universal bound meet at this same value. The v4.1 addendum on nonattainment is separate.</p><a href="${slug(idOf.get('DT.Article.ZeroMinimum'))}">Inspect the analytic definition →</a></div></div>
<div class="sub">OpenAI Codex and Google Gemini contributed substantially to the proof, formalization, software and writing. See p. 31. The visual tour is an AI-assisted reading aid. <a href="scene-notes.html">Figure sources and limitations</a></div></section>`
 let seq=$('tseq'),item=seq.querySelector('.chosen');seq.scrollLeft=item.offsetLeft-seq.offsetLeft-(seq.clientWidth-item.clientWidth)/2
 $('progress').oninput=e=>seek(e.target.value/1000)
 $('play').onclick=toggle;$('reset').onclick=()=>seek(0)
 $('speed').onclick=e=>{speed=speed===1?.5:speed===.5?2:1;e.target.textContent=speed+'×'};speed=1
 if(cur===7)$('guard').onclick=e=>{guard=!guard;e.target.textContent=guard?'Hide d₀':'Show d₀';paint()}
 if(cur===4){$('contact').onclick=modeSwitch;$('bval').oninput=e=>{row=+e.target.value;stop();paint()}}
 let c=$('plot');const scrub=e=>{if(boxMode){mapAt(e);$('bval').value=row;return}let rect=c.getBoundingClientRect();seek((e.clientX-rect.left)/rect.width)}
 c.onpointerdown=e=>{c.setPointerCapture(e.pointerId);scrub(e)}
 c.onpointermove=e=>{if(c.hasPointerCapture(e.pointerId))scrub(e)}
 $('expand').onclick=()=>{if(document.fullscreenElement)document.exitFullscreen();else if($('figure').requestFullscreen)$('figure').requestFullscreen();else $('figure').classList.toggle('expanded')}
 watch=new ResizeObserver(paint);watch.observe(c);paint();stop()
}
let speed=1
return {leave,open}
})()

