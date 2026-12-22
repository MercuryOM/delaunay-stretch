// A mathematical reading order. Formal references are in the Lean trace.
function startPage(){
const icons=[
'<circle cx="21" cy="26" r="16"/><circle cx="43" cy="23" r="17"/><circle cx="65" cy="26" r="16"/><path d="M5 26H81" stroke-dasharray="3 3"/><path class="bold" d="M5 26Q10 5 30 13Q43 0 56 13Q76 5 81 26M30 13L34 37M56 13L52 37"/>',
'<circle cx="31" cy="26" r="20"/><circle cx="55" cy="26" r="20"/><path d="M11 26H75" stroke-dasharray="3 3"/><path class="bold" d="M43 10V42M14 36L72 16"/><circle class="fill" cx="14" cy="36" r="3"/><circle class="fill" cx="72" cy="16" r="3"/>',
'<path d="M9 6V44H80M10 40L77 9" stroke-dasharray="3 3"/><path class="bold" d="M11 12Q31 20 43 30T77 41 M11 43Q31 39 43 30T77 11"/><circle class="fill" cx="43" cy="30" r="3.6"/>',
'<path class="bold" d="M8 6Q41 6 54 21T78 31M8 46Q41 46 54 31T78 31"/><path d="M13 6V46M23 7V45M33 9V43M43 13V39M52 19V33M61 27V29"/><circle class="fill" cx="78" cy="31" r="3"/>',
'<circle cx="36" cy="26" r="20"/><path d="M6 26H79M36 3V49" stroke-dasharray="3 3"/><path class="bold" d="M17 26H55"/><circle class="fill" cx="28" cy="33" r="3"/><circle class="fill" cx="45" cy="18" r="3"/>',
'<path class="bold" d="M5 38Q43 -20 81 38"/><path d="M5 38L24 16 43 9 62 16 81 38M5 38H81" stroke-dasharray="3 2"/>'+[[5,38],[24,16],[43,9],[62,16],[81,38]].map(([x,y])=>'<circle cx="'+x+'" cy="'+y+'" r="3" class="fill"/>').join('')]
const items=[
['Reduce to a disk chain','A hypothetical violation yields a chain with two distance labels per gate.',2,3,5],
['Force every gate tight','At a selected maximum, a slack gate permits a variation contradicting extremality.',3,4,10],
['Pay for changes of side','A potential bounds rail costs. Its intermediate terms cancel across disks and switches.',4,5,14],
['Follow equality backwards','The same ODE generates two tracks. At the critical switch a reflected, smaller copy fits.',6,7,19],
['Rule out shortcuts','Guards block exterior edges. Their own edges must also respect the label differences.',8,9,22],
['Pass to finite samples','First passages control short edges. General-position examples approach U with fixed terminals.',9,10,26]]
function branch(j){
return '<section class="arm '+(j?'lb':'ub')+'"><div class="flowtitle"><b>'+(j?'Lower bound':'Upper bound')+'</b><span>'+(j?'A sequence of examples':'Every legal triangulation')+'</span><em>τ '+(j?'≥':'≤')+' U</em></div>'+items.slice(j*3,j*3+3).map(([title,summary,scene,map,page],i)=>`<div class="stop"><a class="stepmain" href="#tour/${scene}"><svg viewBox="0 0 86 52" aria-hidden="true">${icons[i+3*j]}</svg><div><strong>${title}</strong><span>${summary}</span></div></a><div class="sideref"><a href="#tour/${scene}">▶ View</a><a href="#atlas/${map}">Proof</a><a href="Delaunay.pdf#page=${page}" target="_blank">p. ${page} ↗</a></div></div>`).join('')+'</section>'}
const fork='<svg class="fork" viewBox="0 0 1000 26" preserveAspectRatio="none" aria-hidden="true"><path d="M500 0V6Q500 13 493 13H254Q246 13 246 21V26M500 0V6Q500 13 507 13H746Q754 13 754 21V26" fill="none" stroke="currentColor" stroke-width="1.6"/></svg>'
app.innerHTML=`<section class="front">
<div class="fronttop"><div><div class="stamp">MercuryOM　 /　 Research preprint · v4</div>
<h1>The exact stretch factor of planar Delaunay triangulations</h1>
<div class="proofpass"><strong>✓　End-to-end Lean 4 verification passed</strong><span>Both bounds · <a href="#lean/DT.Paper.main">DT.Paper.main</a></span><a href="records/graph-kernel.log" target="_blank">Kernel log ↗</a><a class="verifycta" href="#verify">Verify it yourself →</a></div>
<p>Let τ be the supremum of shortest-path distance divided by direct distance over all distinct site pairs and all legal triangulations.</p></div>
<div class="paperlinks"><a class="btn solid" href="Delaunay.pdf" target="_blank">Read paper ↗</a><a href="#lean/DT.Paper.main">Lean theorem →</a></div></div>
<div class="spine"><a href="#atlas/2" class="analytic"><div><span>Shared parameter · §2</span><b>U ≈ 1.59349860184618</b></div><div>A scalar ODE defines a profile. A zero minimum of the switch margin links the universal bound to the matching construction.</div></a><a href="#tour/5" class="turnlink">See the critical switch ↗</a></div>
${fork}<div class="arms">${branch(0)}${branch(1)}</div>${fork.replace('class="fork"','class="fork flip"')}
<div class="join"><a href="#atlas/11"><small>THEOREM 1.1</small><b>τ = sup ℛ<sub>gp</sub> = U</b></a><span>Even with no three sites collinear and no four cocircular, the same two terminals can approach U.</span><a class="endlink" href="#tour/1">▶　Visual tour</a></div>
<div class="ribbon"><span>Lean kernel accepted the v4 proof of <a href="#lean/DT.Paper.main">DT.Paper.main</a></span><a href="#verify/inspect">Verification scope →</a><a href="Review-guide.pdf" target="_blank">One-page guide ↗</a><a href="#files">Sources &amp; logs →</a></div>
<section class="context"><div><h2>Where to challenge the argument</h2><p><a href="#tour/3">Saturation.</a> Why can the proof discard slack gates without assuming symmetry? Check the ordinary rotation first, then the contact cases in §4.</p><p><a href="#tour/8">Shortcuts.</a> Why can a path through the finite samples never gain a fixed amount by skipping a whole scale? Compare the guards in §8 with the first-passage argument in §9.</p></div>
<div><h2>Exact value and verification scope</h2><p>The preprint identifies the exact supremum with the unique solution of <a href="Delaunay.pdf#page=3" target="_blank">Definition 2.1</a>. The rounded decimal above is for orientation. The proof builds on <a href="#overview">earlier disk-chain and potential arguments</a>.</p><p>The map gives a mathematical reading order. <a href="#lean/DT.Paper.main">Lean trace</a> shows actual project references. The <a href="${doi}">v4.1 nonattainment supplement</a> passed a separate incremental check using the v4 imports. It is outside the v4 proof stream. The preprint has not been peer reviewed.</p></div></section>
<div class="foot">OpenAI Codex and Google Gemini contributed substantially to the mathematics, formalization, software and writing. See <a target="_blank" href="Delaunay.pdf#page=31">p. 31</a>. This atlas is an AI-assisted reading aid.</div></section>`
}

