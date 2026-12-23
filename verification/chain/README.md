# Corollary 11.2 — Sharpness of the disk-chain reduction

The entry point is DT.DiskChain.sharpness in DiskChain.lean. Its statement has no hypotheses. It proves nonemptiness, the least upper bound, equality of two suprema, the analytic characterization of the chain supremum and the equivalence of the two universal bounds at every real level.

## Reading the definitions

Use Mo, Cheng and Ding, [arXiv:2609.07979v6, Definitions 2.1–2.2](https://arxiv.org/pdf/2609.07979v6#page=12). Their [Section 8](https://arxiv.org/pdf/2609.07979v6#page=47) asks whether the optimal constants coincide. The disk chart used in the formalization is described below. References to section and corollary numbers in these sources follow the later manuscript. The identification of that coordinate presentation with the prose definitions is a mathematical reading of the definitions. The external paper is not imported as a theorem.

* Series and Chain (lines 19–30) use a nonempty sequence of disks of positive radius. With center (x,h) and radius r, set a = arccos(−h/r). Both axial intersections exist and are distinct. Measured from the upward and downward verticals, respectively, the two arcs have parameters in [−a,a] and [−(π−a),π−a]. DiskData in Geometry.lean records the four endpoint parameters and each interval's order. Its cost stores the arc lengths r times the parameter increments and the length of the exit chord. Entry and the final condition select the two outer axial endpoints. A one-disk chain uses the last constructor alone.
* At a join the same two sites have opposite strict signs (C1). Their circles meet nowhere else by gate_geometry (line 34), since the center abscissae are strictly ordered (C2). The next axial crossing is strictly farther right (C3), with atX from Ordinate.lean. DiskData.order allows a zero rail (C4). No triangulation, symmetry or balance assumptions enter Chain.
* Link (line 152) and Path use columns numbered by the number of disks traversed. Every internal label has its own vertex, even at coincident sites. The two terminal columns each have a single incident vertex. Both rail directions are allowed. Only internal columns have rungs. The two arcs for one disk can give parallel edges. Each walk carries its actual length.
* minimum (line 256) establishes an attained minimum over unrestricted walks. Projecting a walk from Walk.lean identifies the two copies of each terminal and erases zero terminal steps. The prefix labels bound every walk from below, including reverse rails. span_eq (line 272) checks the Euclidean denominator. The set ratios (line 280) uses the infimum of these walk lengths, independently of the analytic constant.
* upper bounds the price directly from the first extension. above constructs a witness at each smaller level using the mesh counterexample, the measured chain, strict reduction and of_strict. This route needs no external reduction theorem. Neither equality of individual mesh and chain distances nor nonattainment for abstract chains is asserted.

## Running the check

Use the verification directory of the complete source bundle linked from the parent guide. Build the 649 modules and the two interfaces as in its README. From the directory containing this file run

    python -B -X utf8 verify.py --v4 ../verification

Add --packages PATH_TO_DOT_LAKE_PACKAGES for an external cache. Pass --work PATH if using a nondefault base build and --out PATH for a new run directory. The default run directory must not exist. All file digests are recorded in SHA256SUMS. The included Nonattainment.lean is identical to the one in the separate first extension.

The script compiles both extensions. ChainAudit.lean imports the compiled base and replays both new modules together via Lean's kernel, then traverses the dependencies of five declarations. Expect 13 + 70 fresh declarations and no new axioms. The only axioms reachable from these roots are propext, Classical.choice and Quot.sound. The incremental replay trusts its imported environment. The single-root base export alone does not check either extension. The included DiskChain.log and ChainAudit.log record one successful run.
