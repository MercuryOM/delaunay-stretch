# Nonattainment of the sharp planar Delaunay stretch factor

[One-page note](Note.pdf) · [Insertion for Section 10](Corollary.tex) · [Lean proof](Nonattainment.lean) · [Local run](Verification.log) · [Kernel and dependency checks](Audit.lean)

**Result.** In the definitions of the v4 preprint, the shortest-path ratio for any pair of distinct sites in any finite planar Euclidean Delaunay triangulation is strictly less than U. The supremum over those ratios is not a member of the ratio set. All legal choices of diagonals are covered. There is no assertion of a uniform gap for fixed site count.

The file Nonattainment.lean imports the v4 DelaunayGraph module. The main declarations are in the namespace DT.Nonattainment. In particular

    strict_ratio {U : ℝ} (e : Article.ZeroMinimum U)
        {S : Finset Plane} {G : SimpleGraph Plane} (d : Delaunay S G)
        {x y : Plane} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
        pathDist G x y / dist x y < U

    supremum_not_attained :
        sSup (ratios (fun _ => True)) ∉ ratios (fun _ => True)

The second theorem is unconditional. It uses the previously established identification of the supremum with the unique solution of the analytic condition.

## Proof map

| Line | Declaration | Role |
| ---: | --- | --- |
| 46 | local_certificate | Assembles the verified local tests for every solution, using the analytic branch and polynomial certificates. |
| 72 | measured_price_le | Bounds the actual untrimmed arc price for weakly ordered centers. |
| 85 | finish_strict | Strict comparison of both labels propagates through a suffix with arbitrary costs. |
| 98 | short_chord | Proves strict saving for a positive arc by the sine inequality. |
| 113 | first_discount | The two actual distances from the initial vertex beat both new labels after the first step. |
| 139 | crossed_discount | Gives a walk strictly cheaper than the price on the same measured chain, before any reductions. |
| 188 | strict_route | Treats collinearity, edges and the crossing case by a minimum-distance counterexample on the given mesh. |
| 238 | strict_ratio | Passes to the actual minimum length of a Mathlib graph walk. |
| 249, 256 | not_attained, supremum_not_attained | Exclude U from the original set of ratios. |

### Why the direction of implication matters

A mesh route costing at most the arc price and a graph distance bounded by UD would not imply that the arc price is bounded by UD. The first part of the proof therefore starts afresh with a hypothetical excess of the arc price. The v4 reduction DT.Ladder.reduce_strict passes a strict excess to a strict run. Its span need not be the original span. DT.Turn.strict_witness then yields a balanced extremal violation, and DT.Turn.all_gates supplies the saturation required by DT.Lean18P.balanced_saturated_upper_bound. The local tests exclude that violation. No step requires the trimmed run to consist of edges of the original graph.

For the strict geometric comparison we stay on the untrimmed chain. Both first arcs have strictly positive angle by DT.Lean18O.startTriDisk. The direct chord to either endpoint beats its own arc. The triangle inequality also makes it strictly cheaper than the opposite arc followed by the gate toll. Thus each first direct length is less than the minimum of both formal alternatives. Later steps add costs to the two labels and take minima. Both strict inequalities survive, including on zero rails. DT.Lean18O.measured_of_crossChain realizes the suffix in the given mesh from any reachable pair of starting labels. Repeated circumcenters do not affect this construction.

An edge has ratio one. A site in the open segment allows two shorter pairs with additive Euclidean distances. A least failing pair therefore has a clear, nonedge segment. Maximality yields an actual crossing. These arguments include collinear configurations and do not require uniqueness of a triangulation. A set with fewer than two sites supplies no eligible pair.

## Reproduction on a trusted v4 build

The v4 submission archive used in the insertion test has SHA-256

    2b0dcbc2378eadffcf9a3549158841ada10853bfaf6b9a9cfea84b7701eb9f59

Use the verification directory from that archive. Follow its README to unpack the sources and prepare the pinned Lean 4.38.0-rc1 and Mathlib environment. If a trusted v4 build is already available, skip the next three steps. Otherwise run the following in the v4 verification directory, preparing dependencies between unpack and build as described there.

    python -B -X utf8 review.py audit
    python -B -X utf8 review.py unpack
    python -B -X utf8 review.py build

From this supplement run

    python -B -X utf8 verify.py --v4 PATH_TO_V4_VERIFICATION

Use --work PATH_TO_V4_BUILD if the v4 build is outside its default work directory. Use --packages PATH_TO_DOT_LAKE_PACKAGES if the dependency cache is external. An absolute --lean path may be supplied. The default output is a fresh run directory inside this supplement. Choose a different --out directory to repeat the test. Neither source tree needs to be edited. This procedure needs a source build of v4, not only the previously exported proof stream.

The wrapper checks the v4 frontend and interface hashes, calls its source and environment checks, compares the 649 transitive source digests, then compiles Nonattainment.lean and runs Audit.lean. The audit imports the base modules without importing Nonattainment. It reads the freshly compiled object and uses Lean.Kernel.Environment.replay to check its 13 new declarations in the base environment. It rejects new axioms, partial or unsafe declarations, and name collisions. It traverses constant references in types and bodies for four proof roots. Among other checks, the price proof does not reach DT.Mesh, DT.Route, DT.Universal or DT.Paper.pathDist, and the geometric saving does not reach the analytic condition or the price theorem.

## Local results and scope

Two compilations of the supplement against separate local v4 project builds gave the same statements and axiom reports after normalizing line endings. [Verification.log](Verification.log) records the second run. All seven printed axiom lists contained only propext, Classical.choice and Quot.sound. All 13 fresh declarations passed the incremental kernel replay. This replay uses the installed Lean kernel and assumes the existing imports. The new result is not in the original v4 proof stream. These local checks are not external peer review.

[Corollary.tex](Corollary.tex) replaces the final paragraph of Section 10. Replace the disclaimer after Theorem 1.1 by a reference to the new corollary. A temporary copy of the v4 LaTeX compiled with these changes as Corollary 10.1 on page 30. See [Typeset.log](Typeset.log). For the one-page version use Tectonic on Note.tex in a separate copy with Corollary.tex. Its references are numbered as in v4.

This is a local supplement. OpenAI Codex developed the new argument, code and text using the v4 work and the suggested first-arc approach. The v4 sources, release and rights notices are unchanged. Supplied for reading and verification.
