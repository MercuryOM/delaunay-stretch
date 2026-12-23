# Strictness for each finite graph

The base theorem gives the exact supremum. Corollary 11.1 adds the v4.1 argument in Nonattainment.lean. The base export has no declarations from this extension. Build the base modules in the verification directory as described in its README before checking this extension. From this directory run

    python -B -X utf8 verify.py --v4 ../verification

Use the directory containing review.py for --v4. If the pinned packages are outside the project, pass the same --packages PATH_TO_DOT_LAKE_PACKAGES as for the base build. The first run writes a new run directory. Use --out with a fresh directory on repeats. Python 3.10+ and the base toolchain are required.

The checker compiles the extension from source. Audit.lean imports the base, reads the new compiled declarations, rejects new axioms, partial and unsafe declarations, and replays all 13 in the kernel over the imported environment. It checks dependencies of four roots, including strict_ratio and supremum_not_attained. The expected terminal message is "All checks passed." The two .log files here record an incremental run. It reused previously built base objects verified against their recorded hashes. It is not a full source rebuild or a replay over an empty environment.

Read the proof in the following order.

* Line 72. measured_price_le bounds the original price before reductions. Its proof does not use a graph distance bound.
* Lines 85–139. Strict improvement survives the suffix. Both arcs of the first triangle admit a strict saving.
* Line 188. strict_route also handles an edge and an intermediate collinear site.
* Line 238. strict_ratio quantifies over every finite eligible graph and pair.
* Line 256. supremum_not_attained removes the parameter hypothesis.

No result here gives a uniform gap for all sets of a given size. Historical author identifiers in the underlying files are retained for provenance. The extension was developed with OpenAI Codex. See the manuscript for the disclosure and RIGHTS.txt for the supplied materials.
