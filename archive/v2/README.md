# A Lean-Verified Upper Bound on the Stretch Factor of Planar Delaunay Triangulations

MercuryOM · v2 · 2026-12-20

For every mesh satisfying DT.Mesh, every pair of distinct sites admits an edge path of length at most 1.59349860184618149764 times its Euclidean distance. The Lean theorem DT.Fast24.explicit_upper has no remaining comparison hypotheses. Sharpness remains open in this release. The proposed exact result still requires a lower-bound certificate. OpenAI Codex and Google Gemini contributed substantially to the mathematics, code and writing. No external peer review is claimed.

[Research note](Upper-bound-v2.pdf) · [Full archive](https://github.com/MercuryOM/delaunay-stretch-candidate/releases/tag/v2) · [Earlier candidate](https://doi.org/10.5281/zenodo.25401596)

DT.Fast24.upper establishes a universal bound at fixed.U without geometric or numerical hypotheses. DT.Fast24.upper_bound encloses this upper bound, and DT.Fast24.explicit_upper gives the endpoint 1.59349860184618149764. The definition of Mesh in clean24/Main.lean includes a maximal straight line graph and requires an empty open disk through each edge. DT.Fast24.target still needs fixed.Compare at a positive lag to show that fixed.U is sharp. No sharpness claim is made in this snapshot. See statements/Upper24.log.

## Kernel replay

With Lean 4.38.0-rc1 run these commands in the extracted directory.

    python audit24.py --terms-only
    leanchecker-paranoid --from-export Upper24.jsonl

The first reads declaration names and checks the axiom list. The second checks the exported terms, with no project caches or Mathlib installation required. The local session replayed 259 roots and their dependencies in the default kernel. This does not validate whether the mathematical definitions capture the intended problem. No claim of external review is made.

## Source rebuild

The snapshot contains the 477 project modules in the import graph. Previously compiled modules were reused locally after source and transitive source digest checks. The archive contains only sources for the rebuild. On Windows with the mathlib packages specified by the manifest built and available, place their individual .lake/build/lib/lean directories on LEAN_PATH, using absolute paths under /.lake/packages/. Run from the extracted directory.

    python fresh.py FULL_PATH_TO_LEAN_EXECUTABLE

Fresh uses one process by default. A Windows environment with ample available commit space is recommended. DT_CLEAN_JOBS and DT_CLEAN_MIN can be used to tune the scheduling thresholds. A build from an extracted copy starts without any project olean cache. To export after a build, change into clean24, prepend its absolute path to LEAN_PATH and run leanexport Upper24 -- followed by the names in roots24.txt, redirecting stdout to a new JSONL file. Use binary-safe redirection or PowerShell 7.4 or newer.

SHA256SUMS covers every file except itself. See RIGHTS.txt for terms.
