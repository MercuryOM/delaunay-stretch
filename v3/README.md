# The Exact Stretch Factor of Planar Euclidean Delaunay Triangulations

Solved in Lean 4. The optimal universal stretch factor is approximately 1.5934986018461814976. The proof characterizes it uniquely by an analytic system and establishes matching upper and lower bounds, including for points in general position.

MercuryOM · v3 · 20 December 2026

OpenAI Codex and Google Gemini contributed substantially to the mathematics, code and writing. This is a machine-checked preprint. Copyright 2026 MercuryOM. All rights reserved. Public access for reading and verification only.

[Proof map](REVIEW.md) · [Exact theorem](src/Exact25.lean) · [General position](src/Exact26.lean)

This release contains the Lean sources and instructions for regenerating the export locally.

## Rebuild from source


Use a fresh, short directory path, the Lean version above, and the Mathlib dependency revision pinned in `lake-manifest.json`. Use a trusted Lean installation and dependencies. The original host is Windows. A large memory budget and ample free disk space are needed. The archive omits generated project object files and dependency caches. First inspect the source inventory and dependency graph.

    python -X utf8 rebuild.py --plan

The supplied Lake files describe the dependency environment. In a fresh extraction, populate the dependency caches with the pinned configuration, for example with `lake exe cache get`. If the matching dependencies are already installed, supply their absolute `.lake/packages/*/.lake/build/lib/lean` directories via `LEAN_PATH`. The build script restricts project imports to this source tree and the dependency directories. Use these commands for the actual proof build and a new export.

    python -X utf8 rebuild.py
    python -X utf8 export.py --out Rebuilt.jsonl
    python -X utf8 check.py --file Rebuilt.jsonl

For explicit tool paths, pass `--lean PATH` and `--exporter PATH` to the respective scripts. The build uses one worker by default. Use `--jobs 2` or `--jobs 3` only if memory permits. Some modules perform substantial exact arithmetic. Output goes to `src/logs`. The optional `--resume` flag is only for restarting a trusted local build with unchanged toolchain, flags and dependencies. It reuses completed modules after source and transitive source digest checks. Checkpoints are not shipped.

The included [pairs.tsv](pairs.tsv) indexes finite subproofs and is independent of the source build. The two aggregate case names use Hinge25 and Fold25 through their imports. The project proof does not rely on a separate numerical oracle. The proof concerns the statements in the source tree. The mathematical fit of those statements to the intended problem is an appropriate subject for independent review.

