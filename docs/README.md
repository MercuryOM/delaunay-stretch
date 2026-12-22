For relative links, extract Delaunay-Verification.zip first.

# Verifying the exact Delaunay stretch factor

**MercuryOM · Journal manuscript supplement · 20 December 2026**

[Offline navigator](INDEX.html) · [Finite graph](Network.html) · [Graph statement](DelaunayGraph.lean) · [Analytic specification](Article.lean) · [Check record](records/BUILD.md) · [Comparison with v3](CHANGES.md)

The main theorem identifies one real number U by an analytic condition and proves that U is the least upper bound of the ratios of shortest-path length to Euclidean distance in finite planar Euclidean Delaunay triangulations. Both the general-position and unrestricted versions have that same least upper bound. The theorem gives strict bounds

    1.59349860184618149760 < U < 1.59349860184618149764

A sequence in general position approaches U with the two terminals fixed. No assertion of attainment on one finite set is required.

## Where to begin

1. Read the first 44 lines of [DelaunayGraph.lean](DelaunayGraph.lean) and the statement of **DT.Paper.main** starting at line 293. The graph is a Mathlib SimpleGraph on the plane. Only the sites can be edge endpoints. A triangulation is maximal among straight-line graphs on that site set, with no requirement of emptiness for a proposed additional edge. Each existing edge must have an empty open disk through its endpoints.
2. Examine [Article.lean](Article.lean), especially **DT.Article.ZeroMinimum**, **DT.Article.select** and **DT.Article.main**. The definition uses the scalar initial value problem and an attained minimum of zero on the small closed square. The proof recovers the stronger stationary-point data of the original project. The auxiliary angle is characterized in **DT.Article.angle**. This last convenience theorem is compiled with the source, and the final proof already uses the underlying angle results directly.
3. Read the two checked statements and axiom reports in [DelaunayGraph.log](DelaunayGraph.log) and [Article.log](Article.log). The optional [offline navigator](INDEX.html) maps the 53 manuscript keys and all 584 comparisons to exact source lines. All proof file paths starting with v3/ refer to the nested original archive.
4. The two interface files and all 649 modules of the original [v3 archive](https://doi.org/10.5281/zenodo.25449824) are provided. Independently verify the statements and the association of the definitions with the geometric question.

## Quick checks with Python

Use Python 3.10 or later in the directory containing this README. Python 3.13.7 was used for the local verification. The following commands use only its standard library. The first checks all files listed in SHA256SUMS, the original archive, table extraction and the source navigator.

    python -B -X utf8 review.py audit
    python -B -X utf8 endpoint_check.py --compare --repeat
    python -B -X utf8 index.py --key G7
    python -B -X utf8 index.py --case 11 16

The endpoint calculation does not read any precomputed coefficients, bounds or proof files to obtain its results. It computes the two signs in the parameter section. Only after the calculation does the optional comparison read the supplied records. The repeat uses a different number of steps and a different polynomial degree. See [the arithmetic note](ENDPOINTS.md). The calculation covers the sign test at the center of the square. The formal proof separately establishes the Hessian bound and the passage from center values to the sign of a minimum.

Source locations can be extracted even on a machine with no Lean installation.

    python -B -X utf8 review.py unpack

The default private working directory is work/. Unpacking writes work/v3/ and work/paper/. It refuses to overwrite a previous extraction. With a different destination, give the same --work argument to subsequent commands. A short local path is preferable on Windows. No project object files are shipped.

## Optional finite example

[FINITE.md](FINITE.md) explains how to check a concrete 104,949-site triangulation in general position and the strict distance bounds in Appendix C. The [offline drawing](Network.html) includes all sites, edges and a path certifying the upper endpoint. Run the following two commands with standard Python.

    python -B -X utf8 finite_graph.py
    python -B -X utf8 network.py

To include the separate Lean arithmetic lemmas about the perturbation of the input, run the example command after unpacking and preparing the dependencies described below.

    python -B -X utf8 review.py example

IntegerOffset.lean and the finite instance are supplementary to the analytic argument. Neither is part of the proof stream exported from DT.Paper.main.

## Replay the supplied proof

The optional companion file is **Delaunay-Kernel.zip**. Its single proof stream has one export root, **DT.Paper.main**. It includes the declarations required from the libraries. Replay needs the pinned Lean kernel checker and does not require a Mathlib build.

| Property | Value |
| --- | --- |
| Lean toolchain | leanprover/lean4:v4.38.0-rc1 |
| Lean commit | 4b0b4e960f459d46bcc702df65fcda065cba602f |
| lean4export format | 3.2.0 |
| Exported JSON Lines file | DelaunayGraph.jsonl |
| Uncompressed bytes | 1,304,301,998 |
| Theorem declarations including dependencies | 50,782 |
| Axioms | propext, Classical.choice, Quot.sound |

Obtain a trusted Lean installation matching lean-toolchain. Make leanchecker-paranoid available through the toolchain or pass --checker with the absolute path. If the two supplementary ZIP files are siblings and the source ZIP was extracted into a folder next to the proof ZIP, run the following command inside that folder.

    python -B -X utf8 review.py replay --proof ../Delaunay-Kernel.zip

This decompresses the supplied proof into work/supplied/, checks the JSONL digest, inventories declarations and invokes the kernel. It can take a long time without console output. The checker must finish with exit code zero. The --proof path can also point to an already extracted JSONL file. For the name inventory alone use the operation inspect. An index or name inventory says nothing about the validity of the proof terms on its own.

The bare kernel command after extracting the proof is

    leanchecker-paranoid --from-export DelaunayGraph.jsonl

The kernel process reads the supplied declarations. It uses the Lean kernel again, so its success is not an independent implementation of type theory. Rebuilding the source provides an additional check that the declarations being replayed are associated with the intended source.

## Rebuild from the source

The source path is independent of the optional proof ZIP. After the unpack command, prepare the dependency cache from the pinned Lake environment. The following commands assume a shell with Lean and Lake available and use the default working directory.

    cd work/v3
    lake exe cache get
    cd ../..
    python -B -X utf8 review.py verify

The cache command may need network access to obtain dependencies. The Python scripts themselves do not download files. Use the versions in work/v3/lake-manifest.json. The pinned Mathlib revision is **c27054354a5b5b5c99b64672e14ffaab7d8ba28b**. Do not update the manifest during verification. If a matching trusted .lake/packages directory with built dependencies is already available, skip the cache step and use

    python -B -X utf8 review.py verify --packages PATH_TO_DOT_LAKE_PACKAGES

This last configuration was used on the original Windows host. For an existing checkout with a different directory layout, place or link the corresponding dependencies in a Lake packages directory first. The program checks Git revisions when Git metadata are available. Use trusted, unmodified dependency sources and caches. With this alternative repeat --packages PATH_TO_DOT_LAKE_PACKAGES on build, export or trace when running them separately. The script selects the supplied dependencies and the rebuilt project modules explicitly.

The verify command performs all the following stages. They can instead be invoked separately after unpacking and preparing the dependencies.

    python -B -X utf8 review.py build --jobs 1
    python -B -X utf8 review.py export
    python -B -X utf8 review.py replay

The build checks the original source manifest and import graph, builds the 649 project modules and compiles Article.lean and DelaunayGraph.lean. Logs are in work/v3/src/logs/ and work/paper/. Then leanexport writes work/DelaunayGraph.jsonl from the one specified root. Replay inventories this file before checking it. A fresh export is checked on its own merits. Ordering of exported declarations or other serialization details may affect the byte digest. Export refuses to overwrite a previous proof.

The default is one build job. Two were used in the end-to-end local test. Exact polynomial calculations require substantial memory. The dependency cache, project objects and proof should be stored on a local volume with ample space. Some individual modules can run for minutes without reporting progress. If interrupted during compilation, --resume can reuse your own trusted checkpoints after source digest checks. Do this only when the toolchain, flags and dependencies are unchanged. If the export was already created, replay it directly.

The optional arguments --lean, --exporter and --checker accept executable paths. Run review.py --help for all switches. The supplied frontend and the archived rebuild.py use the explicit import order of dependencies. The Lake project describes the dependency environment. Running lake build alone will not reproduce the proof.

## Trace the proof

After building, the following optional command recomputes the project-only dependency trace and compares it to the archived one.

    python -B -X utf8 review.py trace

[Trace.lean](Trace.lean) is a separate post-build inspection program. It traverses constant references in types and bodies, restricted to [Modules.txt](Modules.txt). Its output [flow.tsv](flow.tsv) has one row per project constant. The first five fields are declaration name, kind, module, starting line and last line. The remaining fields are direct dependencies. A zero line denotes a generated constant lacking a source position. The trace covers 21,547 constants in 612 project modules, including 13,623 theorem declarations. Building all imported files and traversing the statements actually used by one theorem answer different questions.

The main supplement contains the following navigation aids.

| File | Purpose |
| --- | --- |
| [map.tsv](map.tsv) | Manuscript keys, descriptions, declarations, modules and source lines |
| [cases.tsv](cases.tsv) | All 584 local comparisons, with the actual declaring module and the original lookup module |
| [index.py](index.py) | Check locations and display dependency chains from the main theorem |
| [cases.py](cases.py) | Locate each comparison in the nested archive |
| [tables.py](tables.py) | Check exact copies of the seven numerical tables |
| [records/BUILD.md](records/BUILD.md) | Run conditions and evidence from the local verification |

The names of the theorem declarations in the trace are checked against the single-root export by inspect or replay. Independent sources of trust remain the toolchain, the library environment, the correspondence of source and formal statements, and the interpretation of the definitions.

## Rights and disclosure

OpenAI Codex and Google Gemini made substantial contributions to the research, software, formal proofs and writing. These materials are supplied for reading and verification under the [rights notice](RIGHTS.txt). Third-party dependencies have their own [notices and source references](third-party/index.tsv). The README in the nested ZIP documents that historical release. Use the commands in this README for the manuscript and its single-theorem export.
