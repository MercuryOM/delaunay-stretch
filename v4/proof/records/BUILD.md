# Local verification record

**The exact stretch factor of planar Delaunay triangulations**  
MercuryOM · 20 December 2026 · Times in the export logs are UTC.

## Which result to check

The supplied proof stream has a single root, **DT.Paper.main**. Its printed statement is in [DelaunayGraph.log](../DelaunayGraph.log). The Lean kernel accepted this export with exit code 0. The [checker output](graph-kernel.log), [exit status](graph-kernel.status), [export record](graph_export.log) and [declaration inventory](kernel-final-inspect.log) record separate stages. Replaying this export took 2,937 seconds on the test host. Runtime depends on the system and other work on the machine.

| Item | Recorded value |
| --- | --- |
| Lean | 4.38.0-rc1, x86_64-w64-windows-gnu, release build |
| Lean commit | 4b0b4e960f459d46bcc702df65fcda065cba602f |
| Mathlib commit | c27054354a5b5b5c99b64672e14ffaab7d8ba28b |
| Exporter and format | lean4export 3.2.0, JSON Lines 3.2.0 |
| Root | DT.Paper.main |
| File | DelaunayGraph.jsonl |
| Bytes | 1,304,301,998 |
| SHA-256 of the JSON Lines file | 4dcdc928be78ddfc04c64c252ff4f31522bfa47ffc155a6d8d82bf7e796d5d72 |
| SHA-256 of Delaunay-Kernel.zip | 757eb991e0bcb804b50089f3de1c7f76a83cec10cdcdb1df19fa5246ab03913e |
| Theorem declarations including library dependencies | 50,782 |
| Axiom declarations | propext, Classical.choice, Quot.sound |

The optional proof ZIP is separate from the source supplement. Its JSON Lines member was checked against the uncompressed digest above. It can be replayed using the [instructions](../../../README.md#verify-the-proof). The kernel step was

    leanchecker-paranoid --from-export DelaunayGraph.jsonl

## Source build

The base build used a matching local installation of the Lean toolchain and prebuilt Lake dependencies. Git revision identifiers of the nine packages matched the pinned manifest. The test did not require a new download of those dependencies. Python 3.13.7 was used on Windows.

For the first run we built 634 modules from source, checked transitive source digests and built the remaining 15 modules for general position. The two phases are named clean25 and clean26 in [base-build.tsv](base-build.tsv). All 649 entries have exit code zero. Module names containing a dot represent subdirectories. The recorded times are whole wall seconds per module and can overlap. All 649 Lean files match the source archive byte for byte.

We then built [Article.lean](../Article.lean) and [DelaunayGraph.lean](../DelaunayGraph.lean) against these objects. The settings for the proof modules and the final export were

    lean -j1 -s65536 -DautoImplicit=false -DmaxRecDepth=16384 -o MODULE.olean MODULE.lean
    leanexport DelaunayGraph -- DT.Paper.main

The frontend in the supplement prepares the search path and calls the exporter with binary output redirection. It also provides a clean 649-module build followed by the two interface modules. The optional Trace.lean program and IntegerOffset.lean example do not enter the 651-module import graph.

## Distinguishing the exports

Three local kernel replays were performed for the initial build. The two preliminary streams are useful for comparisons with earlier work. Only the final stream is distributed as the kernel attachment.

| Modules | Roots | Theorems including dependencies | Kernel result |
| --- | --- | ---: | --- |
| 649 | 37 names in v3/roots.txt | 50,424 | [accepted](base-kernel.log) · [status](base-kernel.status) |
| 650 | DT.Article.main | 50,417 | [accepted](article-kernel.log) · [status](article-kernel.status) |
| 651 | DT.Paper.main | 50,782 | [accepted](graph-kernel.log) · [status](graph-kernel.status) |

Each export is restricted to the declarations needed by its chosen roots. This explains the small decrease in the middle row. See the [37-root inventory](base-export-inventory.log), the [analytic export record](one_export.log) and the [analytic statement](../Article.log).

## Coverage and limits

The final export includes all 584 local comparisons and all 257 distinct theorem names in the manuscript index. It also includes all 13,623 theorem names reached by the project-only dependency traversal. That traversal contains 21,547 constants in 612 of the 651 modules. In particular, an import count, a count of reachable declarations, and a count of theorem declarations including libraries measure different things.

The two [independent endpoint calculations](endpoint-tests.log) check the strict signs at the center and the right-end gradient allowance. The [finite example](finite.log) has separate integer and Lean checks. Neither program is needed to replay the main theorem.

The three replays used the same Lean kernel. They test acceptance of the exported proofs. The trace and name inventories test coverage, and the digests identify the files. None of these checks constitutes external peer review or verifies the expository text word for word.
