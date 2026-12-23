# The exact stretch factor of planar Delaunay triangulations

**Yutong Ai (MercuryOM)** · Research preprint · Not peer reviewed

**We determine the exact worst-case stretch factor of planar Euclidean Delaunay triangulations.** Its value is approximately **1.59349860184618149762**. The upper and lower bounds agree, including in general position.

[Interactive Proof Atlas](https://mercuryom.github.io/delaunay-stretch/) · [Interactive example](https://mercuryom.github.io/delaunay-stretch/network.html) · [Read the 46-page paper](v4/Delaunay.pdf) · [Inspect the theorem](v4/proof/DelaunayGraph.lean#L293) · [Check the replay log](v4/proof/records/graph-kernel.log) · [Download v4](https://github.com/MercuryOM/delaunay-stretch/releases/tag/v4)

**Public versions.** The 46-page v4 paper presents the exact bound. The [v4.1 supplement](https://doi.org/10.5281/zenodo.25481249) treats nonattainment separately.

> **Lean 4 verification of the main theorem · v4**
>
> The Lean kernel accepted the exported proof of [DT.Paper.main](v4/proof/DelaunayGraph.lean#L293), including the universal upper bound and the matching lower bound in general position. [Kernel log](v4/proof/records/graph-kernel.log) · [Exit code 0](v4/proof/records/graph-kernel.status) · [Reproduction instructions](v4/proof/records/BUILD.md)
>
> The v4.1 nonattainment supplement passed a separate incremental check using v4 imports.

## Proof Atlas · visual guide

The **stretch factor** of a Euclidean Delaunay triangulation is also called its **spanning ratio** or **geometric dilation**. For each pair of sites, compare the shortest path along edges with the straight-line distance. We ask for the sharp bound across all finite planar point sets and all legal triangulations, including cocircular ties.

- [Proof overview](https://mercuryom.github.io/delaunay-stretch/) · [Nine geometric animations](https://mercuryom.github.io/delaunay-stretch/#tour/1) · [One-page review guide](https://mercuryom.github.io/delaunay-stretch/Review-guide.pdf)
- [Explore the Lean dependency graph](https://mercuryom.github.io/delaunay-stretch/#lean/DT.Paper.main) · [Audit the formal statement](https://mercuryom.github.io/delaunay-stretch/#audit) · [Preprint and addendum on Zenodo](https://doi.org/10.5281/zenodo.25481249)

The v4 paper proves matching bounds using a disk-chain potential and a calibrated limiting construction. The visual guide illustrates the proof. The formal trace records actual Lean references. This research preprint has not been peer reviewed.

**Keywords** · Delaunay triangulation, Euclidean Delaunay graph, geometric spanners, stretch factor, spanning ratio, dilation, computational geometry, Lean 4, Mathlib.

**中文摘要**　二维欧氏德劳内三角剖分（Delaunay triangulation）的精确伸展因子，也称伸缩因子或绕行率，约为 1.59349860184618。预印本给出匹配的上下界、Lean 4 形式化证明和内核重放材料。交互式证明图谱按上界与下界两条路径讲解主要思路。

## Finite nonattainment · v4.1

**The first question in Section 10 is resolved.** Every individual ratio is strictly below U, even when the Delaunay triangulation is nonunique. Whether there is a uniform gap for each fixed number of sites is a separate question.

[One-page addendum](v4.1/Nonattainment/Note.pdf) · [Proof and reproduction](v4.1/Nonattainment/README.md) · [Lean source](v4.1/Nonattainment/Nonattainment.lean) · [Incremental replay](v4.1/Nonattainment/Verification.log) · [Zenodo v4.1](https://doi.org/10.5281/zenodo.25481249)

The v4 paper and original kernel stream remain unchanged. The extension was checked locally against the v4 imports. OpenAI Codex developed the additional argument, code and text. No external peer review.

## The theorem

For any finite set of points in the Euclidean plane, choose any legal Delaunay triangulation. Between every pair of distinct sites, the shortest path along its edges is at most **U** times the straight-line distance. Every smaller constant fails on some finite example.

The same supremum holds when no three sites are collinear and no four are cocircular. Even with two fixed terminals, a sequence of such triangulations approaches U.

A [differential equation and a zero-minimum condition](v4/proof/Article.lean#L39) uniquely specify U within the stated interval. The decimal bounds are strict.

```text
1.59349860184618149760 < U < 1.59349860184618149764
```

## Verify the proof

| Check | Evidence |
|---|---|
| Geometric definitions and shortest paths | [Mathlib graph formulation](v4/proof/DelaunayGraph.lean#L14) |
| Exact statement and axiom dependencies | [DT.Paper.main](v4/proof/DelaunayGraph.log) · `propext`, `Classical.choice`, `Quot.sound` |
| Source build | [649 base modules](v4/proof/records/base-build.tsv) and two interfaces, [Article](v4/proof/Article.lean) and [DelaunayGraph](v4/proof/DelaunayGraph.lean) |
| Kernel replay | [Lean 4.38.0-rc1](v4/proof/records/BUILD.md) · [exit code 0](v4/proof/records/graph-kernel.status) |
| Coverage | [All 584 local comparisons in the export](v4/proof/records/kernel-final-inspect.log) |

For a source rebuild, download [Delaunay-Submission.zip](https://github.com/MercuryOM/delaunay-stretch/releases/download/v4/Delaunay-Submission.zip) and follow `verification/README.md`. The archive includes the article, LaTeX, Lean sources and an offline navigator. For direct replay, check the [SHA-256 digests](v4/SHA256SUMS), extract [Delaunay-Kernel.zip](https://github.com/MercuryOM/delaunay-stretch/releases/download/v4/Delaunay-Kernel.zip) and run the following with the [pinned checker](v4/proof/records/BUILD.md).

```sh
leanchecker-paranoid --from-export DelaunayGraph.jsonl
```

## Version history

**v4** presents the proof in standard graph terminology and includes the manuscript and replay materials. [v3](README-v3.md) established the matching bounds in Lean. [v2](README-v2.md) documented the upper bound. [v1](README-v1.md) preserved the initial conjectured value and finite certificate. Early drafts and logs describe the state of the proof at that time.

Research preprint by MercuryOM. The Lean kernel checks the formal statement. The manuscript has not been peer reviewed. OpenAI Codex and Google Gemini contributed substantially to the mathematics, formal proofs, software and writing. See the disclosure on page 31. All rights reserved, subject to third-party notices.
