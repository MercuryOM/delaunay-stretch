# The exact stretch factor of planar Delaunay triangulations

**[Yutong Ai](https://orcid.org/0009-0007-3324-959X) (MercuryOM)** · Research preprint · Not peer reviewed

How long can a shortest path along Delaunay edges be compared with the straight segment between its endpoints? The preprint gives matching upper and lower bounds. The sharp ratio is approximately **1.59349860184618**. Every finite instance falls strictly below it.

[Read the paper](v4/Delaunay.pdf) · [Read the one-page addendum](v4.1/Nonattainment/Note.pdf) · [Explore the proof atlas](https://mercuryom.github.io/delaunay-stretch/) · [Verify the proofs](VERIFICATION.md)

## Verification files

[**Start here: sources, checks and instructions**](verification/README.md) · [Download one ZIP](https://raw.githubusercontent.com/MercuryOM/delaunay-stretch/verification-1.0/verification/Delaunay-Checks-1.0.zip) · [Browse 105 Lean entries](verification/Certificates.md)

Extract once and open START-HERE.md. The Python examples run without Lean. For the full source route the same download includes the base and both extensions. The separate 214 MB kernel export covers only the main theorem.

## Public results

| Result | Mathematical argument | Formal statement and evidence |
|---|---|---|
| Exact supremum, including general position | [v4 paper · 46 pages](v4/Delaunay.pdf) | [DT.Paper.main](v4/proof/DelaunayGraph.lean#L293-L307) · [Kernel record](v4/proof/records/BUILD.md) |
| Strict inequality for every finite instance | [v4.1 addendum](v4.1/Nonattainment/Note.pdf) | [Strict ratio and nonattainment](v4.1/Nonattainment/Nonattainment.lean) · [Incremental replay](v4.1/Nonattainment/Verification.log) |
| Sharpness of the disk-chain reduction | [Disk-chain definitions and proof outline](verification/chain/README.md) | [DT.DiskChain.sharpness](verification/chain/DiskChain.lean#L314-L319) · [Replay record](verification/chain/ChainAudit.log) |

The disk-chain extension establishes the same optimal bound for abstract ladders. It does not identify the distances of individual chains with those of triangulations. This extension is separate from the v4 paper and v4.1 note.

The addendum answers the first question in Section 10 of v4. A uniform gap for each fixed number of sites is a separate question. The v4 paper and kernel export are unchanged.

## The theorem

For any finite set of points in the Euclidean plane, choose any legal Delaunay triangulation. Between every pair of distinct sites, the shortest path along its edges is at most **U** times the straight-line distance. Every smaller constant fails on some finite example.

The same supremum holds when no three sites are collinear and no four are cocircular. Even with two fixed terminals, a sequence of such triangulations approaches U.

A [differential equation and a zero-minimum condition](v4/proof/Article.lean#L39) uniquely specify U within the stated interval. The decimal bounds are strict.

```text
1.59349860184618149760 < U < 1.59349860184618149764
```

## Proof Atlas · visual guide

The stretch factor is also called the spanning ratio or geometric dilation. The atlas follows the upper bound through a disk-chain potential and the lower bound through a limiting construction. Its illustrations explain the geometry. Use the source links to check exact statements.

- [Proof overview](https://mercuryom.github.io/delaunay-stretch/) · [Nine geometric animations](https://mercuryom.github.io/delaunay-stretch/#tour/1) · [One-page guide to v4](https://mercuryom.github.io/delaunay-stretch/Review-guide.pdf)
- [Explore the Lean dependency graph](https://mercuryom.github.io/delaunay-stretch/#lean/DT.Paper.main) · [Audit the formal statement](https://mercuryom.github.io/delaunay-stretch/#audit) · [Preprint and addendum on Zenodo](https://doi.org/10.5281/zenodo.25481249)

[Explore a finite triangulation](https://mercuryom.github.io/delaunay-stretch/network.html) · [Read the finite certificate](docs/FINITE.md)

## Verify the proof

Use the [complete checks](verification/README.md) for all three results or the [v4 and v4.1 guide](VERIFICATION.md) for the earlier archives. You can read the definitions or run selected Python checks without installing Lean.

- **Inspect the statement.** Compare the [geometric definitions](v4/proof/DelaunayGraph.lean#L15-L44), [analytic condition](v4/proof/Article.lean#L39) and [printed theorem](v4/proof/DelaunayGraph.log).
- **Build from source.** Get Delaunay-Verification.zip from [Zenodo](https://doi.org/10.5281/zenodo.25481249). To check nonattainment, build the base first and follow the [extension instructions](v4.1/Nonattainment/README.md).
- **Replay the main theorem only.** The optional [kernel export](https://github.com/MercuryOM/delaunay-stretch/releases/download/v4/Delaunay-Kernel.zip) is 214 MB. It does not cover the addendum. See the [release checksums](v4/SHA256SUMS), [kernel log](v4/proof/records/graph-kernel.log) and [exit status](v4/proof/records/graph-kernel.status).

## Cite the version you use

For the disk-chain proof, selected checks and certificate index, cite [verification files 1.0](https://github.com/MercuryOM/delaunay-stretch/tree/verification-1.0/verification) alongside the relevant paper archive.

| Archive | Contents |
|---|---|
| [v4.1 · Zenodo](https://doi.org/10.5281/zenodo.25481249) | Paper and separate nonattainment supplement |
| [v4 · Zenodo](https://doi.org/10.5281/zenodo.25453688) | Exact bound, paper and verification package |
| [v3 · Zenodo](https://doi.org/10.5281/zenodo.25449824) | Original Lean sources |

## Version history

**v4** presents the proof in standard graph terminology and includes the manuscript and replay materials. [v3](README-v3.md) established the matching bounds in Lean. [v2](README-v2.md) documented the upper bound. [v1](README-v1.md) preserved the initial conjectured value and finite certificate. Early drafts and logs describe the state of the proof at that time.

## Authorship and scope

Yutong Ai publishes this project under the username MercuryOM. OpenAI Codex and Google Gemini contributed substantially to the mathematics, formal proofs, software and writing. See the disclosure on page 31 of the v4 paper. OpenAI Codex developed and formalized the two extensions. The Lean kernel checks the formal statements. Their interpretation and the written argument remain open to review. [Rights and third-party notices](RIGHTS.txt).

**中文摘要**　平面欧氏德劳内三角剖分的最坏伸展比约为 1.59349860184618。v4 预印本给出匹配的上下界，v4.1 补遗证明任何有限实例都不能取到这个上确界。两项结果的验证入口见[验证指南](VERIFICATION.md)。
