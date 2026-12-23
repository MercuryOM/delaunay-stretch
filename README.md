# The exact stretch factor of planar Delaunay triangulations

**[Yutong Ai](https://orcid.org/0009-0007-3324-959X)** · Research preprint · Not peer reviewed

[**Read the paper**](v4/Delaunay.pdf) · [**Check the proofs**](verification/README.md) · [**Download the source bundle (12 MB)**](https://raw.githubusercontent.com/MercuryOM/delaunay-stretch/verification-1.0/verification/Delaunay-Checks-1.0.zip) · [**Explore the proof atlas**](https://mercuryom.github.io/delaunay-stretch/)

How much longer can the shortest route along Delaunay edges be than the straight segment between two sites? The preprint gives the exact worst-case ratio **U ≈ 1.59349860184618**. The same supremum holds in general position. Every finite instance falls strictly below it.

## Results and evidence

| Question | Mathematical explanation | Lean statement |
|---|---|---|
| What is the sharp bound? | [v4 paper · 46 pages](v4/Delaunay.pdf) | [DT.Paper.main](v4/proof/DelaunayGraph.lean#L293-L307) |
| Can a finite triangulation attain it? | [v4.1 addendum · 1 page](v4.1/Nonattainment/Note.pdf) | [Strict ratio](v4.1/Nonattainment/Nonattainment.lean#L238) |
| Does the disk-chain reduction lose sharpness? | [Proof outline and definitions](verification/chain/README.md) | [DT.DiskChain.sharpness](verification/chain/DiskChain.lean#L314-L319) |

The last result compares the optimal bounds across two classes of objects. It does not equate individual path lengths. The disk-chain proof is included in **Verification files 1.0**, separately from the v4 paper and v4.1 addendum.

## Verify the proof

**For a quick check**, use the [verification ZIP](https://raw.githubusercontent.com/MercuryOM/delaunay-stretch/verification-1.0/verification/Delaunay-Checks-1.0.zip) linked above. Extract it once and open a terminal in the folder containing `START-HERE.md`. The commands below assume this layout. GitHub’s green **Code → Download ZIP** button gives a different layout with the whole repository snapshot.

```sh
cd selected
python -I -X utf8 check.py
python -I -X utf8 pair08.py
```

Python 3.10 or newer suffices. The first script checks selected analytic estimates and the index of 584 pairs. The second recomputes one local comparison, (0,8), under the stated parameter bounds. Neither script verifies the entire proof.

| To go further | Start here |
|---|---|
| Inspect the mathematical statement | [Triangulations and distances](v4/proof/DelaunayGraph.lean#L15-L44) · [Analytic characterization](v4/proof/Article.lean#L39) |
| Locate a calculation | [Six certificates and 105 links to Lean declarations](verification/Certificates.md) |
| Build all three results from source | [Versioned instructions](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/verification/README.md) · [Checksums](verification/SHA256SUMS) |
| Replay only the v4 main theorem | [Optional export · 214 MB](https://github.com/MercuryOM/delaunay-stretch/releases/download/v4/Delaunay-Kernel.zip) · [Build record](v4/proof/records/BUILD.md) |

The full source check uses Lean 4.38.0-rc1 and pinned Mathlib dependencies. It requires no separate kernel export. Direct replay of the export took about 49 minutes on the original test machine. This timing excludes the source build and both extensions.

## The theorem

For every finite set of sites in the Euclidean plane, take any legal Delaunay triangulation, including any legal choice of diagonals on cocircular faces. The shortest-path distance between two distinct sites is at most U times their Euclidean distance. For every smaller constant, some finite example violates the bound. A sequence in general position approaches U with both terminals fixed.

The analytic condition determines U uniquely. Its strict enclosure is

```text
1.59349860184618149760 < U < 1.59349860184618149764
```

[Follow the geometric argument](https://mercuryom.github.io/delaunay-stretch/#tour/1) · [Inspect a finite example](https://mercuryom.github.io/delaunay-stretch/network.html) · [Trace the formal dependencies](https://mercuryom.github.io/delaunay-stretch/#lean/DT.Paper.main)

## Citation and earlier versions

Cite [Zenodo v4.1](https://doi.org/10.5281/zenodo.25481249) for the paper and addendum. For the disk-chain proof, Python checks or certificate index, also identify [Verification files 1.0](https://github.com/MercuryOM/delaunay-stretch/tree/verification-1.0/verification). The numbering in the index follows the later manuscript.

[Original Lean archive · v3](https://doi.org/10.5281/zenodo.25449824) · [Paper archive · v4](https://doi.org/10.5281/zenodo.25453688) · [Earlier research and version history](archive/README.md) · [Reproducing v4 and v4.1](VERIFICATION.md)

## Authorship and scope

Yutong Ai publishes as MercuryOM. OpenAI Codex and Google Gemini contributed substantially to the mathematics, formal proofs, software and writing. See the disclosure on page 31 of the v4 paper. OpenAI Codex developed and formalized the two extensions. The correspondence between the formal statements and the geometric questions remains open to independent review. [Rights and third-party notices](RIGHTS.txt)

**中文导读**　平面欧氏德劳内三角剖分的最坏伸展比约为 1.59349860184618。v4 预印本给出匹配的上下界，v4.1 补遗证明任何有限实例都不能取到这个上确界。[验证专页](verification/README.md)另含圆盘链归约保持最优常数的证明及独立抽查程序。
