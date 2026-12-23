# Checking the Delaunay stretch bound

[Paper](v4/Delaunay.pdf) · [Nonattainment note](v4.1/Nonattainment/Note.pdf) · [Interactive proof atlas](https://mercuryom.github.io/delaunay-stretch/) · [Archived sources and papers](https://doi.org/10.5281/zenodo.25481249)

**For the disk-chain extension and the complete source bundle, use [Verification files 1.0](verification/README.md).**

This guide covers the public v4 paper and v4.1 supplement. Start with the statement even if you plan to run the checker. The main proof export and the supplement have different scopes.

## 1. Check the mathematical statement

Read [the definitions](v4/proof/DelaunayGraph.lean#L15-L44) beside [the theorem](v4/proof/DelaunayGraph.lean#L293-L307). Three tests distinguish this result from related stretch bounds.

1. **Which triangulations?** A maximal straight-line graph on the given sites is required. Each edge admits a circle through its endpoints with an empty **open** disk. For four cocircular sites forming a square, either diagonal is possible. Including both would violate straightness.
2. **Which distance?** A walk costs the sum of the Euclidean lengths of its edges. The theorem establishes a least walk length for distinct sites. The ratio uses that length divided by their Euclidean separation.
3. **Which extremum?** The two least upper bounds are equal, one over all legal instances and one restricted to general position. The terminals of the approximating sequence are chosen once, before the sequence index varies. [ZeroMinimum](v4/proof/Article.lean#L39) specifies the constant independently of the graph.

A supremum need not be attained. The strict inequality for every finite instance is proved separately in [v4.1](v4.1/Nonattainment/README.md). It gives no uniform gap for a prescribed number of sites.

## 2. Check selected calculations with Python

Download **Delaunay-Verification.zip** from [Zenodo v4.1](https://doi.org/10.5281/zenodo.25481249) or [the project site](https://mercuryom.github.io/delaunay-stretch/Delaunay-Verification.zip). Extract into an empty directory called `verification` so that it contains `review.py` directly. Run the following there with standard Python (tested with 3.13.7).

```sh
python -B -X utf8 review.py audit
python -B -X utf8 endpoint_check.py --compare --repeat
python -B -X utf8 finite_graph.py
python -B -X utf8 index.py --case 11 16
```

| Check | What to look for | Scope |
|---|---|---|
| Audit | File digests and 584 indexed comparisons | Inventory and integrity |
| Endpoint test | Ten enclosures inside the archived boxes and overlapping repeat bounds | Signs at the center. Extending to a minimum requires the Hessian estimates. |
| Finite graph | Ratio strictly between 1.5934984961922005 and 1.5934984961922006 | One witness below the limiting constant |
| Pair lookup | Source references for (11,16) | Locates the argument. Counting rows alone cannot prove geometric coverage. |

The old v3 lookup for (8,15) names Fold25. The declaration is in Hinge25 at line 17. See `cases.tsv` in the extracted package. For the complete instructions open its README locally, where the relative links resolve.

## 3. Replay the main proof without building Mathlib

Download [Delaunay-Kernel.zip](https://github.com/MercuryOM/delaunay-stretch/releases/download/v4/Delaunay-Kernel.zip) (213,540,159 bytes) only for this route. Place the unopened ZIP **beside** the verification directory. From inside verification, use Lean 4.38.0-rc1 with the matching leanchecker-paranoid executable.

```sh
python -B -X utf8 review.py inspect --proof ../Delaunay-Kernel.zip
python -B -X utf8 review.py replay --proof ../Delaunay-Kernel.zip
```

The first command checks names. The second checks proof terms using the Lean kernel. Allow space for the 1,304,301,998-byte uncompressed stream and working files. Check the exit status. The [recorded run](v4/proof/records/BUILD.md) lists the exact tool versions, the stream digest and three axiom declarations. Replay concerns the single root `DT.Paper.main`. It does not recompile the source or check the separate nonattainment extension.

## 4. Build from source and check nonattainment

Use the verification directory from step 2. No kernel ZIP is needed. Keep the toolchain and dependency revisions pinned. With Lean and Lake on the path, run in a fresh workspace:

```sh
python -B -X utf8 review.py unpack
cd work/v3
lake exe cache get
cd ../..
python -B -X utf8 review.py build --jobs 1
```

Read the package README for the alternative using an existing trusted dependency cache. The base consists of 649 project modules and two interfaces. Next download **Delaunay-Nonattainment.zip** from [Zenodo v4.1](https://doi.org/10.5281/zenodo.25481249). Extract it and rename its Nonattainment folder to strict so that `strict/verify.py` and `verification/review.py` are in sibling directories. From strict run:

```sh
python -B -X utf8 verify.py --v4 ../verification
```

Expect 13 fresh declarations replayed, no new axioms, and successful dependency checks. Use a fresh output directory when repeating. See [the extension instructions](v4.1/Nonattainment/README.md) and [its run log](v4.1/Nonattainment/Verification.log).

## File identity

Compare the downloaded ZIP itself with the appropriate SHA-256 below. For example, use `Get-FileHash` in PowerShell or `sha256sum` on Linux.

| File | SHA-256 |
|---|---|
| Delaunay-Verification.zip | `d96b9ac111537b11a271d82b1d6447759633ffa1338ee78ac95c513a848e81fc` |
| Delaunay-Kernel.zip | `757eb991e0bcb804b50089f3de1c7f76a83cec10cdcdb1df19fa5246ab03913e` |

For discrepancies, include the version, mathematical statement or source location, command and first failing check. Remove private paths and personal information from logs before sharing.
