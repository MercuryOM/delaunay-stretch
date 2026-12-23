# Delaunay stretch · Verification files 1.0

**Yutong Ai (MercuryOM)** · Research materials · Not peer reviewed

[**Download the complete source checks**](https://raw.githubusercontent.com/MercuryOM/delaunay-stretch/verification-1.0/verification/Delaunay-Checks-1.0.zip) · [SHA-256](SHA256SUMS) · [Certificate index](Certificates.md) · [Public preprint and note](https://doi.org/10.5281/zenodo.25481249)

The download includes the base sources, both Lean extensions, Python checks, data and lookup tables in their working directories. Extract it once. Start in the folder containing START-HERE.md. The optional 214 MB proof export is only needed for direct replay.

## Choose a question

| Question | First file to read | What it covers |
|---|---|---|
| Which triangulations and paths? | [Definitions and theorem](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v4/proof/DelaunayGraph.lean#L15-L44) · [DT.Paper.main](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v4/proof/DelaunayGraph.lean#L293-L307) | Common supremum for arbitrary and general-position instances |
| Can a finite instance attain it? | [Strictness](strict/README.md) | Each ratio is strictly smaller |
| Does the disk-chain reduction lose sharpness? | [Definitions and proof](chain/README.md) · [Sharpness statement](chain/DiskChain.lean#L314-L319) | Same least upper bound and same admissible bounds |
| What can I check without Lean? | [Python checks](selected/README.md) | Selected analytic tests and a worked local comparison |
| Where is a particular calculation proved? | [Six certificates](Certificates.md) · [TSV](Certificate-entries.tsv) | 105 entry points into the base proof |

The v4 preprint and v4.1 addendum retain their original numbering. References to Corollaries 11.1 and 11.2 and the six certificates follow the later manuscript. The disk-chain proof is supplied here as an extension. The public v4 PDF does not include it.

## 1. Run the short checks

From the extracted folder with Python 3.10 or later, run the following. Only the standard library is needed. Keep assertions enabled.

```sh
cd selected
python -I -X utf8 check.py
python -I -X utf8 pair08.py
cd ..
```

Look for 4,290 accepted polynomial boxes and a successful check for pair (0,8) with 59 distance leaves and 45 exclusion leaves. The second calculation takes bounds on the parameters as inputs. The first enumerates 584 pair indices. Counting indices does not establish all 584 comparisons.

For the base archive, endpoint enclosures and a finite witness:

```sh
cd verification
python -B -X utf8 review.py audit
python -B -X utf8 endpoint_check.py --compare --repeat
python -B -X utf8 finite_graph.py
cd ..
```

The finite ratio is strictly between 1.5934984961922005 and 1.5934984961922006. The lower bound approaching the supremum requires a sequence of instances.

## 2. Build the base and check both extensions

Use Lean 4.38.0-rc1 and Lake. The Mathlib revision is pinned. Read verification/README.md before building. Preparing dependencies can require network access. From the extracted folder:

```sh
cd verification
python -B -X utf8 review.py unpack
cd work/v3
lake exe cache get
cd ../..
python -B -X utf8 review.py build --jobs 1
cd ../strict
python -B -X utf8 verify.py --v4 ../verification
cd ../chain
python -B -X utf8 verify.py --v4 ../verification
cd ..
```

For an existing trusted dependency cache, follow the alternative in verification/README.md and supply the same absolute `--packages PATH` on the build and both extension commands. Use a fresh `--out PATH` for repeated extension runs.

The [strictness record](strict/Audit.log) covers 13 fresh declarations. The [disk-chain record](chain/ChainAudit.log) covers 83, including those 13. The runs trust the compiled base. Check exit codes, the dependency reports and the absence of new axioms. The recorded logs describe earlier runs of these sources.

## 3. Optional replay of the main theorem

[Download Delaunay-Kernel.zip](https://github.com/MercuryOM/delaunay-stretch/releases/download/v4/Delaunay-Kernel.zip) and keep it unopened next to START-HERE.md. Its SHA-256 is `757eb991e0bcb804b50089f3de1c7f76a83cec10cdcdb1df19fa5246ab03913e`. With the matching leanchecker-paranoid and room for the 1.30 GB stream, run:

```sh
cd verification
python -B -X utf8 review.py replay --proof ../Delaunay-Kernel.zip
cd ..
```

This checks the single root DT.Paper.main. It does not cover the two extensions. [Tool versions and replay scope](https://github.com/MercuryOM/delaunay-stretch/blob/verification-1.0/v4/proof/records/BUILD.md).

## Provenance

The base directory comes from Delaunay-Verification.zip in the [v4.1 archive](https://doi.org/10.5281/zenodo.25481249). The downloadable bundle includes its contents, with the original source archive still in place for review.py. Check the bundle digest before extracting. Inside the bundle, FILES.sha256 records the individual files before any scripts are run.

OpenAI Codex developed and formalized the nonattainment and disk-chain corollaries. AI tools contributed substantially to proof development, code, checks and documentation. The author assumes responsibility for these materials. See RIGHTS.txt and the notices in each component.
