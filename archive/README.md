# Research archive

These files document the development of the proof. For the exact result, read the [v4 paper](../v4/Delaunay.pdf) and the [v4.1 nonattainment note](../v4.1/Nonattainment/Note.pdf). For the current source bundle and disk-chain proof, start with [Verification files 1.0](../verification/README.md).

| Stage | What was available then | Where to look |
|---|---|---|
| v1 | Candidate value and a finite lower-bound example | [Historical guide](README-v1.md) · [Candidate manuscript](paper/Delaunay.pdf) |
| v2 | Upper bound at the proposed constant | [Historical guide](README-v2.md) · [Upper-bound note](v2/Upper-bound-v2.pdf) |
| v3 | Matching bounds and general position in Lean | [Historical guide](README-v3.md) · [Source tree](../v3/) |
| v4 | Exact result in graph terminology | [Paper](../v4/Delaunay.pdf) · [Formal interface](../v4/proof/DelaunayGraph.lean#L293-L307) |
| v4.1 | Strictness for finite instances | [Addendum](../v4.1/Nonattainment/Note.pdf) |

## Reproducing earlier work

Run historical v1 commands from this directory. The relative layout of `analytic`, `Audit03`, `finite`, `Lean04`, `Lean05`, `logs`, `paper` and `paste` has been preserved. The [v2 instructions](v2/README.md) apply to that snapshot. Use the [root checksum list](../SHA256SUMS) from the repository root for the current tree.

For a link written before the reorganization, the [previous layout](https://github.com/MercuryOM/delaunay-stretch/tree/verification-1.0) remains available at a fixed tag. Older proof obligations, status labels and experiment logs describe their respective stages. Earlier papers can have different definitions and section numbers.
