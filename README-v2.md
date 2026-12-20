> **Historical v2 notes.** [The complete result and Lean kernel verification are in v4.](README.md)

# A Lean-Verified Upper Bound on the Stretch Factor of Planar Delaunay Triangulations

MercuryOM · v2 · 20 December 2026

For every mesh satisfying DT.Mesh, every pair of distinct sites admits an edge path of length at most 1.59349860184618149764 times its Euclidean distance. The Lean theorem DT.Fast24.explicit_upper has no remaining comparison hypotheses. Sharpness remains open in this release. The proposed exact result still requires a lower-bound certificate. OpenAI Codex and Google Gemini contributed substantially to the mathematics, code and writing. No external peer review is claimed.

## Inspect the proof

- [Research note](v2/Upper-bound-v2.pdf)
- [Definitions](v2/clean24/Main.lean) and [upper bound](v2/clean24/Upper24.lean)
- [Build and replay instructions](v2/README.md)
- [Download the full archive with the kernel export](https://github.com/MercuryOM/delaunay-stretch-candidate/releases/tag/v2) · SHA-256 `8877ebe243301e52c63c45eef7484efa38aa40a92d5ef51242f421fcec294f61`

The source tree omits the large JSONL export. For replay use the release asset. Review of the statement and its geometric interpretation is welcome.

## Version history

The [v1 preprint](https://doi.org/10.5281/zenodo.25401596) and [v1 guide](README-v1.md) document the finite example and the proposed equality. Files outside v2/ are historical except for repository metadata. Use the v2 directory for current upper-bound verification.

Prior work includes [Mo, Cheng and Ding](https://arxiv.org/abs/2609.07979v6) and [Xia and Zhang](https://cccg.ca/proceedings/2011/papers/paper57.pdf). See [RIGHTS.txt](RIGHTS.txt).
