# The exact stretch factor of planar Delaunay triangulations

[Read the paper](v4/Delaunay.pdf) · [v4 release](https://github.com/MercuryOM/delaunay-stretch-candidate/releases/tag/v4) · [Checksums](v4/SHA256SUMS) · [v3 notes](README-v3.md)

Research preprint by MercuryOM, not peer reviewed.

The 46-page paper characterizes the sharp universal stretch bound (about 1.5934986018461814976) and proves the same supremum in general position. The v4 verification supplement builds on v3 and connects the paper to a standard graph formulation in Lean 4. The exported proof of DT.Paper.main passed local kernel replay.

Start with Delaunay.pdf. Delaunay-Submission.zip includes the paper, LaTeX and verification materials. Delaunay-Kernel.zip is optional for direct replay.

OpenAI Codex and Google Gemini contributed substantially to the mathematics, proof development, formalization, software and writing. See the paper for disclosure. All rights reserved, subject to third-party notices.
