> **Historical v3 notes.** [The complete result and Lean kernel verification are in v4.](../README.md)

# The Exact Stretch Factor of Planar Euclidean Delaunay Triangulations

**Solved in Lean 4. The optimal universal stretch factor is approximately 1.5934986018461814976. The proof characterizes it uniquely by an analytic system and establishes matching upper and lower bounds, including for points in general position.**

The exact supremum U satisfies the strict bounds

    1.59349860184618149760 < U < 1.59349860184618149764

Every finite planar Euclidean Delaunay triangulation satisfies the bound U, including every legal choice of cocircular diagonals. For every smaller bound there are finite examples violating it. Even with no three collinear and no four cocircular sites, one fixed pair of endpoints suffices along a sequence of examples approaching U.

## Verify v3

- [Proof and definition map](../v3/REVIEW.md)
- [Mesh and path definitions](../v3/src/Main.lean) · [Shortest paths](../v3/src/Ratios25.lean)
- [Exact value and uniqueness](../v3/src/Exact25.lean) · [General position](../v3/src/Exact26.lean)
- [Rebuild instructions](../v3/README.md) · [Download v3](https://github.com/MercuryOM/delaunay-stretch/releases/tag/v3)

Archive SHA-256 `2ed6faf0253a900d3f5d51f7a3b400aecc03d8199a0697f6845874adaacf0c95`

MercuryOM · v3 · 20 December 2026

OpenAI Codex and Google Gemini contributed substantially to the mathematics, code and writing. This is a machine-checked preprint. Copyright 2026 MercuryOM. All rights reserved. Public access for reading and verification only.

## Earlier versions

[v2](README-v2.md) established the upper bound. [v1](README-v1.md) presented the conjecture and a finite lower bound. Previous versions remain available for comparison. The repository name is retained for link stability.

Prior work includes [Mo, Cheng and Ding](https://arxiv.org/abs/2609.07979v6) and [Xia and Zhang](https://cccg.ca/proceedings/2011/papers/paper57.pdf). See [RIGHTS.txt](../RIGHTS.txt).
