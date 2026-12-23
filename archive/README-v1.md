> **Historical v1 notes.** [The complete result and Lean kernel verification are in v4.](../README.md)

# A candidate exact stretch factor for planar Delaunay triangulations

MercuryOM · v1 · 19 December 2026 · Research preprint

**The exact value remains a conjecture in this release.** The proposed value is approximately 1.5934986018461814976. A separate finite construction gives a directly checkable lower bound greater than **1.59332868**. The finite comparison does not use the differential equation or the proposed characterization of extremal chains.

## Start with the finite example

Read [the two-page note](paper/Finite.pdf). From this directory, with Python 3.10+ and assertions enabled, run both commands.

```sh
python -B finite/finite.py
python -B Audit03/ties.py
```

The first command verifies the triangulation and integer labels for 58,774 sites. The second adds all 71 alternate diagonals on tied faces simultaneously. Both check the strict comparison by integer arithmetic. The argument that the comparison persists for small perturbations is a mathematical argument in the note.

## Manuscripts

1. [Main preprint](paper/Delaunay.pdf) gives the candidate equality and proposed proof. Section 11 is independent of the candidate equality.
2. [Limit edges and degenerating ladders](paper/Foundations.pdf) introduces the support and path notation used in the next supplement.
3. [Localizing limiting edges and cutting at axial contacts](paper/Supplement.pdf) gives the later reductions and states the open obligations.

Each PDF has a LaTeX source in the same directory. Compile there with Tectonic. The main paper uses tracks.pdf. The preprint and finite note report overlapping work.

## What is still open here?

- Upper argument. The formal reduction in Lean05/Lean/Strict.lean assumes ordered angular data. Deriving the model from actual geometric limits and justifying admissibility, normalization and stationary variations remain essential.
- Lower argument. Lean05/Lean/Combined.lean retains explicit hypotheses. The same-side reduction leaves four continuous families per arm, (0,0), (0,1), (1,1) and (1,2), conditional on the supporting sets, local certificates, samples and fan rules. The geometric correspondence of the programs to these hypotheses needs review.
- Numerical and formal work. A successful replay checks specific predicates. The interval routines are external to Lean. The conditional theorem does not prove the candidate value.

## Additional replay

Use the archive as extracted, without line-ending conversion. From the root run the following commands. The numerical suite was tested with Python 3.13, python-flint 0.9.0, NumPy 2.5.4, SymPy 1.14.0 and GCC 16.2 on x86-64 with AVX2 and OpenMP. Use the supplied compiler flags. Do not use Python -O or fast-math.

```sh
python -B paste/check_all.py --manifest-only
python -B paste/check_all.py
python -B Lean04/wall.py
python -B Lean05/ring.py
python -B Lean05/ring.py --alternate
```

The replay includes corrected sinc derivative code. The two interval runs share inputs and some code. The alternative run is not an independent implementation of the entire argument.

For the 50 main modules use Lean 4.38.0-rc1 and a matching project with Mathlib already built. The analytic directory supplies a toolchain and Lake manifest. With Lean and Lake installed, dependencies can be prepared from that directory with `lake exe cache get`. Run `lake build DelaunayLean` there for the separate analytic modules and `lake env lean ../Audit03/Curvature.lean` for the additional inequality. From the archive root, with the executable of the matching Lean toolchain, run

```sh
python -B Lean05/verify.py analytic /path/to/lean
```

The main verifier uses a fresh temporary build directory. See [replay logs](logs/) and [the checksum list](../SHA256SUMS). A manifest checks file integrity relative to the supplied list. It does not authenticate the author.

## Attribution and review

OpenAI Codex and Google Gemini contributed substantially to the research, proof development, programs and writing. No external peer review is claimed. Corrections with a specific lemma, missing condition or failing input are especially welcome.

Prior work includes [Xia and Zhang (2011)](https://cccg.ca/proceedings/2011/papers/paper57.pdf) and [Mo, Cheng and Ding (2026), v6](https://arxiv.org/abs/2609.07979v6).

