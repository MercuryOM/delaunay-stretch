# Selected checks for the exact stretch factor

These programs check selected estimates. Section and table numbers refer to the later manuscript. They do not prove the full theorem and do not replace the Lean package. They require Python 3.10 or newer and only the standard library. After unpacking, run from this directory with assertions enabled.

    python -X utf8 check.py
    python -X utf8 pair08.py

Both commands should exit with status zero. No network, Lean installation or package manager is needed. Do not run with -O. Expected counts are summarized below. Decimal approximations printed by the programs are for readability only.

## What check.py verifies

The input files are tables/profile.csv, tables/rays.csv and cases.tsv. The other five tables are included for reference. These are the ordinary data files from the article verification supplement. The program checks the 292+292 index set, the finite ray coefficient array, the rational bracket calculations in B.4 and B.5, the four affine comparisons of the four-site lemma, and selected polynomial inequalities in B.3. The small-angle profile bound follows from the face and derivative checks. The degree-9 tensor Bernstein representation and midpoint bisection use Python integers. The program uses 1.57079632679 < pi/2 < 1.57079632680. It does not verify the full derivative test for the potential or prove the other switch inequalities. In particular, an index check is not a verification of 584 geometric statements.

## What pair08.py verifies

This is a separate implementation of the computation for pair (0,8) in Appendix C.2. Its hypotheses include the bracket for U, the initial equation and isolating interval, the bound on the minimizer in Proposition 3.3 and the geometric definitions of the paper. It assumes those inputs and does not attempt to certify Proposition 3.3. The initial root is further enclosed by monotonicity. The seven-state system in C.1 is integrated by interval Taylor steps, not by reusing trajectory polynomials from Lean. All computations affecting acceptance use outward-rounded integer bounds with denominator 10^32. The supplied partition and witness identifiers are proposals, not assertions taken on trust.

The JSON tree is a transcription of k00a08x0 in v3/src/Cloud08Z25.lean. A node ["u",n,left,right] or ["v",n,left,right] divides one closed coordinate at n/10^20. A ["gap"] leaf checks both cross-endpoint inequalities. A ["pair",i,n,j,m] leaf proposes two sites. Identifiers 0,1,2 select the central arc, upper track and lower track with normalized parameter n/10^20. Only parameter 0 occurs on the lower track. Identifiers 4,6 select the ray at C or T at integer index n. This verifies witnesses against the full site set. The variable u goes from the top of the unit circle to C. The variable v goes from V to W along the first turn.

A pair box is accepted if the two orientations have opposite strict signs in the specified order and the determinant is strictly negative throughout. If inconclusive the program bisects the longer side. It refuses a box still unresolved at depth 18. All 59 distance leaves pass. The 45 witness leaves use 323 boxes after refinement with maximum additional depth 5. The check also bounds the scale, the four sites of Table 2, and the local shared-endpoint estimates in C.3 and C.4. These last checks do not include the complements of those neighborhoods. In particular they do not prove the entirety of pairs (2,3) or (11,16), the emptiness of all designated disks, or the other 583 comparisons.

## Provenance and limits

The table data and the proposed tree are shared with the article. Any transcription error in the geometry, implementation error or false hypothesis remains a possible source of error. The independent calculation is an additional way to inspect the paper. See RIGHTS.txt. Original Lean proof materials, endpoint_check.py and finite_graph.py are in the separate verification archive.
