# The Exact Stretch Factor of Planar Euclidean Delaunay Triangulations

MercuryOM · v3 · 20 December 2026

OpenAI Codex and Google Gemini contributed substantially to the mathematics, code and writing. This is a machine-checked preprint. Copyright 2026 MercuryOM. All rights reserved. Public access for reading and verification only.

## Scope of the result

Take a finite subset of the two-dimensional real Euclidean space. For a straight-line Delaunay triangulation of that set and two distinct sites, form the quotient of shortest-path length by the Euclidean distance between the sites. The collection of these quotients has a least upper bound U. The following strict enclosure is proved using rational endpoints.

    1.59349860184618149760 < U < 1.59349860184618149764

The proof identifies U by a unique analytic condition. The open interval alone would give an approximation. The formal results make no assertion that a finite configuration realizes the supremum.

| Claim | Lean declaration |
| --- | --- |
| Every finite site set admits at least one mesh | `DT.mesh_exists_for_sites` |
| Without four cocircular sites the edge predicate agrees with all empty-circle edges | `DT.Lean13A.noFourCocircular_mesh_edge_iff` |
| A finite route implies the existence of a shortest route | `DT.Exact25.shortest` |
| The proposed value works for every permitted triangulation | `DT.Exact25.upper` |
| Every smaller bound fails on some finite instance | `DT.Exact25.approach` |
| The original formal target | `DT.Exact25.target` |
| Analytic characterization and uniqueness of the real scalar | `DT.Exact25.equation_iff_sharp`, `DT.Exact25.unique` |
| Least upper bound of actual shortest-path ratios | `DT.Exact25.best`, `DT.Exact25.exact_ratio` |
| Equal suprema with and without general position | `DT.GP26.equal`, `DT.GP26.exact_value` |
| A sequence in general position with one fixed pair of endpoints converging in ratio to U | `DT.GP26.common_endpoints` |

### Definitions to audit first

[Main.lean](src/Main.lean) uses `EuclideanSpace ℝ (Fin 2)`. Its `Mesh` records a finite set of sites and an undirected edge relation with distinct endpoints. Edge interiors contain no site, distinct edges have disjoint relative interiors, and any compatible clear segment between distinct sites must be present. Every edge has a disk with both endpoints on its boundary and no site in its open interior. These are maximal straight-line triangulations under the empty-open-disk convention. Other sites on a common circumcircle are permitted. In particular, the universal statement does not require choosing a favorable diagonal. For collinear sites the clear compatible segments are the consecutive pairs.

The inductive predicate `Route` allows the empty walk and prepending an edge at its Euclidean cost. The minimum in [Ratios25.lean](src/Ratios25.lean) is witnessed by a route. For a fixed finite mesh the possible path lengths below a finite cap form a finite set, using a positive lower bound on edge lengths when there are edges. The shortest route is therefore well-defined for any pair connected by a route. The upper theorem supplies such a route for each pair of distinct sites.

`Universal` quantifies over all meshes and distinct sites. `Sharp` means the least real number with that property. `Ratios` collects the actual shortest-path ratios over all such choices. Taking all pairs at once gives the same supremum as taking the maximum over pairs for each fixed finite set and triangulation and then the supremum over instances. A set with fewer than two sites contributes no ratio.

`General` in [General26.lean](src/General26.lean) excludes zero signed area of any three distinct sites and a common equidistant center for any four distinct sites. `RatiosGP` imposes this additional condition. Consult [MeshExistencePartA.lean](src/MeshExistencePartA.lean) for the empty-edge characterization.

## The analytic number

Read `Equation` in [Exact25.lean](src/Exact25.lean), `Selected` in [Selection19.lean](src/Selection19.lean), `Central` in [Family19.lean](src/Family19.lean) and `rootTableCore` in [Transfer19.lean](src/Transfer19.lean) together. The system does not mention meshes, paths or their supremum. The formulas below guide source inspection. The Lean definitions include the displayed parameter ranges and the isolating conditions described below.

Let X be in (0,1) with cos X = X, let f be a real function, and abbreviate x = f(g) and c = √(1 − x²). Use the interval from −X to −0.283 for the differential equation in `Central`.

    fʹ(g) = c² [1 − U(x cos g + sin g)] / [1 + 2x² − U(3x cos g + c² sin g)]
    K(g)  = [1 − 2x² + U(x³ cos g + c² sin g)] / c³
    f(−X) ∈ (0.875, 0.879),    K(−X) = U sin X − 1
    F(a,g) = −a − U cos a cos g + sin a K(g)

For b in the contact box, take α in [0,0.5] with α + sin α = b − sin b, put h = −g − b + α, and define M(g,b) = F(b,g) − F(α,h). The square has center (−0.283907624545, 0.712253165885) and half-width 0.00002. See [StripODE.lean](src/StripODE.lean), [Direction19.lean](src/Direction19.lean), [Anchored19.lean](src/Anchored19.lean) and [ExactUpper.lean](src/DelaunayLean/ExactUpper.lean).

The selector requires U in the closed numerical bracket, a stationary point (G,B) with M(G,B) = 0, uniqueness of the stationary point on the square, tighter coordinate bounds, a positive Hessian margin throughout the square and enclosures for the dependent quantities. These additional conditions matter when reading the exact statement. Their existence is proved inside Lean. `DT.Path19.Selected.unique_min` gives nonnegativity and the unique zero on the square. `DT.Path19.Central.unique` gives uniqueness of f on the required time interval for fixed U and X. No global uniqueness outside the isolating conditions is asserted.

The existence argument appears in [ExactParameter20.lean](src/ExactParameter20.lean) and [Round20.lean](src/Round20.lean). The proof of uniqueness of U in [Exact25.lean](src/Exact25.lean) uses sharpness for **every** plan supplied by the selector. Any two least universal bounds must agree. This step is why the identification goes beyond a decimal enclosure.

## Proof map

### Upper direction

Start with `DT.Fast24.upper` in [Upper24.lean](src/Upper24.lean). Follow the reduction through [Joined23.lean](src/Joined23.lean) and the upper argument in the imported geometry modules. The switching estimate splits a coupled comparison by two shared angular quantities. Linear combinations cancel the auxiliary terms. This makes it possible to verify the remaining one-sided inequalities separately. [Dual24.lean](src/Dual24.lean), [Lean24F.lean](src/Lean24F.lean) and [Stage24.lean](src/Stage24.lean) provide links between analytic expressions, rational polynomial bounds and the checked tables. The search for effective coefficients is outside the trusted argument.

### Lower direction

The geometric construction uses a central piece, two reflected arms and a narrowing sequence of rescaled pieces on each arm. Shortcuts can come from different scales. `Plan.Compare` in [Round21.lean](src/Round21.lean) and the reductions in [Lean24M.lean](src/Lean24M.lean) specify the local obligations. [Joined25.lean](src/Joined25.lean) proves them at lag one for every plan. Its `all_pairs` has no comparison table as an unproved premise.

The [case index](pairs.tsv) has 584 entries. Each of two families contributes 36 unordered within-layer pairs and 256 ordered cross-layer pairs. The index is a reading aid. Its entries are not an enumeration of all meshes. The coverage argument is in Lean. See [Test25.lean](src/Test25.lean) for one checked subdivision rule, and [Hinge25.lean](src/Hinge25.lean) and [Fold25.lean](src/Fold25.lean) for two cases where the first copy and later copies use separate arguments. Each such case proves both required statements. Index positions are zero-based.

[Blocks20.lean](src/Blocks20.lean) uses the local comparisons to restrict limiting edges. [RouteLimit20.lean](src/RouteLimit20.lean) controls entire paths even when the number of short edges is unbounded. [Template20.lean](src/Template20.lean) ties the construction to finite triangulations. [Ratios25.lean](src/Ratios25.lean) turns sharpness into a statement about actual shortest paths.

### General position

The extra argument avoids assuming that an arbitrary triangulation of a degenerate set can be preserved by perturbation. Only specific spokes must survive.

1. [Split26.lean](src/Split26.lean) and [Separate26.lean](src/Separate26.lean) prove separation of the designated boundary sets. Distinct arcs on one arm are handled by reducing the difference of scale indices. The two terminals do not belong to any of these boundary sets.
2. [Disk26.lean](src/Disk26.lean) and [Shift26.lean](src/Shift26.lean) move the designated apex inward. Each required spoke then has a strictly empty witnessing disk. Strict emptiness is stable under a sufficiently small second perturbation.
3. [General26.lean](src/General26.lean) and [Motion26.lean](src/Motion26.lean) use a parabola through the fixed terminals. Along a linear interpolation, the relevant signed areas and circle determinants are nonzero polynomials. Finitely many triples and quadruples therefore avoid degeneracy for sufficiently small positive parameters. [Protect26.lean](src/Protect26.lean) combines the two perturbations simultaneously for a finite sample.
4. [Frame26.lean](src/Frame26.lean) produces finite nets at decreasing scales. [Flex26.lean](src/Flex26.lean) and [Block26.lean](src/Block26.lean) pass to barriers with both endpoints moving. [Reach26.lean](src/Reach26.lean) proves compactness of the enlarged set containing all sampled sites and extends the labels continuously. [Travel26.lean](src/Travel26.lean) uses the route limit on every subsequence. [Attain26.lean](src/Attain26.lean) then proves convergence of the actual shortest-path ratios.
5. [Exact26.lean](src/Exact26.lean) states both versions with the same scalar U.

## Review boundary

The kernel checks formal terms for exactly the definitions above. The chief external review question is whether these definitions express the intended geometric problem. Independent source rebuild and replay are also welcome. Earlier prose drafts include further claims about a disk-chain relaxation and separate numerical examples. The top-level theorems here concern the Delaunay stretch factor. This package makes no claim of peer review, publication priority or independent human verification.

