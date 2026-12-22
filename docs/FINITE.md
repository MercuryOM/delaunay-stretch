# A finite graph within 1.06 cm of the supremum on a 100 km scale

[Open the offline drawing](network.html) · [Integer checker](finite_graph.py) · [Lean proof of the index perturbation](IntegerOffset.lean)

The interval for the ratio on this particular graph is

    1.5934984961922005 < r < 1.5934984961922006

The example illustrates the lower bound and can be checked independently. The proof of the exact supremum uses an infinite sequence of finite triangulations in general position. Its validity is independent of the example.

## Reproduction

From the verification directory, with Python 3.10 or later, run

    python -B -X utf8 finite_graph.py
    python -B -X utf8 network.py

The first command checks all integer data, reconstructs the graph and checks upper and lower path certificates. Append --save-path PATH.json to save the 8,545 vertex indices in the upper certificate to a new file. The second command recomputes the graph and path and checks every encoded value in the offline drawing, including the edge list, against the rounded representation. The optional --write argument to network.py regenerates the viewer.

To rerun the two auxiliary Lean lemmas, use the environment described in [the rebuild guide](README.md) and run the command below after unpacking the archive and preparing the dependencies. It also runs both Python programs.

    python -B -X utf8 review.py example

Use --packages PATH_TO_DOT_LAKE_PACKAGES if using an existing trusted Lake dependency environment.

## The integer data

[finite-seeds.json.gz](finite-seeds.json.gz) contains a JSON object with four keys. The points field is an array of integer seed pairs. The faces field is a list of triples of zero-based indices in counterclockwise order. Source and target are the integer fields source and target with values 49345 and 98689. The coordinates of index j of the example are

    i = j + 1
    X[j] = 10^40 * points[j][0] + i
    Y[j] = 10^40 * points[j][1] + i^2

The coordinates are large because a small perturbation must be specified exactly. For illustration only, the viewer divides these integers by 10^70 and rounds to the nearest multiple of 10^(-9). It stores all 104,949 locations and 288,606 edges, though selected edges are shown by default. At extreme zoom two distinct locations can have indistinguishable drawing coordinates. The viewer requires a browser with DecompressionStream support. It works without a server or internet connection. Drag to pan, use the scale controls to zoom or move the slider along the walk. The length in the drawing is rounded. The exact bounds come from the integer checker.

## General position

Take the modulus m = 10^40. For i = 1,…,n the coordinates reduce modulo m to (i,i²). The oriented area determinant on three distinct sorted indices has residue (j−i)(k−i)(k−j). For four indices i < j < k < l, subtract the column of second coordinates from the squared-norm column of the circle determinant. The latter column becomes fourth powers. The determinant is congruent to

    −(j−i)(k−i)(l−i)(k−j)(l−j)(l−k)(i+j+k+l).

The absolute values of these nonzero products are at most 4n^7 < m. A zero integer determinant is therefore impossible. Permuting the indices affects only the sign. This argument needs no assumption on the original seed coordinates. The lemmas DelaunayExample.three and DelaunayExample.four in IntegerOffset.lean prove nonvanishing of these integer expressions on arbitrary seed pairs with the stated index bounds. They are separate from DT.Paper.main.

## Triangulation and Delaunay tests

The checker computes the convex hull by the two monotone chains in lexicographic order. Each directed edge occurs at most once among the directed triangle sides. The remaining unpaired directed edges form precisely the counterclockwise convex hull, and every point is used. Every triangle has strictly positive orientation. For any point away from all sides, cancellation of the internal sides gives total winding number one inside the hull and zero outside. Each triangle contributes one or zero, so their interiors cover the hull once off the sides. Closedness gives full coverage. An interior overlap or a proper crossing would give a region of multiplicity at least two. No three sites are collinear, ruling out split or overlapping sides. This proves the triangulation property.

The program checks the standard exact incircle determinant on each interior edge. Every neighboring triangle pair satisfies the strict local Delaunay inequality. To see that these tests imply empty circumdisks, linearly interpolate x²+y² over each triangle. The local determinant sign is precisely the condition for a convex bend across the edge. The piecewise linear function is convex on any segment meeting edges transversally and missing the vertices, since its slopes are nondecreasing. Approximation gives convexity on every segment. Consequently each face plane supports the lifted sites from below. This means that the corresponding circumdisk has empty interior relative to the sites. It also supplies a witnessing disk for every hull edge.

| Quantity | Checked count |
| --- | ---: |
| Sites | 104,949 |
| Convex hull sites | 26,238 |
| Triangles | 183,658 |
| Undirected edges | 288,606 |
| Interior edges | 262,368 |
| Edges in the upper-bound walk | 8,544 |

## The path certificate

Shortest-path search with edge lengths rounded down proposes an integer label at every site and a predecessor list. The program checks that the source label is zero and the squared difference of labels at the ends of every edge is at most its squared length. Telescoping therefore gives a lower bound equal to the target label on the length of every possible walk, including walks outside the triangles crossed by the query segment.

The program next checks an explicit walk back to the source, summing one plus the integer square root of each squared edge length. That sum is a strict upper bound on its length. Squaring the positive quantities in the comparisons with the terminal distance proves the two strict ratio bounds. The proof uses the checked labels and the checked walk independently of the algorithm used to find them. In particular the highlighted walk need not be asserted to be exactly shortest.

Only the two nondegeneracy calculations described above are formalized for these concrete data. The finite data, local Delaunay checks and distance certificates are checked with Python. See [the recorded output](records/finite.log).
