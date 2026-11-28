# The minimum size of a 15-regular graceful graph

**Theorem.** A nonempty finite simple 15-regular graceful graph has at least **180 edges**. The bound is attained on **24 vertices**. Ed Pegg Jr. predicted this value in 2019 when he asked for the smallest graceful graphs of each degree. [Original question](https://math.stackexchange.com/questions/3246000/graceful-graphs-with-valence-k) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

### The construction

A graceful labeling assigns distinct integers between 0 and the number of edges to the vertices. Subtract the smaller endpoint label from the larger on every edge. Each difference from 1 to the number of edges must occur exactly once.

Use the following 24 integers as vertex labels. They form a complete sparse ruler in Pegg’s 2022 data, so each distance from 1 through 180 is available. The choice of one pair per distance must also give every label exactly 15 neighbors. [Pegg’s ruler data, attachment line 174618](https://community.wolfram.com/t/sparse-ruler-data/20906)

```text
0, 1, 2, 3, 4, 57, 60, 63, 66, 69, 126, 129,
134, 139, 144, 149, 154, 159, 164, 169, 174, 176, 178, 180
```

For each distance, sort the possible pairs by their smaller endpoint. Choose the first pair, with the 23 exceptions in Table 1 of the paper. For example, at distance 3 the sixth pair is chosen, connecting 66 and 69. The resulting 180 edges give 15 neighbors at every vertex. The full list is ordered by increasing distance. [Edge list](data/degree-15.json) · [Rank rule and integer verifier](scripts/verify.py)

### All label sets attaining the minimum

Up to reflection, **exactly 1,682 vertex-label sets** can produce a 15-regular graceful graph with 180 edges. The larger version of Pegg’s data supplies 12,259 candidate sets. Taking their reflections gives 24,518 distinct oriented sets, equal to the published exhaustive count of 24-mark complete rulers of this length. We give a degree-15 edge selection for each of the 1,682 feasible sets and an obstruction for each of the 10,577 others. [Catalogue, certificates and verification instructions](certificates/180/README.md) · [Published ruler counts](https://oeis.org/A103300/b103300.txt)

There are **at least 1,682 graphs up to isomorphism**. For each of our constructions count the triangles through each vertex and sort the 24 counts. All 1,682 lists differ, and relabeling the vertices preserves the list. One feasible label set may support multiple graphs. [Lean proof of the invariant](FormalSearch/ExtremalFamily.lean)

Lean verifies 3,364 feasible oriented label sets and 21,154 infeasible ones directly. Their sum gives the lower bound 24,518. Combining it with the published upper bound proves the classification is exhaustive. The theorem that each feasible set has a unique representative up to reflection follows from geometry alone. [Formal classification and hypotheses](FormalSearch/CatalogueCounts.lean) · [Reproduction](certificates/180/README.md)

### Why 180 is the minimum

If a nonempty simple graph has degree 15 everywhere, its vertex count must be at least 16. Counting the two endpoints of each edge gives $15v=2m$, so the vertex count is even. The only possible smaller orders are 16, 18, 20 and 22. In a graceful labeling the vertex labels would form a complete ruler of length $m$. Published exhaustive sparse-ruler results give the following minimum mark counts. [Schwartau, Schröder, Wolf and Schoebel](https://doi.org/10.1109/OJAP.2020.3043541) · [Archived data](https://doi.org/10.21227/cd4b-nb07) · [Numerical table](https://oeis.org/A046693/b046693.txt)

| Available vertices | Required edges | Minimum ruler marks |
|---:|---:|---:|
| 16 | 120 | 19 |
| 18 | 135 | 21 |
| 20 | 150 | 22 |
| 22 | 165 | 23 |

Each row requires more distinct labels than the graph has vertices. This excludes every smaller size. We also checked the four cases independently with a degree-constrained exhaustive search. For 22 vertices and 165 edges it covered all 4,096 initial assignments used to split the search. The code, pruning argument and per-assignment counts are available to repeat the computation. [Independent computation](computations/README.md)

The separate Lean search for 22 vertices publishes its exact count of excluded endpoint patterns and a theorem describing where any hypothetical labeling would have to occur. [Current 165-edge certificate and reproduction instructions](certificates/165/README.md)

### A restriction on the vertex labels

In any regular graceful graph, let $c$ be the number of other vertices to which a given vertex is not joined. At most $c+1$ unordered pairs of distinct labels can have the same sum. If a sum occurs on exactly $t=c+1$ pairs, then $\binom{t}{2}$ is even. On 22 vertices with degree 15 this rules out seven such pairs, since $\binom{7}{2}=21$. The Lean theorem counts pairs of actual labels in the given graph, including pairs with no edge. [Theorem for simple graphs](StructuralBounds.lean) · [Parity proof](FormalSearch/SymmetricPairsParity.lean)

### Formal proof and reproduction

`Graceful15.exists_graceful_regular_graph` constructs a mathlib `SimpleGraph (Fin 24)`. Its conclusions include the exact edge count, degree at every vertex, label injectivity and exactly one unordered edge per positive difference through 180. An edge is represented by its endpoints in increasing vertex order. [Lean construction](Result.lean)

`Graceful15.minimum_of_ruler_exclusions` proves the minimum from four explicit sparse-ruler exclusions. Two of these have standalone Lean proofs using inequalities for integer vectors. The strongest combined declaration, `Graceful15.minimum_of_two_graph_exclusions`, takes just the 150-edge and 165-edge graph exclusions as hypotheses. The written proof obtains those bounds from the published table. The separate C++ search checks them independently. [Reduction to sparse rulers](Minimum.lean) · [Unconditional proofs for 120 and 135](Calibrations.lean) · [Combined Lean theorem](Bounds.lean)

Use the pinned Lean 4.36.0 toolchain from the repository root. Both Python checks use the standard library. Claude wrote the second checker independently from the integer certificate. The repository copy adds an explicit label-range check and a nonzero exit status on failure.

```sh
lake exe cache get
lake build
lake env leanchecker -v Result
lake env leanchecker -v Minimum
lake env leanchecker -v Calibrations
lake env leanchecker -v Bounds
lake env leanchecker -v StructuralBounds
lake env leanchecker -v Shenzhen
python scripts/verify.py
python scripts/claude_check.py
```

Pegg’s public prediction, the published ruler and the chosen edge representatives have distinct roles in the argument. The literature note records the scope of the search for an earlier construction. [Sources and search record](PRIOR-WORK.md)
