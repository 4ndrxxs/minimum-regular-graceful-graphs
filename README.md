# Minimum sizes of regular graceful graphs

**Theorem.** The smallest nonempty finite simple graceful graph of degree 15 has **180 edges on 24 vertices**. At degree 17 the minimum is **221 edges on 26 vertices**. Each graph is regular, so every vertex has the prescribed degree. Ed Pegg Jr. predicted both values in 2019. Explicit edge selections attain them, and published minimum-mark counts for sparse rulers exclude every smaller admissible size. [Original question](https://math.stackexchange.com/questions/3246000/graceful-graphs-with-valence-k) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

### The degree-15 construction

A graceful labeling assigns distinct integers between 0 and the number of edges to the vertices. Subtract the smaller endpoint label from the larger on every edge. Each difference from 1 to the number of edges must occur exactly once.

Use the following 24 integers as vertex labels. They form a complete sparse ruler in Pegg’s 2022 data, so each distance from 1 through 180 is available. The choice of one pair per distance must also give every label exactly 15 neighbors. [Pegg’s ruler data, attachment line 174618](https://community.wolfram.com/t/sparse-ruler-data/20906)

```text
0, 1, 2, 3, 4, 57, 60, 63, 66, 69, 126, 129,
134, 139, 144, 149, 154, 159, 164, 169, 174, 176, 178, 180
```

For each distance, sort the possible pairs by their smaller endpoint. Choose the first pair, with the 23 exceptions in Table 1 of the paper. For example, at distance 3 the sixth pair is chosen, connecting 66 and 69. The resulting 180 edges give 15 neighbors at every vertex. The full list is ordered by increasing distance. [Edge list](data/degree-15.json) · [Rank rule and integer verifier](scripts/verify.py)

### The degree-17 construction

Pegg's extended archive supplies a 26-mark ruler of length 221. On this ruler the first available pair at every distance, with 17 explicit exceptions, gives each vertex exactly 17 neighbors. Lean verifies injectivity, regularity, the edge count and the unique occurrence of every length on the graph's unordered edges. [Degree-17 Lean proof](Degree17.lean) · [Labels, edges and rank exceptions](data/degree-17.json) · [Source ruler, line 332691](https://mathpuzzle.com/bigsparse.zip)

The identity $17v=2m$ and simplicity leave four smaller candidates. Their vertex counts are 18, 20, 22 and 24, with edge counts 153, 170, 187 and 204. The published minimum ruler sizes are 21, 23, 24 and 25 marks, respectively. Each candidate has too few vertices. Lean excludes the 153- and 170-edge cases directly by integer inequalities. Its minimum theorem then needs just the two published exclusions at 187 and 204. [Lower-bound theorems](Degree17Bounds.lean) · [Kernel replay](certificates/221/lower-bounds.json) · [Published ruler enumeration](https://doi.org/10.1109/OJAP.2020.3043541)

Nanoda and Lean4Lean independently checked the proof export of the 221-edge construction. A clean checkout reproduced the build and the edge counts. [Construction checks](certificates/221/verification.json) · [Fresh-checkout record](certificates/221/public-checkout.json)

### All label sets attaining the degree-15 minimum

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

For 22 vertices, Lean has excluded 3,149 of the 4,096 starting patterns and the certificate lists all 947 remaining. Two short tests alone settle 2,264 of the 4,096 patterns. A label at distance at least 159 from another must belong to one of the two end intervals of length six. Those intervals together admit only 19 distinct internal edge lengths, which prevents them from containing eleven vertices of degree 15. [Current 165-edge certificate](certificates/165/README.md) · [The two endpoint tests and their overlap](certificates/165/endpoint-argument.md)

### A restriction on the vertex labels

In any regular graceful graph, let $c$ be the number of other vertices to which a given vertex is not joined. At most $c+1$ unordered pairs of distinct labels can have the same sum. If a sum occurs on exactly $t=c+1$ pairs, then $\binom{t}{2}$ is even. On 22 vertices with degree 15 this rules out seven such pairs, since $\binom{7}{2}=21$. The Lean theorem counts pairs of actual labels in the given graph, including pairs with no edge. [Theorem for simple graphs](StructuralBounds.lean) · [Parity proof](FormalSearch/SymmetricPairsParity.lean)

### Formal proof and reproduction

`Graceful15.exists_graceful_regular_graph` constructs a mathlib `SimpleGraph (Fin 24)`. Its conclusions include the exact edge count, degree at every vertex, label injectivity and exactly one unordered edge per positive difference through 180. An edge is represented by its endpoints in increasing vertex order. [Lean construction](Result.lean)

Lean excludes every graph of sizes 120, 135 and 150. The first two cases use integer inequalities. For 150, a proof-producing search checks all 4,096 initial endpoint patterns. It follows in Lean that every nonempty finite simple 15-regular graceful graph has at least 165 edges and that the minimum is either 165 or 180. The published bound of 23 marks at length 165 selects 180, since the graph would have only 22 vertices. [150-edge proof and reproduction](certificates/150/README.md) · [Graph-level lower bound and exact hypotheses](FormalSearch/MinimumAfter150.lean) · [Unordered-edge formulation](FormalSearch/GraphLabeling.lean)

Use the pinned Lean 4.36.0 toolchain from the repository root. The Python verifiers use the standard library. Claude independently wrote the second degree-15 checker and the degree-17 checker from the rank instructions. The repository versions explicitly check the label range and exit with an error if a check fails.

```sh
lake exe cache get
lake build
lake env leanchecker -v Result
lake env leanchecker -v Minimum
lake env leanchecker -v Calibrations
lake env leanchecker -v Bounds
lake env leanchecker -v StructuralBounds
lake env leanchecker -v Shenzhen
lake env leanchecker -v Degree17
lake env leanchecker -v Degree17Bounds
python scripts/verify.py
python scripts/claude_check.py
python scripts/verify_degree17.py
```

Pegg’s public prediction, the published ruler and the chosen edge representatives have distinct roles in the argument. The literature note records the scope of the search for an earlier construction. [Sources and search record](PRIOR-WORK.md)

### The open 243-edge case

Knuth asks whether an 18-regular graceful graph on 27 vertices can have 243 edges. For the 27 labels listed at length 243 in Pegg's extended archive, a direct count forces 22 distinct edges at the vertex labeled 7. This rules out that particular set of labels. The existence question over all label sets remains open here. [Proof and 22 forced distances](certificates/243/README.md) · [Knuth's correction to answer 93](https://www-cs-faculty.stanford.edu/~knuth/err4f7.textxt)

Every candidate must also avoid eleven labels in arithmetic progression. Even twelve labels among eighteen equally spaced positions would require eighteen internal edges with only seventeen available lengths. More generally, a graceful regular graph with $n$ vertices and degree $k$ has at most $n-k+1$ labels in any arithmetic progression fully contained in its label set. [Proof on the unordered edges of a simple graph](FormalSearch/ProgressionBound.lean)
