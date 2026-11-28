# Which 24 labels support a 15-regular graceful graph?

Exactly **1,682** sets of 24 labels spanning 0 through 180 support a graceful 15-regular graph, up to the reflection $x\mapsto180-x$. The certificates exhibit **1,682 pairwise nonisomorphic graphs**. This second count is a lower bound because a single set of labels can support several choices of edges.

### Coverage of the label sets

The vertex labels of every candidate graph must form a ruler realizing all 180 positive distances. The minimum number of marks for this length is 24. Pegg's `bigsparse.zip` contains 12,259 sets on lines 260205 through 272463 of `bigsparse.txt`. The verifier reconstructs every set from its gap lengths and checks all 180 distances. It forms the reflections, compares them as integer tuples and obtains 24,518 distinct oriented rulers. This matches the published exhaustive count at length 180. The smaller attachment on the Wolfram page contains 8,835 of the 12,259 representatives. [Pegg's data](https://community.wolfram.com/t/sparse-ruler-data/20906) · [Larger archive](https://mathpuzzle.com/bigsparse.zip) · [Schwartau et al.](https://doi.org/10.1109/OJAP.2020.3043541) · [OEIS A103300, including the convention for reflections](https://oeis.org/A103300) · [Numerical table](https://oeis.org/A103300/b103300.txt)

### Certificates for the individual decisions

Each line in the compressed file contains a source line number and a proof. Vertex indices start at zero in increasing label order. For a positive case the 180 integers give the lower endpoints in order of increasing difference. For every selected edge the verifier checks that both endpoints are present. It counts all degrees and enumerates the triangles through each vertex. Sorting these 24 triangle counts gives a different list for each of the 1,682 graphs. [Certificate file](catalogue.jsonl.gz) · [Independent integer verifier](reviewer.py)

| Verdict or obstruction | Label sets |
|---|---:|
| An explicit choice of 180 edges | 1,682 |
| Integer weights on the 24 vertices | 5,577 |
| Parities on the 24 vertices | 4,934 |
| A proof by cases using those two obstructions | 66 |
| **Total** | **12,259** |

For vertex weights $h_i$, each 15-regular choice uses a total endpoint weight of $15\sum_i h_i$. At each distance take the largest endpoint sum of any remaining candidate edge. If the sum of these 180 maxima falls below the required total, the choice is impossible. For a parity certificate all candidates at a given distance have the same endpoint sum modulo two. The sum forced by the distances must agree with the sum forced by the degrees. A split fixes one candidate edge on its first branch and discards it on the other. Both branches carry independently checkable negative certificates. [Lean proofs of the three rules](../../FormalSearch/RulerCatalogue.lean)

### Reproduction

Run from the repository root with Python 3.11 or later. The verifier obtains Pegg's archive, checks its SHA-256 and uses only the Python standard library. Supply `--archive /path/to/bigsparse.zip` to use a local copy. Claude wrote the independent graph, obstruction and triangle checks before receiving our answers. The repository version uses the larger archive's line range.

```sh
python -O certificates/180/verify.py
```

To generate Lean proofs of the 1,682 graph constructions and their pairwise nonisomorphism, use the pinned Lean toolchain and the commands below. The generator packs labels, chosen endpoints and adjacency rows as integers. Lean checks their mathematical meaning in `SimpleGraph (Fin 24)`. The final theorem quantifies over the graphs and their labelings. [Lean construction and isomorphism invariant](../../FormalSearch/ExtremalFamily.lean)

```sh
lake exe cache get
python certificates/180/verify.py --generate-lean FormalSearch
python scripts/replay_search.py --target ExtremalGallery --workers 3
```

To check which label sets admit a graph, generate the individual obstructions and their supporting arithmetic. The Lean kernel checks each decision against all simple graphs on the 24 labels. One additional rule shortens the proof trees. When the maximum total endpoint weight equals the weight required by regularity, each chosen edge must attain its own distance's maximum. The rule retains every tied pair. [Formal obstruction proofs](../../FormalSearch/FixedRulerProof.lean)

```sh
python certificates/180/verify.py --generate-classification FormalSearch
python scripts/replay_search.py --target CatalogueCounts --workers 4
```

The theorem `verified_lower_bounds` proves directly that at least 3,364 oriented label sets support a graph and at least 21,154 complete oriented label sets exclude every such graph. It also proves that there are at least 24,518 complete oriented sets in total. For exact equality, `classification_from_published_upper` takes the published upper bound of 24,518 as its only numerical hypothesis. The conclusion includes exactly 1,682 supporting label sets up to reflection. [Count statements](../../FormalSearch/CatalogueCounts.lean)

Each supporting set has a unique representative under reflection. A symmetric set of 24 marks in this interval can measure at most 144 positive distances, whereas a complete ruler must measure 180. This part holds independently of the published count. [Geometric bound](../../FormalSearch/ReflectionGeometry.lean) · [Unique representative](../../FormalSearch/ReflectionClasses.lean)

The graph-family proof also passed two independent implementations of the Lean kernel, Nanoda and Lean4Lean. Both checked the same 40,042,997-byte declaration export. Lean4Lean checked 29,706 declarations. The label-set classification used 2,251 generated Lean source files. [Verification record](verification.json)

Nanoda also checked the complete 309,556,021-byte export of the label-set classification theorem. Its numerical hypothesis is the published upper bound of 24,518 oriented rulers. [Classification check and export fingerprint](classification-nanoda.json)

A fresh public checkout regenerated all 2,251 classification files, compiled all 2,262 local modules in the final dependency tree, and replayed the lower bounds, the classification under the published upper bound, and uniqueness up to reflection. [Fresh checkout and commands](classification-checkout.json)
