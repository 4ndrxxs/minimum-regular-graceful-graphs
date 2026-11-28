# Two endpoint tests for a 15-regular graceful graph with 165 edges

The Lean theorem `Graceful15.FormalSearch.BitTree.EndpointLocal.exactGraphExclusions` gives a set of **2,264** endpoint patterns and proves that every pattern in the set excludes every gracefully labeled 15-regular simple graph on 22 vertices. There are 4,096 patterns in the census. The remaining 1,832 pass these two tests.

## The two tests

A graceful labeling with span 165 has both 0 and 165 as vertex labels. For each integer j from 1 through 6, record whether j and 165 − j are marked. A digit of 0, 1, 2, or 3 means neither position, just j, just 165 − j, or both. The first digit gives the least significant two bits of the integer pattern code.

1. Every difference from 159 through 165 must occur. If two labels have such a difference, both lie in the two intervals from 0 through 6 and from 159 through 165. For each six-digit pattern, these intervals are completely specified. This test excludes 1,978 patterns.
2. At most ten marks can lie in those two intervals. Suppose t marks lie there. Their positive internal differences are among 1 through 6 and 153 through 165, a total of 19 values. Thus the corresponding vertices have at most 19 internal edges. They have at most t(22 − t) edges to the other vertices. Counting their degree incidences gives 15t ≤ 38 + t(22 − t), so t(t − 7) ≤ 38. Every integer t of at least eleven violates this inequality. The two mandatory endpoints use two of the allowed ten marks, so a pattern fails whenever at least nine of the twelve other positions are marked. This excludes 299 patterns.

A pattern failing the density test has at most three absent positions. The distance 165 − j has j + 1 candidate pairs with disjoint endpoints. Losing any distance other than 163 or 164 therefore requires at least four absences. Distance 164 is lost when both 1 and 164 are absent. Zero or one of the ten other positions may also be absent, giving eleven patterns. Losing distance 163 requires both 2 and 163 to be absent and also requires one of 1 or 164 to be absent, giving two more patterns. These two patterns retain distance 164. Thus exactly 13 patterns fail both tests.

The first test can also be counted using two subsets of offsets from 0 through 6. Include offset 0 on both sides. A long distance 165 − j is present exactly when j is the sum of one selected left offset and one selected right offset.

| Marked positions among 1 through 6 | Patterns | Patterns missing a long distance |
| ---: | ---: | ---: |
| 0 | 64 | 63 |
| 1 | 384 | 322 |
| 2 | 960 | 628 |
| 3 | 1,280 | 605 |
| 4 | 960 | 297 |
| 5 | 384 | 63 |
| 6 | 64 | 0 |

Python enumerates all 4,096 codes in `replay.py`. Lean checks the equivalence of both literal masks to the two tests on every code and verifies their cardinalities. The union has 1,978 + 299 − 13 = **2,264** elements. Its codes are listed in `criteria.json`.

The independent Python census written by Claude from the two tests gives 1,978, 299, 13, 2,264 and 1,832 for the first test, second test, intersection, union and complement. Its input contained the mathematical definitions and no expected counts. [Independent checker](claude-endpoint-counts.py)

## Reproduction on Linux

Download and unpack the [source archive](endpoint-argument.tar.gz). The [independent build record](endpoint-replay.json) records the applications of `leanchecker`, the permitted axioms and the source digest. The larger [22-vertex search](README.md) also excludes every pattern counted here.

The source archive contains every local Lean module used by the graph theorem. Python 3.10 or later and elan are sufficient for running the verifier. The Lean toolchain is 4.36.0. Mathlib is pinned at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From the extracted directory, use the following commands.

~~~sh
sha256sum --check --quiet SHA256SUMS
python3 replay.py --inspect
python3 replay.py
~~~

The last command downloads the pinned public dependencies if needed, checks every local source module, runs a separate Lean kernel replay of `EndpointCensus`, and records the axiom reports in `.endpoint-work/receipt.json`. A local project with the identical pinned Mathlib cache may be used instead.

~~~sh
python3 replay.py --project ../other-pinned-project --no-download
~~~

The proof of the degree bound is in `src/OldDegreeSupport.lean`. The two necessary conditions and the graph predicate are in `src/EndpointLocalRule.lean`. The theorem `maskCorrect` and the final counted graph statement are in `src/EndpointCensus.lean`.
