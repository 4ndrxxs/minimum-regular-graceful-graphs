# A fixed ruler for the 243-edge question

Knuth asks whether an 18-regular graceful simple graph with 243 edges exists. It would have 27 vertices. Line 340279 of Ed Pegg Jr.'s extended ruler data gives a set of 27 labels whose pairwise distances cover every integer from 1 to 243. Below we rule out that label set. The existence question for other sets of 27 labels remains open in this work. [Knuth, correction to answer 93 on page 178](https://www-cs-faculty.stanford.edu/~knuth/err4f7.textxt) · [Pegg's ruler archive](https://mathpuzzle.com/bigsparse.zip)

```text
0, 1, 2, 3, 7, 14, 21, 28, 43, 58, 73, 88, 103, 118,
133, 148, 163, 178, 193, 208, 216, 224, 232, 240, 241, 242, 243
```

**Proposition.** Every graph on these labels whose edges realize all distances from 1 to 243 has degree at least 22 at the vertex labeled 7.

**Proof.** For each of the following 22 distances, precisely one unordered pair of labels has that distance. In every such pair one endpoint is 7.

```text
4, 5, 6, 36, 51, 66, 81, 96, 111, 126, 141, 156, 171,
186, 201, 209, 217, 225, 233, 234, 235, 236
```

All 22 pairs must therefore occur as edges. Their other endpoints are distinct. This contradicts regularity of degree 18. The same conclusion holds for the reflected ruler because reflection preserves all absolute differences.

Lean verifies the uniqueness of each pair and the degree inequality in a finite simple graph. From the repository root, use the pinned Lean toolchain with the following commands. [Lean proof](../../Fixed243.lean) · [Kernel check](verification.json)

```sh
lake exe cache get
lake build GracefulGraphs
lake env leanchecker -v Fixed243
```

Claude Sonnet 5 independently identified all 22 forced neighbors from the labels alone. A separate count over the 351 unordered pairs checked its list. [Question, answer and comparison](independent-count.json)

## A restriction on every candidate

In a gracefully labeled $k$-regular graph on $n$ vertices, a nonconstant arithmetic progression fully contained in the labels has at most $n-k+1$ terms. Suppose it has $t$ terms. There are only $t-1$ distinct positive distances inside the progression, so the graph induced by those vertices has at most $t-1$ edges. If $t\ge n-k+2$, each of the $t$ vertices has at most $n-t\le k-2$ neighbors outside. Each would therefore have at least two neighbors inside. The induced graph would have at least $t$ edges by the degree sum formula, a contradiction.

At degree 18 on 27 vertices the maximum is ten. The displayed ruler contains the 13-term progression from 28 to 208 in steps of 15. The restriction applies to every alternative choice of the 27 labels. [Lean theorem](../../FormalSearch/ProgressionBound.lean) · [Kernel replay](progression-kernel.json)

The same edge count handles gaps. If $t$ distinct labels occupy any of $w$ equally spaced positions, their degree sum satisfies $tk\le 2(w-1)+t(n-t)$. At most $w-1$ internal edges use distinct lengths and at most $t(n-t)$ edges leave the chosen vertices. In the 243-edge problem, any twelve marks among eighteen equally spaced positions would require at least eighteen internal edges with only seventeen available lengths. The theorem applies for every choice of the occupied positions. [Independent count and review](window-review.json)

```sh
lake build GracefulSearch
lake env leanchecker -v ProgressionBound
```

A fresh public checkout reproduced both the general progression bound and the fixed-ruler obstruction through Lake. [Public revision and kernel replays](public-checkout.json)
