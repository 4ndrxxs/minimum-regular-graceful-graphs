# The 22-vertex case

If a simple 15-regular graph on 22 vertices has a graceful labeling, its 165 edges use every difference from 1 to 165. In particular both 0 and 165 must occur as labels. For each of the six pairs of positions $(i,165-i)$ with $1 \le i \le 6$, record which positions are occupied. There are four possibilities per pair and $4^6=4,096$ oriented patterns.

Lean excludes **2,965** of these patterns. The theorem `exactGraphExclusions` gives a set with precisely this cardinality and proves that every pattern in it is impossible for any such graph. Its companion theorem `graph` places every hypothetical example among the remaining **1,131** patterns. Those patterns constitute the outstanding part of this Lean search. The published minimum-mark count excludes all 22-mark rulers of this length, and the separate native exhaustive search covers all 4,096 patterns. [Published lower bound](https://doi.org/10.1109/OJAP.2020.3043541) · [Native search](../../computations/README.md)

## Reproduction

On Linux, start at the repository root with Python 3.10 or later, a GNU C++20 compiler and elan. The archive contains the English proof notes, Lean sources, source generator and pinned Lake project. It regenerates and verifies the proof of each excluded pattern. The build can take considerable CPU time. [Source package](source.tar.gz) · [Theorem names and kernel checks](verification.json)

```sh
mkdir replay-165
tar -xzf certificates/165/source.tar.gz -C replay-165
cd replay-165
python3 replay.py C22Fast20 --emit-only --regenerate
python3 replay.py C22Fast20 --jobs 1
```

The first command inside the replay directory rebuilds the Lean source tree and checks its fingerprints. The second compiles the proofs, rechecks the final declarations with `leanchecker`, and verifies their axiom reports. The snapshot uses Lean 4.36.0 and mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

| Artifact | SHA-256 |
|---|---|
| Compressed source | `ef4751d4f18ce5e724bbaa4e0deb2feb0100e2bca1115c6d292a5885eed60f82` |
| Source closure of the graph exclusion theorem | `08bf5b66bd189652694e0b88ef24e1d8fc0f8e37aa65764052509190c60b3953` |
