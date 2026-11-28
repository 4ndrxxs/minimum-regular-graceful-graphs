# The 22-vertex case

Lean excludes **3,149 of the 4,096 oriented endpoint patterns** of any putative 15-regular graceful simple graph on 22 vertices with 165 edges. The [table](remaining.tsv) lists **all 947** patterns still open in this formal search. For each of the six symmetric pairs of labels $(i,165-i)$, starting at $i=1$, the digit records neither endpoint (0), only the smaller (1), only the larger (2), or both (3). The labels 0 and 165 are compulsory.

The main census excludes 3,147 patterns. The separate proof for pattern 120202 and its reflection 210101 adds two. Lean checks that the masks are disjoint at those entries. Its `exactGraphExclusions` theorem counts the combined exclusions, and `graphRemaining` places every actual graph satisfying the assumptions in the displayed complement. The full names and the three joint kernel replays are in the [joint verification record](joint-verification.json). [Main census checks](verification.json) · [Hardest branch and reflection](hard-kernel.json)

The published sparse-ruler result requires at least 23 labels to realize every length through 165, which excludes a graph on 22 vertices. A separate native exhaustive search also excludes every endpoint pattern. The 947 entries above measure the outstanding work in the self-contained Lean exclusion. [Published minimum-mark enumeration](https://doi.org/10.1109/OJAP.2020.3043541) · [Native search and code](../../computations/README.md)

## Reproduction

Use a fresh directory on 64-bit little-endian Linux with Python 3.11 or later, GNU C++20, GNU Make, unzip and elan. The sources pin Lean 4.36.0 and mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Let `proofs` be the absolute path to this repository’s `certificates/165` directory. The main census, the independent branch and the three joint modules must all be checked. The source generation and proof checks can require considerable time and disk space.

```sh
mkdir census joint
tar -xzf "$proofs/source.tar.gz" -C census
tar -xzf "$proofs/remaining-proof.tar.gz" -C joint
unzip -q "$proofs/hard120202-compact-recipe.zip"
(cd hard120202 && sha256sum --check --quiet SHA256SUMS && python3 regenerate.py)
(cd joint && sha256sum --check --quiet SHA256SUMS)
python3 joint/replay.py --census census --hard hard120202 --census-archive "$proofs/source.tar.gz" --hard-compact "$proofs/hard120202-compact-recipe.zip" --audit-only
python3 census/replay.py Census22Final --jobs 4 --work census-work
python3 hard120202/prepare_replay.py census hard-work
make -s -f hard-work/replay.mk -j4 primitives
make -s -f hard-work/replay.mk -j1 checked
python3 joint/replay.py --census census --hard hard120202 --census-work census-work --hard-work hard-work --project census --work joint-work
```

The [hard-branch generator](hard120202-compact-recipe.zip) regenerates 19,569 numerical proof files and 513 files combining them. Starting from a new extraction reproduced the original trace of 20,403,247 nodes and the ordered SHA-256 digest of all 20,082 generated sources. [Fresh regeneration record](hard-source-roundtrip.json)

Fresh extraction verified all 24 Lean modules shared by the two published proofs. A separate run regenerated all 443 numerical groups and the 5,548 modules needed by the ordinary census, reproducing the source-tree digest for its graph theorem. The published archives also reproduced the exact 947-row table when downloaded at a fixed GitHub revision. [Shared source check](shared-sources.json) · [Census regeneration](cold-source-regeneration.json) · [Public download and table check](public-download.json)

| Input or output | SHA-256 |
|---|---|
| [Main census source](source.tar.gz) | `bfacc573c8c24dc97b9f99bb0614696a1d2cbb6d35d2d338905b74cd59b42183` |
| Hard-branch generator | `18df047eb23a59a4302ef5cbd8d7c50c855d3cb47fdc245dc45e3817ed7c24ce` |
| [Joint proof source](remaining-proof.tar.gz) | `3dc2d87c1853b894d566267297e3df333c8d5ac1e826a6ea8c15ec122b31a84b` |
| Remaining table | `4f6ef557fe7d395eb8073789be34a5a044695829269f1420c696745c6c6d7e1c` |
