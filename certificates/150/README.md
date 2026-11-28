# Replaying the 150-edge exclusion

A 15-regular graph with 150 edges has 20 vertices. A graceful labeling must contain 0 and 150. For each of the six pairs of positions $(j,150-j)$, record whether it contains neither, the first, the second, or both. Every labeling has one of the resulting 4,096 prefixes.

The formal search starts with 2,208 exclusions obtained from elementary constraints. For the remaining prefixes it uses reflection and branches on the possible endpoints of an edge of a required length. Each step maintains a lower bound on the number of missing lengths and an upper bound on the incidences available at the remaining marks. Lean proves that every compatible graph survives each individual test. It then checks a certificate that excludes every prefix. [Search model](../../FormalSearch/Model.lean) · [Complete-cover theorem](../../FormalSearch/Closed150.lean) · [Graph conclusion](../../FormalSearch/Graph150.lean)

## Reproduction

From the repository root on Linux, use the pinned Lean toolchain, Python 3.10 or later and GNU C++20. The generator requires a fresh `FormalSearch/rounds` destination. It verifies fixed SHA-256 digests for all eight groups before installing the generated files.

```sh
lake exe cache get
python3 certificates/150/generate.py FormalSearch
python3 scripts/replay_search.py --target MinimumAfter150 --workers 2
```

The first Python command recreates 4,149 Lean source files totaling 100,644,839 bytes. GNU C++ proposes search instructions. The second command compiles their local import dependencies, rechecks the final module with `leanchecker`, and asks Lean to print the axioms of the named theorem. The allowed list is `propext`, `Classical.choice` and `Quot.sound`. The toolchain and mathlib revisions are recorded in the repository. [Generator](generate.py) · [Source fingerprints](verification.json) · [Graph and lower-bound kernel checks](kernel-replay.json) · [Replay script](../../scripts/replay_search.py)

The eight groups certify 5,272,457 search nodes. The [cohort table](cohorts.csv) records the work for each group. The [compressed module inventory](modules.csv.gz) lists the source and object digests, exit status, elapsed time and peak memory for each of the 4,149 generated modules. Two modules were timed again after a clock adjustment, and both repeated builds produced byte-identical objects. The two final graph-search modules also passed a [separate object replay](terminal-replay.json).

The full replay is CPU-intensive. Worker count controls the maximum number of concurrent Lean processes. The default is two. The replay reuses locally built objects only when their fingerprints match the source, transitive inputs, toolchain and object bytes. The following shorter command checks the first group, which excludes 2,669 prefixes. It uses the same generated sources.

```sh
python3 scripts/replay_search.py --target rounds.CohortA --workers 2
```

The declaration `Graceful15.FormalSearch.size_150_excluded` states that 150 cannot occur. The target `MinimumAfter150` proves that the minimum belongs to the two-element set consisting of 165 and 180. This statement and the 165-edge lower bound use only the ordinary Lean axioms. To select 180, the theorem `minimum_of_published_mark_bound` takes the published lower bound of 23 marks at length 165. It contradicts the 22 vertices that a 15-regular graph would have at this size. The 165-edge case has a separate partial kernel certificate. [Five declarations and their hypotheses](../../FormalSearch/MinimumAfter150.lean) · [165-edge certificate](../165/README.md)

A separate check assembled the 4,149 fingerprinted proof objects with 29 rebuilt foundation modules. It rechecked all eight cohort declarations, both terminal graph-search modules, and the final minimum dichotomy using this import tree. [Dependency and kernel receipt](sealed-dependencies.json)
