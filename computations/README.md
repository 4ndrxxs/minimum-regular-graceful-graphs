# Computational lower bounds for regular graceful graphs

For a nonempty simple 15-regular graph, the number of vertices is even and at least 16, and the number of edges is 15 times half the order. The four possible orders below 24 are therefore 16, 18, 20 and 22.

## Endpoint enumeration

`prefix.cpp` searches for necessary conditions on the marks of a graceful graph of maximum degree 15. A state contains a set \(A\) of marks already placed at the two ends of the ruler, all their known distances, and the next undecided distance \(t\) from an endpoint. The remaining marks must lie in \([t,L-t]\). Distance \(L\) forces the initial marks \(0,L\).

At each step four branches select neither of \(t,L-t\), just the left one, just the right one, or both. When the marks placed so far are invariant under reflection, the two single-mark branches are reflections of each other. When the two positions coincide, there are only two choices. The branch selecting neither is possible only if \(A\) already measures \(L-t\). Every pair at that distance lies in the two endpoint strips out to \(t\), and a new realization must use one of the two positions under consideration.

Let \(r\) be the number of remaining marks and \(M\) the number of missing distances. Each missing distance requires a distinct chosen edge with a future endpoint. There are at most \(15r\) future incidences, and at most \(r|A|+\binom r2\) new pairs. These bounds give the first pruning rule.

For a possible future position \(p\), let \(c(p)\) be the number of distinct missing distances it measures to \(A\), capped at 15. At most \(\min(15,c(p)+r-1)\) missing distances can use \(p\), and the other \(r-1\) future marks can meet at most \(15(r-1)\). Discard \(p\) as a candidate if this combined upper bound is smaller than \(M\). Reject a branch with fewer than \(r\) candidates. Write \(S\) for the sum of the \(r\) largest \(c(p)\) over remaining candidates. At most \(S\) missing distances can have just one future endpoint. At most \(\binom r2\) can have two. Counting both edges and future incidences gives

\[
M\le S+\binom r2,\qquad 2M\le 15r+S.
\]

The implementation applies this second rule when \(r\le6\). It records a possible survivor whenever all distances are present. Its negative results exclude a graceful graph with the specified degree bound. The degree bound participates in the pruning.

| Vertices | Span | C++ node visits | Surviving branches |
|---:|---:|---:|---:|
| 16 | 120 | 16 | 0 |
| 18 | 135 | 871,269 | 0 |
| 20 | 150 | 168,085,005 | 0 |
| 22 | 165 | 16,763,882,077 | 0 |

The last line sums 4,096 separately executed depth-six prefixes and includes repeated checks in their common ancestors. The largest shard visited 817,948,153 nodes. Its prefix was `120202`, where each digit denotes neither (0), left (1), right (2), or both (3). `v22-shards.txt` records the full list of six-digit assignments, their node counts and their survivor counts. A control run on the positions of the 24-mark, 180-edge witness retained one survivor.

From this directory on Linux, a fresh run uses the following commands. The script records the graph parameters, prefix depth and executable digest next to the output file. It checks these on resumption and replays legacy rows that predate this record.

```sh
g++ -O3 -std=c++20 -march=native prefix.cpp -o /tmp/graceful15-prefix
/tmp/graceful15-prefix 16 120
/tmp/graceful15-prefix 18 135
/tmp/graceful15-prefix 20 150
python3 enumerate.py /tmp/graceful15-prefix 22 165 /tmp/fresh-shards.txt --jobs 12 --depth 6
LC_ALL=C sort -k1,1 /tmp/fresh-shards.txt | cmp - v22-shards.txt
```

The shard counts record the C++ search. The accompanying Lean certificates give separate graph-level conclusions. [165-edge formal certificate](../certificates/165/README.md)

## Degree 17

At degree 17 the same tests limit each future vertex to 17 incidences. The three searches below finished with zero surviving branches. The program also retained the known degree-15 and degree-17 witnesses when given their marks. For the remaining candidate, 204 edges on 24 vertices, the paper uses the published minimum of 25 ruler marks. [Search results and witness controls](degree17.json) · [Paper, Section 3](../paper/main.pdf)

| Vertices | Required edges | C++ node visits | Surviving branches |
|---:|---:|---:|---:|
| 18 | 153 | 16 | 0 |
| 20 | 170 | 2,461,759 | 0 |
| 22 | 187 | 1,807,971,155 | 0 |

```sh
g++ -O3 -std=c++20 -march=native prefix.cpp -o /tmp/graceful17-prefix
/tmp/graceful17-prefix 18 153 18446744073709551615 '' 17
/tmp/graceful17-prefix 20 170 18446744073709551615 '' 17
/tmp/graceful17-prefix 22 187 18446744073709551615 '' 17
```
