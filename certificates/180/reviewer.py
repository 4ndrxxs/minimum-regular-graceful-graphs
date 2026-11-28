#!/usr/bin/env python3
"""
Verifier for a per-line YES/NO classification of 24-mark rulers (marks on
0..180, strictly increasing, endpoints 0 and 180) against the question:
"can exactly one unordered pair of marks be chosen for every difference
1..180 so that each of the 24 marks lies in exactly 15 chosen pairs?"

Two infeasibility obstructions are checked, each sound for the reason below.

- "w" (weight) obstruction: give 24 integer weights h[0..23] for the marks
  (by sorted-order index). In ANY valid selection every mark appears in
  exactly 15 chosen pairs, so the total of (weight(lo)+weight(hi)) over the
  180 chosen pairs is forced to equal 15*sum(h). But that total can never
  exceed, for each difference, the best (maximum) endpoint-weight sum among
  the pairs still legal for that difference in the current domain, summed
  over all 180 differences. If 15*sum(h) exceeds that achievable ceiling,
  no valid selection can exist in the current domain.

- "p" (parity) obstruction: give a 24-bit mask over mark indices. If, for a
  given domain, every legal pair at a fixed difference has the same parity
  of (mask-bit(i)+mask-bit(j)), then any valid selection's pair at that
  difference is forced to contribute that parity. Summing the forced parity
  over all 180 differences (mod 2) must then equal 15*popcount(mask) mod 2,
  since each masked mark contributes its bit exactly 15 times across the
  selection. If the two sides differ mod 2, no valid selection can exist.

A "b" (branch) node case-splits the legal pairs for one difference into
"exactly this pair" (left) and "all others" (right); both children must
independently prove infeasibility, and together they cover every choice
for that difference, so the split is sound. Domains for all other
differences are inherited unchanged.

A "g" (graph/construction) node is only meaningful as a whole-row verdict
(it is rejected anywhere else): it exhibits the 180 chosen pairs directly
and is checked by brute-force recomputation from the raw marks.

This script draws no general mathematical conclusion -- it checks, line by
line, only the 12,259 rulers supplied on line numbers 260205..272463
inclusive, together with exactly one accompanying proof per line, and
reports what those specific proofs establish.
"""
import sys
import json


class VerificationError(Exception):
    pass


RULER_START_LINE = 260205
RULER_COUNT = 12259
NUM_MARKS = 24
MAX_DIFF = 180
DEGREE = 15


def parse_rulers(path):
    rulers = {}
    with open(path, "r", encoding="ascii") as f:
        for lineno_in_file, raw in enumerate(f, 1):
            raw = raw.strip()
            if not raw:
                continue
            toks = raw.split()
            if len(toks) != 1 + NUM_MARKS:
                raise VerificationError(
                    f"ruler file line {lineno_in_file}: expected {1+NUM_MARKS} tokens, got {len(toks)}"
                )
            try:
                vals = [int(t) for t in toks]
            except ValueError:
                raise VerificationError(f"ruler file line {lineno_in_file}: non-integer token")
            src = vals[0]
            marks = tuple(vals[1:])
            if src in rulers:
                raise VerificationError(f"duplicate source line number {src}")
            if marks[0] != 0 or marks[-1] != MAX_DIFF:
                raise VerificationError(f"source line {src}: marks must start at 0 and end at {MAX_DIFF}")
            for a, b in zip(marks, marks[1:]):
                if b <= a:
                    raise VerificationError(f"source line {src}: marks not strictly increasing")
            rulers[src] = marks
    return rulers


def check_index_coverage(rulers):
    expected = set(range(RULER_START_LINE, RULER_START_LINE + RULER_COUNT))
    actual = set(rulers.keys())
    if actual != expected:
        missing = expected - actual
        extra = actual - expected
        raise VerificationError(
            f"line-number coverage mismatch: missing={len(missing)} extra={len(extra)}"
        )


def check_complete(src, marks):
    diffs = set()
    for i in range(NUM_MARKS):
        for j in range(i + 1, NUM_MARKS):
            diffs.add(marks[j] - marks[i])
    missing = set(range(1, MAX_DIFF + 1)) - diffs
    if missing:
        raise VerificationError(f"source line {src}: ruler incomplete, missing differences {sorted(missing)[:5]}...")


def check_distinct_up_to_reversal(rulers):
    seen = {}
    for src, marks in rulers.items():
        rev = tuple(MAX_DIFF - m for m in reversed(marks))
        canon = min(marks, rev)
        if canon in seen:
            raise VerificationError(
                f"source lines {seen[canon]} and {src}: identical rulers up to reversal"
            )
        seen[canon] = src


def parse_proofs(path, rulers):
    proofs = {}
    with open(path, "r", encoding="utf-8") as f:
        for lineno_in_file, raw in enumerate(f, 1):
            raw = raw.strip()
            if not raw:
                continue
            try:
                obj = json.loads(raw)
            except json.JSONDecodeError:
                raise VerificationError(f"proof file line {lineno_in_file}: invalid JSON")
            if not isinstance(obj, list) or len(obj) != 2:
                raise VerificationError(f"proof file line {lineno_in_file}: expected [sourceLine, proof]")
            src, proof = obj
            if not isinstance(src, int):
                raise VerificationError(f"proof file line {lineno_in_file}: sourceLine not an int")
            if src in proofs:
                raise VerificationError(f"duplicate proof for source line {src}")
            proofs[src] = proof
    if set(proofs.keys()) != set(rulers.keys()):
        missing = set(rulers.keys()) - set(proofs.keys())
        extra = set(proofs.keys()) - set(rulers.keys())
        raise VerificationError(
            f"proof coverage mismatch: missing={len(missing)} extra={len(extra)}"
        )
    return proofs


def build_root_domain(src, marks):
    dom = [None] * (MAX_DIFF + 1)
    for d in range(1, MAX_DIFF + 1):
        pairs = frozenset(
            (i, j)
            for i in range(NUM_MARKS)
            for j in range(i + 1, NUM_MARKS)
            if marks[j] - marks[i] == d
        )
        if not pairs:
            raise VerificationError(f"source line {src}: empty domain at difference {d}")
        dom[d] = pairs
    return tuple(dom)


def replace_domain(dom, idx, value):
    return dom[:idx] + (value,) + dom[idx + 1:]


def verify_no(src, node, dom):
    if not isinstance(node, list) or len(node) < 2:
        raise VerificationError(f"source line {src}: malformed proof node")
    tag = node[0]

    if tag == "w":
        h = node[1]
        if not isinstance(h, list) or len(h) != NUM_MARKS or not all(isinstance(x, int) for x in h):
            raise VerificationError(f"source line {src}: 'w' node needs {NUM_MARKS} integer weights")
        total_max = 0
        for d in range(1, MAX_DIFF + 1):
            pairs = dom[d]
            if not pairs:
                raise VerificationError(f"source line {src}: empty domain at difference {d}")
            total_max += max(h[i] + h[j] for (i, j) in pairs)
        if not (DEGREE * sum(h) > total_max):
            raise VerificationError(f"source line {src}: 'w' obstruction does not hold")
        return

    if tag == "p":
        mask = node[1]
        if not isinstance(mask, int) or not (0 <= mask < (1 << NUM_MARKS)):
            raise VerificationError(f"source line {src}: 'p' node needs a {NUM_MARKS}-bit mask")
        bits = [(mask >> k) & 1 for k in range(NUM_MARKS)]
        popcount = bin(mask).count("1")
        total_parity = 0
        for d in range(1, MAX_DIFF + 1):
            pairs = dom[d]
            if not pairs:
                raise VerificationError(f"source line {src}: empty domain at difference {d}")
            parities = {(bits[i] + bits[j]) % 2 for (i, j) in pairs}
            if len(parities) != 1:
                raise VerificationError(f"source line {src}: mixed parity at difference {d}")
            total_parity += parities.pop()
        if (total_parity % 2) == ((DEGREE * popcount) % 2):
            raise VerificationError(f"source line {src}: 'p' obstruction does not hold")
        return

    if tag == "b":
        if len(node) != 6:
            raise VerificationError(f"source line {src}: 'b' node needs 6 fields")
        _, d0, i, j, left, right = node
        if not all(isinstance(x, int) for x in (d0, i, j)):
            raise VerificationError(f"source line {src}: 'b' node fields must be integers")
        if not (0 <= d0 <= MAX_DIFF - 1):
            raise VerificationError(f"source line {src}: 'b' node gap out of range")
        if not (0 <= i < j < NUM_MARKS):
            raise VerificationError(f"source line {src}: 'b' node needs i<j vertex indices")
        diff = d0 + 1
        pairs = dom[diff]
        if not pairs:
            raise VerificationError(f"source line {src}: empty domain at difference {diff}")
        if (i, j) not in pairs:
            raise VerificationError(f"source line {src}: split pair not in current domain")

        left_dom = replace_domain(dom, diff, frozenset({(i, j)}))
        right_set = pairs - {(i, j)}
        if not right_set:
            raise VerificationError(f"source line {src}: right child domain would be empty")
        right_dom = replace_domain(dom, diff, right_set)

        verify_no(src, left, left_dom)
        verify_no(src, right, right_dom)
        return

    if tag == "g":
        raise VerificationError(f"source line {src}: 'g' tag only allowed at root")

    raise VerificationError(f"source line {src}: unknown proof tag {tag!r}")


def verify_yes(src, node, marks):
    if not isinstance(node, list) or len(node) != 2 or node[0] != "g":
        raise VerificationError(f"source line {src}: malformed 'g' node")
    starts = node[1]
    if not isinstance(starts, list) or len(starts) != MAX_DIFF or not all(isinstance(x, int) for x in starts):
        raise VerificationError(f"source line {src}: 'g' node needs {MAX_DIFF} integer starts")

    mark_set = set(marks)
    index_of = {m: k for k, m in enumerate(marks)}
    counts = {m: 0 for m in marks}
    edges = []
    for d in range(1, MAX_DIFF + 1):
        lo = starts[d - 1]
        hi = lo + d
        if lo not in mark_set or hi not in mark_set:
            raise VerificationError(f"source line {src}: chosen pair at difference {d} not on the ruler")
        counts[lo] += 1
        counts[hi] += 1
        edges.append((index_of[lo], index_of[hi]))

    if any(c != DEGREE for c in counts.values()):
        raise VerificationError(f"source line {src}: not every mark occurs exactly {DEGREE} times")

    return edges


def triangle_multiset(edges):
    adj = [set() for _ in range(NUM_MARKS)]
    edge_lookup = set()
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
        edge_lookup.add((a, b) if a < b else (b, a))

    counts = []
    for v in range(NUM_MARKS):
        neigh = sorted(adj[v])
        cnt = 0
        for p in range(len(neigh)):
            for q in range(p + 1, len(neigh)):
                a, b = neigh[p], neigh[q]
                key = (a, b) if a < b else (b, a)
                if key in edge_lookup:
                    cnt += 1
        counts.append(cnt)
    return tuple(sorted(counts))


def main():
    if len(sys.argv) != 3:
        print("usage: verifier.py <rulers_file> <proofs_file>", file=sys.stderr)
        return 2

    rulers_path, proofs_path = sys.argv[1], sys.argv[2]

    try:
        rulers = parse_rulers(rulers_path)
        check_index_coverage(rulers)
        for src, marks in rulers.items():
            check_complete(src, marks)
        check_distinct_up_to_reversal(rulers)
        proofs = parse_proofs(proofs_path, rulers)

        feasible = 0
        infeasible = 0
        triangle_multisets = set()

        for src in sorted(rulers.keys()):
            marks = rulers[src]
            node = proofs[src]
            if not isinstance(node, list) or not node:
                raise VerificationError(f"source line {src}: malformed proof")

            if node[0] == "g":
                edges = verify_yes(src, node, marks)
                feasible += 1
                triangle_multisets.add(triangle_multiset(edges))
            else:
                dom = build_root_domain(src, marks)
                verify_no(src, node, dom)
                infeasible += 1

        if feasible + infeasible != RULER_COUNT:
            raise VerificationError("total verified rows do not match expected line count")

        print(f"feasible: {feasible}")
        print(f"infeasible: {infeasible}")
        print(f"distinct triangle-count multisets among feasible rows: {len(triangle_multisets)}")
        return 0

    except VerificationError as exc:
        print(f"MISMATCH: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
