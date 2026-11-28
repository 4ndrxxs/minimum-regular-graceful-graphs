#!/usr/bin/env python3
"""Verify a graceful-labeling certificate for a claimed 17-regular graph on 26 vertices."""

import sys
import json
from pathlib import Path

LABELS = [0, 1, 2, 3, 7, 8, 9, 15, 23, 31, 48, 65, 82, 99, 116, 133, 150,
          167, 184, 193, 202, 205, 211, 216, 220, 221]

MAX_D = 221
EXPECTED_V = 26
EXPECTED_DEG = 17
EXPECTED_E = EXPECTED_V * EXPECTED_DEG // 2  # 221

RANK_EXCEPTIONS = {
    '2': [28, 201, 211, 214],
    '3': [2, 5, 6, 15, 23, 190, 193, 202, 213],
    '4': [7],
    '5': [1, 85],
    '6': [68],
}


def fail(msg, errors):
    errors.append(msg)


def build_rank_map(errors):
    d_to_rank = {}
    for rank_str, dlist in RANK_EXCEPTIONS.items():
        rank = int(rank_str)
        for d in dlist:
            if not 1 <= d <= MAX_D or rank < 2:
                fail("invalid exception with rank %d at distance %d" % (rank, d), errors)
            if d in d_to_rank:
                fail("conflicting rank exception for d=%d" % d, errors)
            d_to_rank[d] = rank
    return d_to_rank


def reconstruct_graph(errors):
    if len(LABELS) != EXPECTED_V:
        fail("label list does not have %d entries" % EXPECTED_V, errors)
    label_set = set(LABELS)
    if len(label_set) != len(LABELS):
        fail("duplicate vertex labels detected in LABELS", errors)
    if any(v < 0 or v > MAX_D for v in label_set):
        fail("vertex label outside the allowed interval", errors)

    d_to_rank = build_rank_map(errors)
    sorted_labels = sorted(LABELS)

    edges_by_d = {}
    for d in range(1, MAX_D + 1):
        candidates = [a for a in sorted_labels if (a + d) in label_set]
        if len(candidates) == 0:
            fail("no candidate pair found for difference d=%d" % d, errors)
            continue
        rank = d_to_rank.get(d, 1)
        if rank < 1 or rank > len(candidates):
            fail("rank %d out of range (1..%d) for d=%d" % (rank, len(candidates), d), errors)
            continue
        a = candidates[rank - 1]
        b = a + d
        if a == b:
            fail("self-loop produced at d=%d" % d, errors)
            continue
        edge = (a, b) if a < b else (b, a)
        edges_by_d[d] = edge

    edge_list = list(edges_by_d.values())
    edge_set = set(edge_list)
    if len(edge_set) != len(edge_list):
        fail("duplicate edges produced across different differences", errors)

    return label_set, edge_set


def compute_report(label_set, edge_set, errors):
    if len(label_set) != EXPECTED_V:
        fail("vertex count is not %d" % EXPECTED_V, errors)

    if len(edge_set) != EXPECTED_E:
        fail("edge count %d does not match expected %d" % (len(edge_set), EXPECTED_E), errors)

    degree = {v: 0 for v in label_set}
    for a, b in edge_set:
        if a not in label_set or b not in label_set:
            fail("edge (%d, %d) references a vertex outside the label set" % (a, b), errors)
            continue
        degree[a] += 1
        degree[b] += 1

    deg_multiset = sorted(degree.values())
    for v, dgr in degree.items():
        if dgr != EXPECTED_DEG:
            fail("vertex %d has degree %d, expected %d" % (v, dgr, EXPECTED_DEG), errors)

    lengths = set(abs(b - a) for a, b in edge_set)
    if len(lengths) != len(edge_set):
        fail("edge lengths are not all distinct (graceful property violated)", errors)
    if lengths and (min(lengths) < 1 or max(lengths) > MAX_D):
        fail("an edge length falls outside the allowed range 1..%d" % MAX_D, errors)

    return deg_multiset, lengths


def check_file(path, label_set, edge_set, errors):
    try:
        with open(path, "r", encoding="utf-8") as f:
            data = json.load(f)
    except Exception as e:
        fail("could not read/parse JSON file: %s" % e, errors)
        return

    if not isinstance(data, dict):
        fail("JSON root is not an object", errors)
        return
    if "edges" not in data or "marks" not in data:
        fail("JSON file missing required keys 'edges' and/or 'marks'", errors)
        return

    marks = data["marks"]
    if not isinstance(marks, list):
        fail("'marks' is not a list", errors)
    else:
        if not all(isinstance(m, int) and not isinstance(m, bool) for m in marks):
            fail("'marks' contains non-integer entries", errors)
        else:
            if len(marks) != EXPECTED_V:
                fail("'marks' does not have %d entries" % EXPECTED_V, errors)
            if len(set(marks)) != len(marks):
                fail("'marks' contains duplicate labels", errors)
            if set(marks) != label_set:
                fail("'marks' does not match the independently reconstructed label set", errors)

    file_edges = data["edges"]
    if not isinstance(file_edges, list):
        fail("'edges' is not a list", errors)
        return

    seen_pairs = set()
    malformed = 0
    for item in file_edges:
        if (not isinstance(item, (list, tuple))) or len(item) != 2:
            malformed += 1
            continue
        u, v = item
        if (not isinstance(u, int)) or (not isinstance(v, int)) or isinstance(u, bool) or isinstance(v, bool):
            malformed += 1
            continue
        if u == v:
            malformed += 1
            continue
        if u not in label_set or v not in label_set:
            malformed += 1
            continue
        pair = (u, v) if u < v else (v, u)
        if pair in seen_pairs:
            fail("duplicate edge (%d, %d) in file" % (u, v), errors)
            continue
        seen_pairs.add(pair)

    if malformed > 0:
        fail("%d malformed edge entries found in file" % malformed, errors)

    extra = seen_pairs - edge_set
    missing = edge_set - seen_pairs
    if extra:
        fail("file contains %d extra edge(s) not present in reconstructed graph" % len(extra), errors)
    if missing:
        fail("file is missing %d edge(s) present in reconstructed graph" % len(missing), errors)


def main():
    errors = []

    label_set, edge_set = reconstruct_graph(errors)
    deg_multiset, lengths = compute_report(label_set, edge_set, errors)

    print("Vertex count: %d" % len(label_set))
    print("Edge count: %d" % len(edge_set))
    print("Sorted degree multiset: %s" % deg_multiset)
    print("Distinct edge lengths: %d" % len(lengths))

    path = sys.argv[1] if len(sys.argv) > 1 else Path(__file__).resolve().parents[1] / "data" / "degree-17.json"
    check_file(path, label_set, edge_set, errors)

    if errors:
        print("\nFAILED with the following issues:")
        for e in errors:
            print(" - %s" % e)
        sys.exit(1)
    else:
        print("\nAll checks passed.")
        sys.exit(0)


if __name__ == "__main__":
    main()
