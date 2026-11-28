#!/usr/bin/env python3
"""Independent audit of a proposed 15-regular graceful graph."""

from collections import Counter

LABELS = [0, 1, 2, 3, 4, 57, 60, 63, 66, 69, 126, 129, 134, 139, 144, 149,
          154, 159, 164, 169, 174, 176, 178, 180]

LOWER = [0, 1, 66, 174, 129, 63, 169, 126, 57, 164, 169, 164, 126, 164, 159,
         164, 159, 126, 159, 149, 159, 154, 126, 154, 129, 154, 149, 126,
         149, 144, 149, 144, 126, 144, 139, 144, 139, 126, 139, 129, 139,
         134, 126, 134, 129, 134, 129, 126, 129, 126, 129, 126, 4, 3, 2, 4,
         69, 2, 1, 69, 2, 1, 66, 2, 69, 0, 2, 66, 0, 69, 63, 57, 66, 60, 69,
         63, 57, 66, 60, 69, 63, 57, 66, 60, 69, 63, 57, 66, 60, 69, 63, 57,
         66, 60, 69, 63, 57, 66, 60, 69, 63, 57, 66, 60, 69, 63, 57, 66, 60,
         66, 63, 57, 63, 60, 63, 60, 63, 60, 57, 60, 57, 4, 3, 2, 4, 3, 2, 1,
         0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3,
         2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 4, 1, 0,
         3, 4, 3, 0, 1, 0]

D = 15
N_EDGES_EXPECTED = 180  # = |V| * D / 2 = 24 * 15 / 2
MAX_D = 180


def main():
    errors = []

    # --- 1. Vertex labels form an injection (no duplicate vertex labels) ---
    label_set = set(LABELS)
    if len(label_set) != len(LABELS):
        dupes = [v for v, c in Counter(LABELS).items() if c > 1]
        errors.append(f"Vertex labels are NOT injective: duplicates {dupes}")
    n_vertices = len(LABELS)
    if n_vertices != 24 or any(not 0 <= v <= MAX_D for v in LABELS):
        errors.append("Expected 24 vertex labels in the range 0 through 180")

    # --- 2. Lengths sanity ---
    if len(LOWER) != MAX_D:
        errors.append(f"LOWER has length {len(LOWER)}, expected {MAX_D}")

    # --- 3. Build edges from the rule: for d=1..180, edge = (lower[d-1], lower[d-1]+d) ---
    edges = []  # list of (lo, hi, d) in construction order
    for i, d in enumerate(range(1, MAX_D + 1)):
        if i >= len(LOWER):
            break
        lo = LOWER[i]
        hi = lo + d
        edges.append((lo, hi, d))

    # --- 4. Both endpoints of every edge must be in the claimed vertex set ---
    bad_endpoints = []
    for lo, hi, d in edges:
        if lo not in label_set:
            bad_endpoints.append((d, lo))
        if hi not in label_set:
            bad_endpoints.append((d, hi))
    if bad_endpoints:
        errors.append(f"Edges reference vertices outside the label set: {bad_endpoints}")

    # --- 5. Simplicity: no self-loops, no repeated unordered edges ---
    self_loops = [(lo, hi, d) for lo, hi, d in edges if lo == hi]
    if self_loops:
        errors.append(f"Self-loops found: {self_loops}")

    unordered_edges = [tuple(sorted((lo, hi))) for lo, hi, d in edges]
    edge_counter = Counter(unordered_edges)
    multi = {e: c for e, c in edge_counter.items() if c > 1}
    if multi:
        errors.append(f"Repeated (multi-)edges found: {multi}")

    distinct_edge_count = len(edge_counter)
    if distinct_edge_count != N_EDGES_EXPECTED:
        errors.append(
            f"Distinct edge count = {distinct_edge_count}, expected {N_EDGES_EXPECTED}"
        )
    if len(unordered_edges) != len(edges):
        errors.append("Internal inconsistency building edge list")

    # --- 6. Degree sequence: every claimed vertex has degree exactly D ---
    degree = Counter()
    for lo, hi in unordered_edges:
        degree[lo] += 1
        degree[hi] += 1

    for v in LABELS:
        deg_v = degree.get(v, 0)
        if deg_v != D:
            errors.append(f"Vertex {v} has degree {deg_v}, expected {D}")

    extra_vertices = set(degree.keys()) - label_set
    if extra_vertices:
        errors.append(f"Edges touch vertices not in claimed label set: {sorted(extra_vertices)}")

    # --- 7. Graceful condition: edge |label differences| multiset = {1,...,180}, each once ---
    diffs = Counter(abs(hi - lo) for lo, hi in unordered_edges)
    expected_diffs = Counter(range(1, MAX_D + 1))
    if diffs != expected_diffs:
        missing = expected_diffs - diffs
        extra = diffs - expected_diffs
        if missing:
            errors.append(f"Missing required edge-differences: {sorted(missing.elements())}")
        if extra:
            errors.append(f"Unexpected/duplicate edge-differences: {sorted(extra.elements())}")

    # --- 8. Also cross-check against the "d" actually used to build each edge ---
    # Each construction step i used value d=i+1 as the intended difference;
    # verify it actually equals hi-lo for that step (sanity on the rule itself).
    mismatched_d = [(d, lo, hi) for lo, hi, d in edges if (hi - lo) != d]
    if mismatched_d:
        errors.append(f"Edge differences do not match intended d: {mismatched_d}")

    # --- Report ---
    print(f"Vertices claimed: {n_vertices}")
    print(f"Edges constructed: {len(edges)}; distinct unordered edges: {distinct_edge_count}")
    print("Degree sequence:", {v: degree.get(v, 0) for v in LABELS})
    print("Edge-difference multiset OK:", diffs == expected_diffs)
    print()
    if errors:
        print(f"FOUND {len(errors)} ERROR(S):")
        for e in errors:
            print(" -", e)
        raise SystemExit(1)
    else:
        print("NO ERRORS DETECTED: labeling is simple, 15-regular, and graceful on "
              f"{n_vertices} vertices with {distinct_edge_count} edges.")


if __name__ == "__main__":
    main()
