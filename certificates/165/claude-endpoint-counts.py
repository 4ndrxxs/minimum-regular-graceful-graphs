import itertools
import json
from collections import Counter

N_VERTICES = 22
DEGREE = 15

LOW_FULL = list(range(0, 7))       # [0, 6]
HIGH_FULL = list(range(159, 166))  # [159, 165]

LOW_CANDIDATES = list(range(1, 7))        # 1..6
HIGH_CANDIDATES = list(range(159, 165))   # 159..164

MANDATORY = (0, 165)

TARGET_RANGE = list(range(159, 166))  # 159..165 inclusive


def distinct_positive_differences(values):
    diffs = set()
    for a, b in itertools.combinations(values, 2):
        d = abs(a - b)
        if d > 0:
            diffs.add(d)
    return diffs


def max_edges_between(s, n, deg):
    # Max edges between a set of size s and its complement of size n-s,
    # bounded by the regular degree on each side and by simple-graph capacity.
    return min(deg * s, deg * (n - s), s * (n - s))


def test_A_fails(S):
    diffs_in_target = set()
    for a, b in itertools.combinations(S, 2):
        d = abs(a - b)
        if 159 <= d <= 165:
            diffs_in_target.add(d)
    for v in TARGET_RANGE:
        if v not in diffs_in_target:
            return True
    return False


def test_B_fails(S, full_D_count):
    s = len(S)
    degree_sum = DEGREE * s
    max_edges = max_edges_between(s, N_VERTICES, DEGREE)
    threshold = 2 * full_D_count + max_edges
    return degree_sum > threshold


def main():
    full_universe = sorted(set(LOW_FULL) | set(HIGH_FULL))
    full_diff_set = distinct_positive_differences(full_universe)
    full_D_count = len(full_diff_set)

    candidates = LOW_CANDIDATES + HIGH_CANDIDATES
    if len(candidates) != 12:
        raise RuntimeError("Expected exactly 12 candidate labels")

    counts = Counter()
    total_choices = 0

    equivalence_records = []

    for r in range(0, len(candidates) + 1):
        for subset in itertools.combinations(candidates, r):
            S = set(MANDATORY)
            S.update(subset)

            a_fail = test_A_fails(S)
            b_fail = test_B_fails(S, full_D_count)

            total_choices += 1
            if a_fail:
                counts["A"] += 1
            if b_fail:
                counts["B"] += 1
            if a_fail and b_fail:
                counts["both"] += 1
            if a_fail or b_fail:
                counts["union"] += 1
            if (not a_fail) and (not b_fail):
                counts["neither"] += 1

            s_size = len(S)
            expected_b = s_size >= 11
            if b_fail != expected_b:
                raise RuntimeError(
                    "Test B equivalence to |S|>=11 broken for S of size "
                    + str(s_size)
                    + ": b_fail="
                    + str(b_fail)
                    + " expected="
                    + str(expected_b)
                )
            equivalence_records.append((s_size, b_fail, expected_b))

    expected_total = 2 ** len(candidates)
    if total_choices != expected_total:
        raise RuntimeError(
            "Expected "
            + str(expected_total)
            + " choices, got "
            + str(total_choices)
        )

    # Final explicit re-verification pass of the B <-> |S|>=11 equivalence,
    # independent of the main loop's bookkeeping.
    mismatch_count = 0
    for s_size, b_fail, expected_b in equivalence_records:
        if b_fail != expected_b:
            mismatch_count += 1
    if mismatch_count != 0:
        raise RuntimeError(
            "Equivalence verification failed for "
            + str(mismatch_count)
            + " recorded choices"
        )

    result = {
        "A": counts["A"],
        "B": counts["B"],
        "both": counts["both"],
        "union": counts["union"],
        "neither": counts["neither"],
    }

    print(json.dumps(result))


if __name__ == "__main__":
    main()
