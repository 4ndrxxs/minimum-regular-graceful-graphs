"""Compress strings of pair splits that remove exactly the nonmaximal edges of a weight."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path


def root_groups(marks):
    groups = [[] for _ in range(180)]
    for i, j in combinations(range(24), 2):
        groups[marks[j] - marks[i] - 1].append((i, j))
    return groups


def contract(node, groups, stats):
    tag = node[0]
    if tag != "b":
        stats[tag] += 1
        return node
    _, d, i, j, left, right = node
    if left[0] == "w":
        h = left[1]
        narrowed = []
        discarded = set()
        total = 0
        for gap, candidates in enumerate(groups):
            peak = max(h[u] + h[v] for u, v in candidates)
            total += peak
            best = []
            for u, v in candidates:
                if h[u] + h[v] == peak:
                    best.append((u, v))
                else:
                    discarded.add((gap, u, v))
            narrowed.append(best)
        if total == 15 * sum(h) and discarded:
            child = node
            remaining = discarded.copy()
            while child[0] == "b" and child[4] == ["w", h] and tuple(child[1:4]) in remaining:
                remaining.remove(tuple(child[1:4]))
                child = child[5]
            if not remaining:
                stats["f"] += 1
                return ["f", h, contract(child, narrowed, stats)]
    take = groups.copy()
    take[d] = [(i,j)]
    remove = groups.copy()
    remove[d] = [p for p in groups[d] if p != (i,j)]
    stats["b"] += 1
    return ["b", d, i, j, contract(left, take, stats), contract(right, remove, stats)]
