"""Reconstruct the graph from the paper's rank table and check the edge list."""

from collections import Counter
from itertools import combinations
import json
from pathlib import Path


MARKS = (0, 1, 2, 3, 4, 57, 60, 63, 66, 69, 126, 129,
         134, 139, 144, 149, 154, 159, 164, 169, 174, 176, 178, 180)
EXCEPTIONS = {
    2: (2, 4, 12, 56, 68, 117, 125, 126, 172, 175, 177),
    3: (6, 35, 57, 65, 176),
    4: (30, 60, 63),
    5: (20,),
    6: (3,),
    7: (15,),
    8: (10,),
}


def reconstruct():
    marks = set(MARKS)
    ranks = {d: rank for rank, distances in EXCEPTIONS.items() for d in distances}
    edges = []
    for d in range(1, 181):
        candidates = [a for a in MARKS if a + d in marks]
        a = candidates[ranks.get(d, 1) - 1]
        edges.append((a, a + d))
    return edges


def verify():
    data_path = Path(__file__).resolve().parents[1] / "data" / "degree-15.json"
    data = json.loads(data_path.read_text(encoding="utf8"))
    table = reconstruct()
    if data["marks"] != list(MARKS) or data["edges"] != [list(e) for e in table]:
        raise ValueError("The rank rule and the stored graph disagree")
    if len(set(MARKS)) != 24 or any(v < 0 or v > 180 for v in MARKS):
        raise ValueError("Invalid vertex labeling")
    neighbors = {v: set() for v in MARKS}
    for a, b in table:
        if a >= b or b in neighbors[a]:
            raise ValueError(f"Invalid or repeated edge {a, b}")
        neighbors[a].add(b)
        neighbors[b].add(a)
    actual = [(a, b) for a, b in combinations(MARKS, 2) if b in neighbors[a]]
    differences = Counter(b - a for a, b in actual)
    if differences != Counter(range(1, 181)):
        raise ValueError("The edge differences are not exactly 1 through 180")
    degrees = [len(neighbors[v]) for v in MARKS]
    if degrees != [15] * 24:
        raise ValueError(f"Unexpected degree sequence {degrees}")
    print(f"{len(MARKS)} vertices, {len(actual)} distinct edges, all degrees 15")
    print("Each integer difference from 1 through 180 occurs exactly once.")


if __name__ == "__main__":
    verify()
