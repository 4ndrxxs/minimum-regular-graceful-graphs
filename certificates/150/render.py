"""Render the numerical search records as Lean declarations."""

from dataclasses import dataclass
import struct


OPTIONS = [
    "set_option Elab.async false",
    "set_option maxRecDepth 30000",
    "set_option maxHeartbeats 40000000",
    "",
]


def write_source(path, lines):
    path.write_bytes(("\n".join(lines) + "\n").encode("utf-8"))


@dataclass
class Checkpoint:
    name: str
    refs: list
    words: list
    lines: list


def checkpoints(raw, stem, method, limit=45):
    """Cut a preorder trace into small proofs and record all cross-references."""
    row_size = 132
    if not raw or len(raw) % row_size:
        raise ValueError("Incomplete C++ search record")
    instructions, states, children = [], [], []
    for offset in range(0, len(raw), row_size):
        parent, distance, count = struct.unpack_from("<III", raw, offset)
        fields = [
            int.from_bytes(raw[offset + 12 + 24*i:offset + 36 + 24*i], "little")
            for i in range(5)
        ]
        yes, reflection, gaps, allowed, lower_endpoints = fields
        node = len(children)
        if node:
            if parent >= node:
                raise ValueError("Invalid parent in the proposed tree")
            children[parent].append(node)
        children.append([])
        states.append((yes, reflection, gaps, allowed, count))
        instructions.append(distance + (lower_endpoints << 8))

    boundaries = {0}
    sizes = [0] * len(instructions)
    for node in reversed(range(len(sizes))):
        largest_first = sorted(children[node], key=sizes.__getitem__, reverse=True)
        total = 1 + sum(sizes[child] for child in largest_first)
        for child in largest_first:
            if total <= limit or sizes[child] <= 1:
                break
            boundaries.add(child)
            total -= sizes[child] - 1
        sizes[node] = total

    records = []
    for root in sorted(boundaries, reverse=True):
        words, refs = [], []

        def visit(node):
            if node != root and node in boundaries:
                words.append(151 + (len(refs) << 8))
                refs.append(f"{stem}{node}")
                return
            words.append(instructions[node])
            for child in children[node]:
                visit(child)

        visit(root)
        if len(words) != sizes[root]:
            raise ValueError("Inconsistent checkpoint length")
        yes, reflection, gaps, allowed, count = states[root]
        state = "⟨" + ", ".join(map(hex, (yes, reflection, gaps, allowed))) + f", {count}⟩"
        name = f"{stem}{root}"
        lines = [
            f"private def {name} : ClosedState 20 150 15 :=",
            f"  {method} {state}",
            "    #[" + ", ".join(refs) + "]",
            "    #[" + ", ".join(map(hex, words)) + "]",
            f"    22 {len(words)} (by decide +kernel)",
            "",
        ]
        records.append(Checkpoint(name, refs, words, lines))
    return records, len(instructions)


def write_parts(records, directory, prefix, namespace, imported, limit):
    """Group checkpoints in dependency order, importing just the preceding parts they use."""
    groups, batch, used = [], [], 0
    for record in records:
        size = len(record.words)
        if batch and used + size > limit:
            groups.append(batch)
            batch, used = [], 0
        batch.append(record)
        used += size
    if batch:
        groups.append(batch)
    owner = {r.name: i for i, group in enumerate(groups) for r in group}
    modules = [f"{prefix}P{i:04}" for i in range(len(groups))]
    for i, group in enumerate(groups):
        dependencies = sorted({owner[ref] for r in group for ref in r.refs if owner[ref] != i})
        if any(j >= i for j in dependencies):
            raise ValueError("Forward checkpoint reference")
        lines = [
            f"import {imported}", *[f"import rounds.{modules[j]}" for j in dependencies],
            "", f"namespace {namespace}", *OPTIONS,
        ]
        for record in group:
            lines.extend([record.lines[0].removeprefix("private "), *record.lines[1:]])
        lines.append(f"end {namespace}")
        write_source(directory / (modules[i] + ".lean"), lines)
    return modules[-1]


def batches(rows, node_limit):
    group, nodes = [], 0
    for row in rows:
        if group and (nodes + row.nodes > node_limit or len(group) >= 36):
            yield group
            group, nodes = [], 0
        group.append(row)
        nodes += row.nodes
    if group:
        yield group


def write_group(directory, name, rows, settings, propose):
    namespace = f"Graceful15.FormalSearch.BitTree.{name}"
    imported = "ScalarChunk" if settings.scalar else "ChunkTape"
    method = "certifyScalar" if settings.scalar else "certifyChunk"
    lines, module_roots, keys = [], [], []
    nodes = 0
    for row in rows:
        records, actual = checkpoints(propose(row, settings.scalar), f"c{row.code}_", method)
        if actual > row.nodes or (not settings.scalar and actual != row.nodes):
            raise ValueError("Scalar and plain proposal counts are inconsistent")
        nodes += actual
        if actual > settings.module_limit:
            module_roots.append(write_parts(
                records, directory, f"{name}Q{row.code}", namespace, imported, settings.module_limit
            ))
        else:
            for record in records:
                lines.extend(record.lines)
        code, mirrored = row.code, row.mirrored
        lines.extend([
            f"private def p{code} : ProvedPrefix 20 150 15 6 :=",
            f"  ⟨⟨{code}, by decide⟩, fun s => closedPrefix c{code}_0 (by decide +kernel) s⟩",
            "",
        ])
        keys.append(code)
        if mirrored != code:
            lines.extend([
                f"private def p{mirrored} : ProvedPrefix 20 150 15 6 :=",
                f"  p{code}.reflected ⟨{mirrored}, by decide⟩ (by decide +kernel)",
                "",
            ])
            keys.append(mirrored)
    mask = sum(1 << key for key in keys)
    lines.extend([
        "def cover : PrefixCover 20 150 15 6 :=",
        "  PrefixCover.ofList [" + ", ".join(f"p{key}" for key in keys) + "]",
        f"    {hex(mask)} (by decide +kernel)", "", f"end {namespace}",
    ])
    header = [
        f"import {imported}", "import Cover", *[f"import rounds.{mod}" for mod in module_roots],
        "", f"namespace {namespace}", *OPTIONS,
    ]
    write_source(directory / (name + ".lean"), header + lines)
    return keys, nodes


def write_aggregate(directory, name, groups, previous, total):
    lines = [f"import rounds.{group}" for group in groups]
    if previous:
        lines.append(f"import rounds.{previous}")
    namespace = f"Graceful15.FormalSearch.BitTree.{name}"
    parent = f"{previous}.total" if previous else "initialCover"
    lines.extend([
        "", f"namespace {namespace}", *OPTIONS, "def total : PrefixCover 20 150 15 6 :=",
        f"  let c := {parent}",
    ])
    lines.extend(f"  let c := c.union {group}.cover" for group in groups)
    lines.extend([
        "  c", "", f"theorem counted : coverageCount total = {total} := by",
        "  rw [coverageCount_eq]", "  decide +kernel", "",
        "theorem excludes (code : Fin 4096) (h : total.mask.testBit code.val = true)",
        "    (s : Realization 20 150 15) : ¬ Fits s (prefixPins 150 6 code.val) :=",
        "  total.excludes code h s", "", "#print axioms counted", "#print axioms excludes",
        "", f"end {namespace}",
    ])
    write_source(directory / (name + ".lean"), lines)
