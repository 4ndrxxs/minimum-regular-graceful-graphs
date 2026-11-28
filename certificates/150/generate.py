"""Regenerate all 4,149 Lean sources for the 20-vertex, 150-edge certificate."""

import argparse
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile
import time

from render import batches, write_aggregate, write_group


@dataclass(frozen=True)
class Prefix:
    code: int
    digits: str
    mirrored: int
    nodes: int


@dataclass(frozen=True)
class Stage:
    name: str
    minimum: int
    maximum: int
    group: int
    module_limit: int
    scalar: int
    files: int
    source_bytes: int
    source_tree_sha256: str


def initial_rejection(code):
    """Evaluate the same cheap, bounded tree as the initial Lean prefix table."""
    length = 150
    allowed = (1 << (length + 1)) - 1
    yes = reflected = 0
    gaps = 1

    def add(known, reverse, lengths, position):
        return (known | (1 << position), reverse | (1 << (length - position)),
                lengths | (known >> position) | (reverse >> (length - position)))

    for position in (0, length):
        yes, reflected, gaps = add(yes, reflected, gaps, position)
    for bit in range(12):
        offset = bit // 2 + 1
        position = length - offset if bit % 2 else offset
        if code & (1 << bit):
            yes, reflected, gaps = add(yes, reflected, gaps, position)
        else:
            allowed &= ~(1 << position)

    def descend(known, reverse, lengths, domain, depth):
        if any((domain & (domain >> d)) == 0 for d in range(149, 113, -1)):
            return True
        remaining = 20 - known.bit_count()
        if remaining < 0 or 150 - (lengths >> 1).bit_count() > 15 * remaining:
            return True
        if depth == 20:
            return False
        offset = 7 + depth // 2
        position = length - offset if depth % 2 else offset
        return (descend(*add(known, reverse, lengths, position), domain, depth + 1)
                and descend(known, reverse, lengths, domain & ~(1 << position), depth + 1))

    return descend(yes, reflected, gaps, allowed, 0)


def encode(digits):
    return sum(int(digit) << (2*index) for index, digit in enumerate(digits))


def run_search(binary, scratch, digits, limit, scalar, metadata):
    record = scratch / "trace.meta"
    args = [binary, digits, str(limit), str(scalar), record if metadata else "-"]
    result = subprocess.run(args, check=True, capture_output=True, text=True)
    return record.read_bytes() if metadata else int(result.stdout.strip())


def census(binary, scratch, initial):
    rows = []
    swap = str.maketrans("12", "21")
    for code in range(4096):
        if code in initial:
            continue
        digits = "".join(str((code >> (2*i)) & 3) for i in range(6))
        reverse = digits.translate(swap)
        if digits <= reverse:
            nodes = run_search(binary, scratch, digits, 2_000_000, 0, False)
            rows.append(Prefix(code, digits, encode(reverse), nodes))
    rows.sort(key=lambda row: (row.nodes, row.code))
    return rows


def fingerprint(directory, name):
    digest = sha256()
    files, size = 0, 0
    for path in sorted(directory.glob(name + "*.lean"), key=lambda p: p.name):
        data = path.read_bytes()
        digest.update(("rounds/" + path.name).encode("utf-8") + b"\0" + sha256(data).digest())
        files += 1
        size += len(data)
    return files, size, digest.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="directory for the new rounds/ source tree")
    parser.add_argument("--compiler", default="g++", help="GNU C++ compiler (default: g++)")
    parser.add_argument("--report", type=Path, help="write a JSON verification receipt")
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    destination = output / "rounds"
    if destination.exists():
        raise SystemExit(f"The output already contains {destination}. Choose a fresh output directory.")
    if args.report and args.report.resolve().is_relative_to(destination):
        raise SystemExit("Choose a verification report path outside the generated source tree.")
    stages = [Stage(**entry) for entry in json.loads((here / "cohorts.json").read_text())]
    report = {"edgeCount": 150, "cohorts": []}
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix=".graceful150-", dir=output) as temporary:
        scratch = Path(temporary)
        rounds = scratch / "rounds"
        rounds.mkdir()
        binary = scratch / "tracegen"
        subprocess.run([args.compiler, "-O3", "-std=c++20", here / "tracegen.cpp", "-o", binary],
                       check=True)
        initial = {code for code in range(4096) if initial_rejection(code)}
        rows = census(binary, scratch, initial)
        report["initialPrefixes"] = len(initial)
        report["canonicalResidualPrefixes"] = len(rows)
        report["plainNodes"] = sum(row.nodes for row in rows)
        if len(initial) != 2208 or len(rows) != 951 or report["plainNodes"] != 8327870:
            raise ValueError("The reconstructed initial table or plain census differs.")

        def propose(row, scalar):
            return run_search(binary, scratch, row.digits, row.nodes + 1, scalar, True)

        covered = set(initial)
        previous = None
        for stage in stages:
            started = time.monotonic()
            selected = [row for row in rows if stage.minimum <= row.nodes <= stage.maximum]
            groups = []
            proposed_nodes = 0
            for i, batch in enumerate(batches(selected, stage.group)):
                name = f"{stage.name}G{i:04}"
                keys, nodes = write_group(rounds, name, batch, stage, propose)
                if covered.intersection(keys):
                    raise ValueError("Overlapping generated prefix classes")
                covered.update(keys)
                proposed_nodes += nodes
                groups.append(name)
            write_aggregate(rounds, stage.name, groups, previous, len(covered))
            actual = fingerprint(rounds, stage.name)
            if actual != (stage.files, stage.source_bytes, stage.source_tree_sha256):
                raise ValueError(f"{stage.name} differs from its archived fingerprint: {actual}")
            previous = stage.name
            record = {
                "cohort": stage.name, "files": actual[0], "sourceBytes": actual[1],
                "sourceTreeSha256": actual[2], "searchNodes": proposed_nodes,
                "orientedPrefixes": len(covered), "seconds": round(time.monotonic()-started, 3),
            }
            report["cohorts"].append(record)
            print(f"{stage.name} verified {actual[0]} source files, SHA-256 {actual[2]}", flush=True)
        if len(covered) != 4096 or sum(x["files"] for x in report["cohorts"]) != 4149:
            raise ValueError("Incomplete output tree")
        rounds.rename(destination)
    report["seconds"] = round(time.monotonic()-start, 3)
    report["totalFiles"] = sum(x["files"] for x in report["cohorts"])
    report["totalSourceBytes"] = sum(x["sourceBytes"] for x in report["cohorts"])
    if args.report:
        args.report.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Verified {report['totalFiles']} Lean files in {report['seconds']:.1f} s", flush=True)


if __name__ == "__main__":
    main()
