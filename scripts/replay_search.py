"""Compile the local Lean sources for a search theorem and verify its axiom report."""

import argparse
from collections import deque
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
SOURCES = (ROOT / "FormalSearch", ROOT)
IMPORT = re.compile(r"^\s*(?:public\s+)?import\s+([\w.]+)\s*$", re.MULTILINE)
PROOF_HOLE = re.compile(r"\b(?:sorryAx|sorry|admit|native_decide|Lean\.ofReduceBool)\b")
PERMITTED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
TARGETS = {
    "CatalogueCounts": ("Graceful15.LabelSets.Enumeration.verified_lower_bounds",
                        "Graceful15.LabelSets.Enumeration.classification_from_published_upper",
                        "Graceful15.LabelSets.Enumeration.one_per_reflection_class"),
    "LabelClassification": ("Graceful15.LabelSets.Enumeration.exact_label_set_classification",),
    "NegativeComplete": ("Graceful15.FixedRuler.Generated.result_NegativeComplete",),
    "ExtremalGallery": ("Graceful15.Family.distinct_extremal_graphs",),
    "RulerCatalogue": tuple(f"Graceful15.FormalSearch.Catalogue.{name}" for name in
                            ("weight_excludes", "parity_excludes", "split_excludes")),
    "Calibrations": ("Graceful15.Calibrations.noRuler120", "Graceful15.Calibrations.noRuler135"),
    "MinimumAfter150": tuple(f"Graceful15.{name}" for name in (
        "minimum_of_165_exclusion", "at_least_165", "minimum_dichotomy",
        "minimum_of_published_mark_bound", "finite_graph_lower_bound")),
    "GraphLabeling": ("Graceful15.size_of_gracefulOn", "Graceful15.unordered_witness"),
    "Graph150": ("Graceful15.FormalSearch.size_150_excluded",),
    "Closed150": ("Graceful15.FormalSearch.BitTree.no_realization_20_150",),
}
for letter in "ABCDEFGH":
    namespace = f"Graceful15.FormalSearch.BitTree.Cohort{letter}"
    TARGETS[f"rounds.Cohort{letter}"] = (f"{namespace}.counted", f"{namespace}.excludes")


def digest(data):
    return sha256(data).hexdigest()


def audit_target(lean, env, target):
    names = TARGETS[target]
    program = f"import {target}\n" + "".join(f"#print axioms {name}\n" for name in names)
    run = subprocess.run([lean, "-j1", "--stdin"], cwd=ROOT, env=env, input=program,
                         capture_output=True, text=True, check=True)
    report = run.stdout + run.stderr
    for name in names:
        quoted = "'" + re.escape(name) + "'"
        if re.search(quoted + r" does not depend on any axioms", report):
            continue
        found = re.search(quoted + r" depends on axioms:\s*\[([^\]]*)\]", report)
        if not found:
            raise ValueError(f"Missing axiom report for {name}.\n{report}")
        used = {part.strip() for part in found[1].split(",") if part.strip()}
        if not used <= PERMITTED_AXIOMS:
            raise ValueError(f"Unexpected axioms in {name}: {sorted(used - PERMITTED_AXIOMS)}")
    print(report.strip(), flush=True)


def source_for(module):
    relative = Path(*module.split(".")).with_suffix(".lean")
    for directory in SOURCES:
        source = directory / relative
        if source.is_file():
            return directory, source
    raise FileNotFoundError(f"Missing {module}. Generate the certificate sources before replay.")


def dependencies(target):
    graph = {}
    locations = {}

    def visit(name):
        if name in graph:
            return
        directory, path = source_for(name)
        data = path.read_bytes()
        source = data.decode("utf-8")
        if PROOF_HOLE.search(source):
            raise ValueError(f"Unexpected proof placeholder or native conversion in {name}")
        local = sorted(x for x in set(IMPORT.findall(source))
                       if x.split(".")[0] not in {"Mathlib", "Lean", "Std", "Init"})
        graph[name] = local
        locations[name] = (directory, path, digest(data))
        for imported in local:
            visit(imported)

    visit(target)
    return graph, locations


def build(target, workers, output):
    graph, locations = dependencies(target)
    lake = shutil.which("lake")
    if not lake:
        raise RuntimeError("Lake must be on PATH. Use the pinned lean-toolchain in this repository.")
    helper = "import json,os,shutil;print(json.dumps([shutil.which('lean'),shutil.which('leanchecker'),os.environ['LEAN_PATH']]))"
    values = subprocess.check_output([lake, "env", sys.executable, "-c", helper], cwd=ROOT, text=True)
    lean, checker, package_path = json.loads(values)
    version = subprocess.check_output([lean, "--version"], cwd=ROOT, text=True).strip()
    print(version, flush=True)
    pins = digest((version + "\n").encode() + (ROOT / "lean-toolchain").read_bytes()
                  + (ROOT / "lake-manifest.json").read_bytes())
    output = output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=str(output) + os.pathsep + package_path, LEAN_NUM_THREADS="1")
    stamps = {}

    def compile_module(name, key):
        directory, source, source_hash = locations[name]
        base = output.joinpath(*name.split("."))
        base.parent.mkdir(exist_ok=True, parents=True)
        obj, record, log = (base.with_suffix(s) for s in (".olean", ".json", ".log"))
        if record.is_file() and obj.is_file():
            previous = json.loads(record.read_text(encoding="utf-8"))
            if key == previous.get("key") and digest(obj.read_bytes()) == previous.get("objectSha256"):
                return key
        cap = "2500" if name.startswith("rounds.") and len(name.split(".")[-1]) > 7 else "5000"
        before = time.monotonic()
        command = [lean, "-j1", "-M", cap, "--root=" + str(directory), "-o", str(obj), str(source)]
        with log.open("w", encoding="utf-8") as stream:
            result = subprocess.run(command, cwd=ROOT, env=env, stdout=stream, stderr=subprocess.STDOUT)
        detail = log.read_text(encoding="utf-8", errors="replace")
        if result.returncode != 0 or PROOF_HOLE.search(detail):
            raise RuntimeError(f"{name} failed.\n{detail[-3500:]}")
        record.write_text(json.dumps({"key": key, "sourceSha256": source_hash,
                                      "objectSha256": digest(obj.read_bytes()),
                                      "seconds": round(time.monotonic()-before, 3)}) + "\n",
                          encoding="utf-8")
        return key

    parents = {name: len(deps) for name, deps in graph.items()}
    children = {name: [] for name in graph}
    for name, deps in graph.items():
        for dep in deps:
            children[dep].append(name)
    ready = deque(sorted(name for name, count in parents.items() if count == 0))
    active = {}
    total = len(graph)
    start = time.monotonic()
    with ThreadPoolExecutor(max_workers=workers) as pool:
        while ready or active:
            while ready and len(active) < workers:
                name = ready.popleft()
                key = digest(("\n".join([pins, name, locations[name][2],
                                        *(stamps[d] for d in graph[name])])).encode())
                active[pool.submit(compile_module, name, key)] = name
            if not active:
                break
            done, _ = wait(active, return_when=FIRST_COMPLETED)
            for future in done:
                name = active.pop(future)
                stamps[name] = future.result()
                if len(stamps) % 100 == 0 or re.fullmatch(r"rounds\.Cohort[A-H]", name):
                    print(f"{len(stamps)}/{total} modules checked in {time.monotonic()-start:.0f}s ({name})",
                          flush=True)
                for child in children[name]:
                    parents[child] -= 1
                    if parents[child] == 0:
                        ready.append(child)
    if len(stamps) != total:
        raise RuntimeError("Unresolved local import dependencies")
    subprocess.run([checker, "-v", target], cwd=ROOT, env=env, check=True)
    audit_target(lean, env, target)
    print(f"Verified {target} and compiled its {total}-module local dependency closure.", flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--target", default="ExtremalGallery", choices=TARGETS,
                     help="Lean theorem module to check, including its local imports")
    cli.add_argument("--workers", type=int, default=2, help="Maximum number of independent Lean processes")
    cli.add_argument("--output", type=Path, default=ROOT / ".lake" / "search-replay")
    args = cli.parse_args()
    if args.workers < 1:
        cli.error("The number of workers must be positive")
    build(args.target, args.workers, args.output)
