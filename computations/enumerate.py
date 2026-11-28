"""Run all endpoint prefixes and retain one independently repeatable result per shard."""

import argparse
import concurrent.futures
import itertools
import hashlib
import json
import shutil
import subprocess
import time
from pathlib import Path


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("binary")
    p.add_argument("vertices", type=int)
    p.add_argument("length", type=int)
    p.add_argument("file", type=Path)
    p.add_argument("--depth", type=int, default=6)
    p.add_argument("--jobs", type=int, default=8)
    p.add_argument("--degree", type=int, default=15)
    args = p.parse_args()
    n, m = args.vertices, args.length

    if not 2 <= n <= 32 or not 2 <= m < 256 or not 0 <= args.degree < n:
        p.error("invalid graph order, length or degree")
    if args.jobs < 1 or not 0 <= args.depth <= (m + 1) // 2:
        p.error("invalid worker count or prefix depth")
    executable = shutil.which(args.binary)
    if executable is None:
        p.error(f"executable not found: {args.binary}")

    def job(prefix):
        run = subprocess.run([executable, str(n), str(m), str(2**64 - 1), prefix, str(args.degree)],
                             check=True, capture_output=True, text=True)
        data = dict(token.split("=", 1) for token in run.stdout.split())
        if data["complete"] != "1" or data["prefix"] != prefix or int(data["v"]) != n or int(data["length"]) != m:
            raise ValueError(f"Incomplete search at {prefix}")
        return prefix, int(data["nodes"]), int(data["leaves"])

    saved = {}
    if args.file.exists():
        for line in args.file.read_text().splitlines():
            values = line.split()
            code, visits, survivor = ([""] + values) if args.depth == 0 else values
            counts = int(visits), int(survivor)
            if (len(code) != args.depth or any(c not in "0123" for c in code)
                    or code in saved or counts[0] <= 0 or not 0 <= counts[1] <= counts[0]):
                raise ValueError(f"Invalid saved prefix {code!r}")
            saved[code] = counts
    specification = {
        "vertices": n, "length": m, "degree": args.degree, "depth": args.depth,
        "binarySha256": hashlib.sha256(Path(executable).read_bytes()).hexdigest(),
    }
    info = args.file.with_name(args.file.name + ".run.json")
    if info.exists() and json.loads(info.read_text()) != specification:
        raise ValueError("The saved run uses a different graph, prefix depth or executable")
    replay_older_rows = bool(saved) and not info.exists()
    if not replay_older_rows:
        info.write_text(json.dumps(specification, indent=2) + "\n")
    start = time.monotonic()
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool, args.file.open("a", buffering=1) as out:
        codes = ("".join(ds) for ds in itertools.product("0123", repeat=args.depth))
        tasks = [pool.submit(job, code) for code in codes if replay_older_rows or code not in saved]
        for fut in concurrent.futures.as_completed(tasks):
            code, visits, survivor = fut.result()
            if code in saved:
                if saved[code] != (visits, survivor):
                    raise ValueError(f"Fresh search disagrees with the saved row for {code}")
            else:
                print(code, visits, survivor, file=out)
                saved[code] = visits, survivor
    if len(saved) != 4**args.depth:
        raise ValueError("Incomplete prefix set")
    if replay_older_rows:
        info.write_text(json.dumps(specification, indent=2) + "\n")
    nodes = sum(x[0] for x in saved.values())
    leaves = sum(x[1] for x in saved.values())
    print(f"v={n} length={m} shards={4**args.depth} node_visits={nodes} leaves={leaves} seconds={time.monotonic()-start:.3f}")


if __name__ == "__main__":
    main()
