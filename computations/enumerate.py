"""Run all endpoint prefixes and retain one independently repeatable result per shard."""

import argparse
import concurrent.futures
import itertools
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
    args = p.parse_args()
    n, m = args.vertices, args.length

    def job(digits):
        prefix = "".join(digits)
        run = subprocess.run([args.binary, str(n), str(m), str(2**64 - 1), prefix],
                             check=True, capture_output=True, text=True)
        data = dict(token.split("=", 1) for token in run.stdout.split())
        assert data["complete"] == "1" and data["prefix"] == prefix
        return prefix, int(data["nodes"]), int(data["leaves"])

    done = set()
    nodes = leaves = 0
    if args.file.exists():
        for line in args.file.read_text().splitlines():
            code, visits, survivor = line.split()
            done.add(code)
            nodes += int(visits)
            leaves += int(survivor)
    start = time.monotonic()
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool, args.file.open("a", buffering=1) as out:
        tasks = [pool.submit(job, ds) for ds in itertools.product("0123", repeat=args.depth)
                 if "".join(ds) not in done]
        for fut in concurrent.futures.as_completed(tasks):
            code, visits, survivor = fut.result()
            print(code, visits, survivor, file=out)
            nodes += visits
            leaves += survivor
    print(f"v={n} length={m} shards={4**args.depth} node_visits={nodes} leaves={leaves} seconds={time.monotonic()-start:.3f}")


if __name__ == "__main__":
    main()
