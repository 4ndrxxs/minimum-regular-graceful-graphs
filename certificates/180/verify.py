"""Verify the choice of edges on every minimum 24-mark ruler of length 180."""
import argparse
import ast
from collections import Counter
import gzip
import hashlib
from itertools import accumulate
from pathlib import Path
import shutil
import tempfile
import urllib.request
import zipfile

import reviewer

HERE = Path(__file__).resolve().parent
SOURCE = "https://mathpuzzle.com/bigsparse.zip"
ARCHIVE_SHA256 = "0cbd890dc54460fba6a2ce1c87bf7af1608a5715d6e2536f41ac6e3d8592f5a6"
PROOF_SHA256 = "696507fa7a6324d568d8c69321fad1ce91f9519e3ff4e679b1bd3e280c139420"
ORIENTED_RULERS = 24_518  # The exhaustive count at n=180 in OEIS A103300.


def check_digest(path, expected):
    with path.open("rb") as stream:
        actual = hashlib.file_digest(stream, "sha256").hexdigest()
    if actual != expected:
        raise ValueError(f"Unexpected SHA-256 for {path.name}: {actual}")


def extract_rulers(archive):
    rulers = {}
    length = None
    with zipfile.ZipFile(archive) as bundle, bundle.open("bigsparse.txt") as stream:
        for line_number, raw in enumerate(stream, 1):
            text = raw.strip()
            if text.isdigit():
                length = int(text)
                if length > 180:
                    break
                continue
            if length != 180:
                continue
            gaps, repeats = ast.literal_eval(text.decode("ascii").replace("{", "[").replace("}", "]"))
            if len(gaps) != len(repeats) or any(type(n) is not int or n < 1 for n in gaps + repeats):
                raise ValueError(f"Invalid run lengths on line {line_number}")
            marks = (0, *accumulate(gap for gap, count in zip(gaps, repeats) for _ in range(count)))
            if len(marks) != 24 or marks[-1] != 180:
                raise ValueError(f"Invalid 24-mark ruler on line {line_number}")
            rulers[line_number] = marks
    reviewer.check_index_coverage(rulers)
    for source_line, marks in rulers.items():
        reviewer.check_complete(source_line, marks)
    reviewer.check_distinct_up_to_reversal(rulers)
    forward = set(rulers.values())
    backward = {tuple(180 - x for x in reversed(marks)) for marks in forward}
    if forward & backward or len(forward | backward) != ORIENTED_RULERS:
        raise ValueError("The number of distinct oriented rulers differs from the published count")
    return rulers


def verify(archive, proofs_path, generate_at, classification_at=None):
    check_digest(archive, ARCHIVE_SHA256)
    check_digest(proofs_path, PROOF_SHA256)
    rulers = extract_rulers(archive)
    with tempfile.TemporaryDirectory() as tmp:
        plain = Path(tmp) / "certificates.jsonl"
        with gzip.open(proofs_path, "rb") as source, plain.open("wb") as output:
            shutil.copyfileobj(source, output)
        proofs = reviewer.parse_proofs(plain, rulers)
    tags = Counter()
    graphs = []
    triangle_counts = set()
    for number, marks in rulers.items():
        proof = proofs[number]
        tag = proof[0]
        tags[tag] += 1
        if tag == "g":
            edges = reviewer.verify_yes(number, proof, marks)
            triangle_counts.add(reviewer.triangle_multiset(edges))
            graphs.append((number, list(marks), proof[1]))
        else:
            reviewer.verify_no(number, proof, reviewer.build_root_domain(number, marks))
    if len(graphs) != len(triangle_counts):
        raise ValueError("Two constructed graphs have the same triangle-count multiset")
    print(f"Oriented minimum rulers: {ORIENTED_RULERS:,}")
    print(f"Distinct rulers up to reversal: {len(rulers):,}")
    print(f"Admit a 15-regular choice: {len(graphs):,}")
    print(f"Admit no such choice: {len(rulers) - len(graphs):,}")
    print(f"Negative root proofs: {tags['w']:,} integer, {tags['p']:,} parity, {tags['b']:,} split")
    print(f"Distinct vertex-triangle multisets: {len(triangle_counts):,}")
    if generate_at is not None:
        from generate_family import generate
        generate(graphs, generate_at, batch_size=16)
    if classification_at is not None:
        from emit_classification import generate as emit
        emit(rulers, proofs, classification_at)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, help="Local copy of Pegg's bigsparse.zip")
    parser.add_argument("--generate-lean", type=Path, metavar="DIRECTORY",
                        help="Write the Lean graph witnesses to this source directory")
    parser.add_argument("--generate-classification", type=Path, metavar="DIRECTORY",
                        help="Write Lean proofs for all positive and negative label sets")
    args = parser.parse_args()
    certificates = HERE / "catalogue.jsonl.gz"
    if args.archive:
        verify(args.archive, certificates, args.generate_lean, args.generate_classification)
        return
    with tempfile.TemporaryDirectory() as work:
        archive = Path(work) / "bigsparse.zip"
        request = urllib.request.Request(SOURCE, headers={"User-Agent": "graceful-graph-certificate/1.0"})
        with urllib.request.urlopen(request, timeout=60) as source, archive.open("wb") as out:
            shutil.copyfileobj(source, out)
        verify(archive, certificates, args.generate_lean, args.generate_classification)


if __name__ == "__main__":
    main()
