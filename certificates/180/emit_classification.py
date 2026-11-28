"""Generate Lean proofs of the certificate decisions and counts in a temporary directory."""
from collections import Counter
from pathlib import Path
import shutil
import tempfile

from classification_sources import generate as generate_counts
from contract_domains import contract, root_groups
from negative_sources import generate as generate_exclusions


def generate(rulers, proofs, destination):
    destination = Path(destination)
    destination.mkdir(parents=True, exist_ok=True)
    rulers = {line: list(marks) for line, marks in rulers.items()}
    shortened = {}
    counts = Counter()
    for line, proof in proofs.items():
        if proof[0] == "b":
            shortened[line] = contract(proof, root_groups(rulers[line]), counts)
        else:
            shortened[line] = proof
    with tempfile.TemporaryDirectory(dir=destination) as work:
        stage = Path(work)
        generate_exclusions(rulers, shortened, stage)
        generate_counts(stage, rulers, proofs)
        source_files = sorted(stage.rglob("*.lean"))
        for source in source_files:
            target = destination / source.relative_to(stage)
            if target.exists() and target.read_bytes() != source.read_bytes():
                raise FileExistsError(f"An existing source differs from the generated proof: {target}")
        for source in source_files:
            target = destination / source.relative_to(stage)
            if not target.exists():
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(source, target)
    print(f"Wrote or confirmed {len(source_files):,} Lean source files.")
