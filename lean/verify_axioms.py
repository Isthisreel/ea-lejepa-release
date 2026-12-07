"""Cross-check a raw Lean #print axioms log against its exact input file."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re


STANDARD = {"propext", "Classical.choice", "Quot.sound"}
CENTRAL = tuple("EaLejepa." + name for name in (
    "ae_eq_zero_of_hermiteCoeff_eq_zero", "lemma1", "lemma1_condExp",
    "theorem2", "theorem2_whitened",
))
REPORT = re.compile(
    r"^'([\w.]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",
    re.MULTILINE,
)


def validate(source, log):
    commands = re.findall(r"^#print\s+axioms\s+([\w.]+)\s*$", source, re.MULTILINE)
    if not set(CENTRAL).issubset(commands) or len(set(commands)) != len(commands):
        raise ValueError("Missing central declaration or duplicate #print in the input")
    if re.search(r"^.*\berror:", log, re.MULTILINE):
        raise ValueError("Lean reported an error")
    rows = REPORT.findall(log)
    if Counter(n for n, _ in rows) != Counter(commands):
        raise ValueError("The log does not contain exactly one axiom report for every command")
    outputs = {}
    for name, entries in rows:
        names = [entry.strip() for entry in entries.split(",")] if entries else []
        extra = set(names) - STANDARD
        if extra:
            raise ValueError(f"{name}: unexpected axioms {sorted(extra)}")
        outputs[name] = names
    return {"count": len(outputs), "central": {n: outputs[n] for n in CENTRAL},
            "allowed": sorted(STANDARD), "project_axioms": [], "sorryAx": False}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source", type=Path, help="audit/PrintAxioms.lean from the compiled tree")
    cli.add_argument("log", type=Path, help="fresh output of lake env lean audit/PrintAxioms.lean")
    args = cli.parse_args()
    print(json.dumps(validate(args.source.read_text(encoding="utf-8-sig"),
                              args.log.read_text(encoding="utf-8-sig")), indent=2))
