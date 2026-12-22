"""After lake build, compare Lean's transitive dependencies with the ledger."""

from argparse import ArgumentParser
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def require(test, message):
    if not test:
        raise SystemExit(message)


def sources():
    yield from ROOT.glob("*.lean")
    for subdir in ("Noel", "Examples", "Tests", "Studies", "scripts"):
        yield from (ROOT / subdir).rglob("*.lean")


def inspect_source():
    found = {}
    for path in sorted(sources()):
        source = re.sub(r"/-.*?-/", lambda m: "\n" * m[0].count("\n"),
                        path.read_text(), flags=re.S)
        for number, line in enumerate(source.splitlines(), 1):
            loc = f"{path.relative_to(ROOT)}:{number}"
            code = line.split("--", 1)[0]
            require(not re.search(r"(?<!`)\b(admit|axiom|sorryAx)\b", code),
                    f"Unexpected trust escape at {loc}")
            holes = re.findall(r"\bsorry\b", code)
            marker = re.search(r"\bsorry\s+-- GAP ([A-Z][0-9]+)$", line)
            if not holes:
                require("-- GAP " not in line, f"Orphan gap marker at {loc}")
                continue
            require(len(holes) == 1 and marker, f"Untracked proof hole at {loc}")
            key = marker[1]
            require(key not in found, f"Duplicate gap {key} at {loc}")
            found[key] = loc
    return found


def ledger():
    doc = (ROOT / "docs/ProofStatus.md").read_text()
    rows = re.findall(r"^\| ([A-Z][0-9]+|via) \| `([\w.]+)` \|", doc, re.M)
    gaps = {}
    pending = set()
    for key, name in rows:
        if key != "via":
            require(key not in gaps, f"Duplicate ledger row {key}")
            gaps[key] = name
        pending.add("Noel." + name)
    return gaps, pending


def lean_audit():
    run = subprocess.run(["lake", "env", "lean", "scripts/Audit.lean"],
                         cwd=ROOT, stdout=subprocess.PIPE, text=True)
    print(run.stdout, end="")
    run.check_returncode()
    rows = re.findall(r"^audit (clean|pending) (\S+) ", run.stdout, re.M)
    names = {name for _, name in rows}
    require(len(rows) == len(names), "Duplicate audit checkpoint")
    required = {"Noel.wp_unfold", "Noel.Examples.twiceUnder",
                "Noel.Examples.twice", "Noel.Examples.twice_frame", "Noel.Tests.Execution.twiceTrace",
                "Noel.adequacy", "Noel.Tests.BI.noLoeb", "Noel.Language.EvalFrame.descend",
                "Noel.Frame.universal", "Noel.Tests.wipe_strict", "Noel.wp_contextual_frame",
                "Noel.total_adequacy", "Noel.Language.Run.response"}
    require(required <= names, f"Missing checkpoints {required - names}")
    return names, {name for status, name in rows if status == "pending"}


# Check the README's actual declarations against the semantic primitives.
# No Carol program notation occurs on the reference side of either check.
README_SEMANTICS = """
open Iris.Std

example (f : Val → Expr) (P : Val → Assertion) :
    Preserves f P = iprop(□ ∀ x, P x -∗ c.stage.run ⊤ (f x) (fun y => P y)) := rfl

example [c.lang.HasSeq] (f : Val → Expr) (P : Val → Assertion)
    (x : Val) (R : Assertion) :
    Preserves f P ∗ P x ∗ R ⊢
      c.stage.run ⊤ (Noel.Language.HasSeq.seq (L := c.lang) (f x) f)
        (fun r => iprop(P r ∗ R)) :=
  twice_frame f P x R
"""


def check_examples():
    """Compile each complete example independently in the pinned environment."""
    with tempfile.TemporaryDirectory() as tmp:
        for source in ("README.md", "docs/Carol.md", "docs/Design.md"):
            doc = (ROOT / source).read_text()
            snippets = re.findall(r"```lean\n(.*?)```", doc, flags=re.S)
            if source == "docs/Design.md":
                # This document also contains fragments for hypothetical languages.
                snippets = [s for s in snippets if s.startswith("import ")]
            require(snippets, f"Missing Lean example in {source}")
            for i, snippet in enumerate(snippets, 1):
                path = Path(tmp) / f"{Path(source).stem}{i}.lean"
                if source == "README.md" and i == 1:
                    snippet += README_SEMANTICS
                path.write_text(snippet)
                subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(path)],
                               cwd=ROOT, check=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--strict", action="store_true",
                        help="also fail if any tracked hole remains")
    args = parser.parse_args()
    gaps, expected = ledger()
    actual = inspect_source()
    require(gaps.keys() == actual.keys(),
            f"Gap IDs disagree with the ledger: {gaps.keys() ^ actual.keys()}")
    names, pending = lean_audit()
    require(pending == expected,
            f"Lean and the ledger disagree: {pending ^ expected}")
    print(f"{len(actual)} proof holes in {len(set(gaps.values()))} declarations")
    print(f"{len(names) - len(pending)} clean checkpoints, "
          f"{len(pending)} depending on sorryAx")
    summary = (f"There are {len(actual)} proof holes in {len(set(gaps.values()))} "
               f"declarations. The {len(names)} named audit checkpoints comprise "
               f"{len(names) - len(pending)} clean declarations and {len(pending)}")
    require(summary in (ROOT / "docs/ProofStatus.md").read_text(),
            "ProofStatus.md summary counts are stale")
    require(f"includes {len(actual)} tracked" in (ROOT / "README.md").read_text(),
            "README.md proof hole count is stale")
    check_examples()
    if args.strict and (actual or pending):
        for key, loc in actual.items():
            print(f"{key}  {gaps[key]}  {loc}", file=sys.stderr)
        raise SystemExit("Strict mode requires a complete proof ledger.")


if __name__ == "__main__":
    main()
