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
    for subdir in ("Noel", "Examples", "Tests", "scripts"):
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


def lean_audit(*, allow_placeholders):
    run = subprocess.run(["lake", "env", "lean", "scripts/Audit.lean"],
                         cwd=ROOT, stdout=subprocess.PIPE, text=True)
    print(run.stdout, end="")
    run.check_returncode()
    coverage = re.findall(r"^audit placeholders (\d+)$", run.stdout, re.M)
    require(len(coverage) == 1, "Missing or duplicate declaration audit summary")
    if not allow_placeholders:
        require(int(coverage[0]) == 0,
                f"Expected no declarations depending on sorryAx, found {coverage[0]}")
    rows = re.findall(r"^audit (clean|pending) (\S+) ", run.stdout, re.M)
    names = {name for _, name in rows}
    require(len(rows) == len(names), "Duplicate audit checkpoint")
    required = {"Noel.wp_unfold",
                "Noel.Atomic.open_update", "Noel.Atomic.Triple.invariant", "Noel.HeapLang.Modify.atomic", "Noel.HeapLang.CAS.counter_safe", "Noel.HeapLang.CAS.stack_safe",
                "Noel.HeapLang.Linked.combined_safe", "Noel.HeapLang.Once.atMostOne",
                "Noel.twp_primitive", "Noel.HeapLang.alloc", "Noel.HeapLang.Cells.parallel_total",
                "Noel.Ghost.Heap.store", "Noel.Tests.Heap.noHalfWrite",
                "Noel.Examples.twice", "Noel.Examples.twice_frame", "Noel.Tests.Execution.twiceTrace",
                "Noel.adequacy", "Noel.Tests.BI.noLoeb", "Noel.Language.EvalFrame.descend",
                "Noel.Frame.universal", "Noel.Tests.wipe_strict", "Noel.lift_frame",
                "Noel.lift_bind", "Noel.Canon.conservative", "Noel.Canon.emptyClosure",
                "Noel.Tests.Ownership.framed", "Noel.Ghost.own_update_with",
                "Noel.Tests.Uniformity.consume", "Noel.Tests.Uniformity.reuse",
                "Noel.Tests.Uniformity.throughField", "Noel.Tests.Uniformity.viaFixed",
                "Noel.Tests.Storage.installFamily", "Noel.Tests.Storage.replaceFamily",
                "Noel.Tests.Atomic.totalRead", "Noel.Tests.Atomic.readWithin", "Noel.twp_atomic",
                "Noel.total_adequacy", "Noel.Language.Run.response"}
    require(required <= names, f"Missing checkpoints {required - names}")
    return names, {name for status, name in rows if status == "pending"}


def check_examples():
    """Compile each complete example independently in the pinned environment."""
    with tempfile.TemporaryDirectory() as tmp:
        for source in ("README.md", "docs/Carol.md", "docs/Interface.md", "docs/HeapLang.md",
                       "docs/LogicalAtomicity.md", "docs/Design.md"):
            doc = (ROOT / source).read_text()
            snippets = re.findall(r"```lean\n(.*?)```", doc, flags=re.S)
            if source == "docs/Design.md":
                # This document also contains fragments for hypothetical languages.
                snippets = [s for s in snippets if s.startswith("import ")]
            require(snippets, f"Missing Lean example in {source}")
            for i, snippet in enumerate(snippets, 1):
                path = Path(tmp) / f"{Path(source).stem}{i}.lean"
                path.write_text(snippet)
                subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(path)],
                               cwd=ROOT, check=True)


def check_local_links():
    """Catch links to retired examples even when their old oleans are cached."""
    for page in [ROOT / "README.md", *(ROOT / "docs").rglob("*.md")]:
        for link in re.finditer(r"\]\(([^)\s]+)\)", page.read_text()):
            target = link[1].split("#", 1)[0]
            if target and "://" not in target and not target.startswith("mailto:"):
                require((page.parent / target).exists(),
                        f"Broken path in {page.relative_to(ROOT)}: {target}")


def check_module_map():
    """Every module in the library should be discoverable by its actual name."""
    design = (ROOT / "docs/Design.md").read_text()
    index = design.partition("### Repository map\n")[2].partition("\n### ")[0]
    links = re.findall(r"^\| \[([^\]]+)\]\(\.\./Noel/([^)]+)\.lean\)", index, re.M)
    library = ROOT / "Noel"
    expected = {f.relative_to(library).with_suffix("").as_posix()
                for f in library.rglob("*.lean")}
    actual = {path for _, path in links}
    require(actual == expected, f"Update the module index in docs/Design.md: {expected ^ actual}")
    require(len(actual) == len(links) and all(label == path for label, path in links),
            "The module index needs one entry per module, labelled by its path")


def check_excerpts():
    """Keep excerpts in the guides in sync with built examples and Carol goals."""
    examples = [p.read_text() for p in (ROOT / "Examples").rglob("*.lean")]
    tests = [p.read_text() for p in (ROOT / "Tests").rglob("*.lean")]
    for guide in ("README", "Carol", "Interface", "Design", "HeapLang", "LogicalAtomicity", "Modularity", "ModularLibraries", "Once"):
        path = ROOT / "README.md" if guide == "README" else ROOT / "docs" / f"{guide}.md"
        doc = path.read_text()
        for block in re.finditer(r"```(lean|text)\n(.*?)```", doc, re.S):
            fragment = block[2].strip()
            if block[1] == "lean" and guide in ("Modularity", "ModularLibraries", "Once"):
                files = examples
            elif block[1] == "text" and fragment.startswith(("□H", "∗H")):
                files = tests
            else:
                continue
            line = doc.count("\n", 0, block.start()) + 1
            require(any(fragment in source for source in files),
                    f"Stale {block[1]} excerpt at docs/{path.name}:{line}")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--strict", action="store_true",
                        help="also reject tracked holes and any audited dependency on sorryAx")
    args = parser.parse_args()
    gaps, expected = ledger()
    actual = inspect_source()
    require(gaps.keys() == actual.keys(),
            f"Gap IDs disagree with the ledger: {gaps.keys() ^ actual.keys()}")
    # A clean ledger must also exclude placeholders generated by error recovery.
    names, pending = lean_audit(allow_placeholders=bool(actual) and not args.strict)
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
    check_excerpts()
    check_module_map()
    check_local_links()
    if args.strict and (actual or pending):
        for key, loc in actual.items():
            print(f"{key}  {gaps[key]}  {loc}", file=sys.stderr)
        raise SystemExit("Strict mode requires a complete proof ledger.")


if __name__ == "__main__":
    main()
