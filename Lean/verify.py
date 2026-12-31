"""Compile EulerSections serially and check the axiom reports for its explicit declarations."""

from __future__ import annotations

import argparse
from collections import Counter
from contextlib import nullcontext
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time
import tomllib

ROOT = Path(__file__).resolve().parent
VERSION = "4.33.1"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
PARTS = ("MomentObstruction", "RadialBound", "LowMoments", "ProductTest",
         "Growth", "Zeros", "PolynomialTest")
ROOTS = ["EulerSections", "LimsupStep", "SectionSeries", "ZeroLimit", "MobiusBridge",
         "AnalyticTest", "EulerTail", "SectionApprox", "EulerCriterion", "AbsoluteEuler",
         "IdealWeights", "BoundedTests", "NumberFieldTest", "Continuation"]
MODULES = ["EulerSections." + name for name in PARTS] + ROOTS
FILES = [Path(*m.split(".")).with_suffix(".lean") for m in MODULES]
CONFIG = ("Receipt.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json", "verify.py")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
HEADER = re.compile(r"(?:@\[[^]]+\]\s+)*(private )?(def|theorem|lemma|abbrev|structure|inductive)\s+([^\s:(]+)")


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def command(args, env, source=None):
    p = subprocess.run(args, cwd=ROOT, env=env, input=source, encoding="utf-8",
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode:
        print(p.stdout, flush=True)
        p.check_returncode()
    return p.stdout.strip()


def check_dependencies(packages, env):
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    lake = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    require(manifest["name"] == lake["name"] == "euler_sections", "Wrong package")
    require((ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v" + VERSION,
            "Unexpected toolchain pin")
    require(lake["require"] == [{"name": "mathlib", "rev": MATHLIB,
                               "git": "https://github.com/leanprover-community/mathlib4"}],
            "Unexpected Lake dependency")
    paths = {}
    for pkg in manifest["packages"]:
        name = pkg["name"]
        require(re.fullmatch(r"[a-zA-Z0-9_-]+", name) and name not in paths, "Invalid dependency")
        require(pkg["type"] == "git" and re.fullmatch(r"[0-9a-f]{40}", pkg["rev"]),
                "Missing revision for " + name)
        if name == "mathlib":
            require(pkg["rev"] == pkg["inputRev"] == MATHLIB, "Unexpected Mathlib pin")
        checkout = packages / name
        head = checkout / ".git" / "HEAD"
        # Read the revision without changing any dependency checkout.
        rev = head.read_text().strip() if head.is_file() else ""
        if not re.fullmatch(r"[0-9a-f]{40}", rev):
            rev = command(["git", "--no-optional-locks", "-C", str(checkout),
                           "rev-parse", "--verify", "HEAD"], env)
        require(rev == pkg["rev"], "Wrong revision for " + name)
        path = checkout / ".lake/build/lib/lean"
        # Unused transitive packages can legitimately have no build directory.
        if name == "mathlib":
            require(path.is_dir(), "Missing compiled mathlib")
        paths[name] = str(path)
    require("mathlib" in paths, "Missing mathlib")
    return list(paths.values())


def inventory(code):
    # This project has column-zero declaration headers, named namespaces
    # and named sections. Only namespaces contribute to declaration names.
    stack = []
    for line in code.splitlines():
        if match := re.fullmatch(r"(namespace|section) (\S+)", line):
            stack.append(match.groups())
        elif line.startswith("end "):
            require(stack and stack.pop()[1] == line.split()[1], "Unmatched " + line)
        elif match := HEADER.match(line):
            private, kind, name = match.groups()
            ns = [n for tag, n in stack if tag == "namespace"]
            yield ".".join(ns + [name]), kind, bool(private)
        elif re.match(r"\s*(?:\w+\s+)*(?:theorem|def|lemma|instance|inductive|abbrev|structure)\b", line):
            raise RuntimeError("Unrecognized declaration header " + line)
    require(not stack, "Unclosed namespace or section")


def inspect_sources():
    paths = [*FILES, *(Path(f) for f in CONFIG)]
    expected = {}
    closure = {}
    digest = hashlib.sha256()
    library = {ROOT / f for f in FILES}
    require(set((ROOT / "EulerSections").rglob("*.lean")) == {p for p in library if p.parent != ROOT},
            "Unexpected submodule set")
    require(set(ROOT.glob("*.lean")) == {ROOT / "Receipt.lean"} | {p for p in library if p.parent == ROOT},
            "Unexpected root Lean source")
    lake = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    require(lake["defaultTargets"] == ["EulerSections"] and len(lake["lean_lib"]) == 1,
            "Unexpected default target")
    lib = lake["lean_lib"][0]
    require(lib["name"] == "EulerSections" and lib["roots"] == ROOTS and
            lib["globs"] == ["EulerSections.*", *ROOTS[1:]], "Unexpected library roots or globs")
    for path in paths:
        text = (ROOT / path).read_text(encoding="utf-8")
        digest.update(path.as_posix().encode() + b"\0" + text.encode() + b"\0")
        if path not in FILES:
            continue
        code = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
        code = re.sub(r"--.*", "", code)
        require(not re.search(r"\b(?:sorry|sorryAx|admit|axiom|unsafe|partial|native_decide|"
                              r"implemented_by|extern|run_cmd|opaque|proof_wanted)\b|^\s*#",
                              code, flags=re.MULTILINE), "Unexpected marker in " + str(path))
        require(code.strip().startswith("module\n"), "Missing module header " + str(path))
        module = ".".join(path.with_suffix("").parts)
        exported = {module}
        for public, name in re.findall(r"^(public )?import (\S+)", code, flags=re.MULTILINE):
            if name.startswith("Mathlib."):
                continue
            require(name in closure, "Unknown or out-of-order import " + name)
            if public:
                exported.update(closure[name])
        closure[module] = exported
        for name, kind, private in inventory(code):
            require(name.startswith("EulerSections.") and name not in expected, name)
            expected[name] = (module, kind, private)
    require(closure["Continuation"] == set(MODULES), "Incomplete public import closure")

    lines = (ROOT / "Receipt.lean").read_text(encoding="utf-8").splitlines()
    require(lines[:3] == ["module", "", "import Continuation"], "Unexpected receipt import")
    receipt = []
    module = None
    for line in lines[3:]:
        if not line:
            continue
        if line.startswith("-- "):
            module = line[3:]
            continue
        match = re.fullmatch(r"#print axioms (\S+)", line)
        require(match, "Unknown receipt line " + line)
        name = match[1]
        require(name not in receipt and expected.get(name) == (module, "theorem", False),
                "Invalid receipt entry " + name)
        receipt.append(name)
    require(len(receipt) == 16 and receipt[:4] == [
        "EulerSections.theorem_A", "EulerSections.theorem_A_of_approx",
        "EulerSections.continuation_iff_sparse_sections",
        "EulerSections.continuation_iff_sparse_sections_of_approx"], "Incomplete receipt")
    return expected, receipt, digest.hexdigest()


def check_reports(output, names, expected):
    reports = {}
    private = {f"_private.{mod}.0.{n}": n for n, (mod, _, p) in expected.items() if p}
    for line in output.splitlines():
        match = REPORT.fullmatch(line)
        require(match, "Unknown Lean output " + line)
        raw, deps = match.groups()
        name = private.get(raw, raw)
        require(name not in reports, "Duplicate axiom report for " + name)
        used = frozenset(filter(None, (deps or "").split(", ")))
        require(used <= STANDARD, "Additional axioms for " + name + " " + str(used - STANDARD))
        reports[name] = used
    require(set(reports) == set(names), "Mismatched reports " + str(set(reports) ^ set(names)))
    return reports


def summarize(label, reports):
    for used, number in sorted(Counter(reports.values()).items(), key=lambda p: sorted(p[0])):
        print(f"{label} {number} [{', '.join(sorted(used))}]", flush=True)


def wait_windows(seconds, replay=False):
    """Optional host sharing check before each heavy subprocess."""
    if os.name != "nt":
        return
    probe = """
    $ErrorActionPreference = 'Stop'
    $m = Get-CimInstance Win32_PerfFormattedData_PerfOS_Memory
    [math]::Floor(($m.CommitLimit - $m.CommittedBytes) / 1MB)
    $m.AvailableMBytes
    @(Get-Process -Name lean,leanchecker,lake -ErrorAction SilentlyContinue).Count
    exit 0
    """
    deadline = time.monotonic() + seconds
    while True:
        reply = subprocess.check_output(
            ["powershell.exe", "-NoProfile", "-NonInteractive", "-Command", probe],
            encoding="utf-8")
        commit, available, count = map(int, reply.split())
        if commit >= (10240 if replay else 8192) and available >= 2600 and count == 0:
            return
        require(time.monotonic() < deadline, "Insufficient Windows memory or process reserve")
        time.sleep(10)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Path to the Lean executable")
    parser.add_argument("--packages", type=Path, default=ROOT / ".lake/packages",
                        help="Directory containing built, pinned dependency checkouts")
    where = parser.add_mutually_exclusive_group()
    where.add_argument("--build-dir", type=Path, help="Keep new objects in this empty directory")
    where.add_argument("--built", type=Path, help="Audit previously built objects without recompiling")
    parser.add_argument("--replay", action="store_true", help="Also run leanchecker on the library")
    parser.add_argument("--shared-windows", action="store_true", help="Check shared host resources")
    parser.add_argument("--wait", type=int, default=0, help="Windows wait limit per step, in seconds")
    args = parser.parse_args()
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    expected, receipt, before = inspect_sources()
    paths = check_dependencies(args.packages.resolve(), env)

    def run(cmd, source=None, replay=False):
        if args.shared_windows:
            wait_windows(args.wait, replay)
        return command(cmd, env, source)

    version = run([args.lean, "--version"])
    require("version " + VERSION + "," in version, "Incorrect Lean version")
    print(version)
    print("Mathlib", MATHLIB)
    print("Dependency HEAD revisions checked", len(paths))
    print("Source and configuration SHA256 (UTF-8, LF)", before, flush=True)
    persistent = args.built or args.build_dir
    storage = (nullcontext(persistent.resolve()) if persistent else
               tempfile.TemporaryDirectory(prefix="euler-sections-"))
    with storage as directory:
        objects = Path(directory)
        if not args.built:
            objects.mkdir(parents=True, exist_ok=True)
            require(not any(objects.iterdir()), "Build directory must be empty")
            (objects / "EulerSections").mkdir()
        env["LEAN_PATH"] = os.pathsep.join([str(objects)] + paths)
        for module, file in zip(MODULES, FILES):
            obj = objects / file.with_suffix(".olean")
            if not args.built:
                output = run([args.lean, "-j1", "-o", str(obj), str(file)])
                require(not output, output)
                print("Compiled", module, flush=True)
            require(obj.is_file(), "Missing object for " + module)
        print("Library modules", len(MODULES), "(existing objects)" if args.built else "(fresh)",
              flush=True)
        private = sorted({mod for mod, _, p in expected.values() if p})
        audit = "module\nimport Continuation\n"
        audit += "".join("import all " + mod + "\n" for mod in private)
        audit += "".join("#print axioms " + n + "\n" for n in expected)
        out = run([args.lean, "-j1", "--stdin"], audit)
        full = check_reports(out, expected, expected)
        counts = Counter(k for _, k, _ in expected.values())
        print("Full audit PASS", len(full), "explicit declarations", dict(counts))
        print("Private declarations included", sum(p for _, _, p in expected.values()))
        summarize("Audit", full)
        out = run([args.lean, "-j1", "Receipt.lean"])
        selected = check_reports(out, receipt, expected)
        require(all(selected[n] == full[n] for n in receipt), "Inconsistent reports")
        print("Receipt PASS", len(selected), "theorems")
        summarize("Receipt", selected)
        if args.replay:
            prefix = Path(run([args.lean, "--print-prefix"]))
            checker = prefix / "bin" / ("leanchecker.exe" if os.name == "nt" else "leanchecker")
            out = run([str(checker), "-v", *ROOTS], replay=True)
            require(sorted(out.splitlines()) == sorted("replaying " + m for m in MODULES),
                    "Incomplete replay or additional diagnostic:\n" + out)
            print("leanchecker PASS", len(MODULES), "project modules", flush=True)
    require(before == inspect_sources()[2], "Project changed during verification")
    print("PASS")


if __name__ == "__main__":
    main()
