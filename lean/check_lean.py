#!/usr/bin/env python3
"""Standalone audit and 4-check replay verifier for the SuperquadVolLB Lean 4 companion.

Checks source hygiene (zero `sorry`, `admit`, custom `axiom`, `native_decide`, `sorryAx`,
`unsafe`, `implemented_by`, `extern`, `partial`, `opaque`, or linter disables), pure SpecGate
import firewall (both source-level with leading-whitespace/visibility support and Lean-level
transitive module closure), canonical 22-gate bijection against hard-coded `CANONICAL_GATES`
(both source-level and Lean `isDefEq` elaboration check), whitespace/indentation-normalized
`*_rfl` proposition readbacks, runs `lake --wfail build SuperquadVolLB` (K1), verifies
`#print axioms` strictly ⊆ {propext, Classical.choice, Quot.sound} for all 45 exported
MainTheorem targets, checks `env.contains` and `Lean.isNoncomputable == false` plus exact-line
`#eval` tests on all 14 executable rational routines, exports the closed proof terms via
`leanexport`, audits the NDJSON export closure, and replays it through `leanchecker` (K2),
`leanchecker-paranoid` (K3), optional `leanchecker --fresh`, and independent Rust `nanoda_bin`
(K4).

See `SuperquadVolLB/SpecGate.lean` and `VERIFICATION_SUMMARY.md` for the exact verified scope
and explicit analytic boundaries relative to the manuscript.
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import time

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
MAIN_MODULE = "SuperquadVolLB.MainTheorem"
PIN = "56a005855ea17e0b0958f73ec801ae140b0a1679"

# Canonical hard-coded ordered mapping: (MainTheorem name, SpecGate closed Prop name).
# Never inferred dynamically from MainTheorem.lean (blocks theorem-substitution regressions).
CANONICAL_GATES: tuple[tuple[str, str], ...] = (
    # Part 1: Adaptive Membership & First-Violating-Row Oracle Model (Section 4, Lemma 4.1)
    ("oracleCongruenceAndCompile", "oracleCongruenceAndCompileStmt"),
    ("lemCondIndepProductLeaf", "lemCondIndepProductLeafStmt"),
    # Part 2: Gaussian Estimates, Geometric Promise & Two-Block Volume (Section 2, Lemmas 2.1-2.3)
    ("lemGaussBasic", "lemGaussBasicStmt"),
    ("lemPromiseGeom", "lemPromiseGeomStmt"),
    ("lemExtraCoordVolume", "lemExtraCoordVolumeStmt"),
    # Part 3: Shifted Ellipsoid, Log-Derivative, Variance Core & Inversion (Section 3)
    ("lemEllipsoidGeometryAndVolume", "lemEllipsoidGeometryAndVolumeStmt"),
    ("lemAngularDerivAndTilting", "lemAngularDerivAndTiltingStmt"),
    ("lemVarianceCoreTools", "lemVarianceCoreToolsStmt"),
    ("propInverseReduction", "propInverseReductionStmt"),
    # Part 4: Information-Theoretic Core & Conditional Volume Recovery Bound (Section 4)
    ("psdEigenvalueClipping", "psdEigenvalueClippingStmt"),
    ("lemEnergyBound", "lemEnergyBoundStmt"),
    ("lemRegressionAndTraceBound", "lemRegressionAndTraceBoundStmt"),
    ("lemFourCornerImpossibility", "lemFourCornerImpossibilityStmt"),
    ("thmVolumeAmplificationAndQueryLB", "thmVolumeAmplificationAndQueryLBStmt"),
    # Part 5: Shifted-Ellipsoid Covariance, Task Reductions & Conditional Cubic Recovery (Section 5)
    ("lemThm2EllipsoidAndConstants", "lemThm2EllipsoidAndConstantsStmt"),
    ("thmRoundingTaskReductions", "thmRoundingTaskReductionsStmt"),
    ("thmRoundingCubicLB", "thmRoundingCubicLBStmt"),
    # Part 6: Pointwise Drift, Rademacher/KL Tools & Scalar Overlap / Weight Bounds (Section 6)
    ("lemF6FullChordDrift", "lemF6FullChordDriftStmt"),
    ("lemRademacherAndClippedMonotone", "lemRademacherAndClippedMonotoneStmt"),
    ("lemKLTools", "lemKLToolsStmt"),
    ("thmAISAndCorollary", "thmAISAndCorollaryStmt"),
    # Part 7: Computable Executable Rational Routines, Real Bridge & Certificates
    ("computableOracleAndCertsSound", "computableOracleAndCertsSoundStmt"),
)

HEADLINE_NAMES: tuple[str, ...] = tuple(name for name, _ in CANONICAL_GATES)
PURE_SPEC_MODULES: frozenset[str] = frozenset({
    "SuperquadVolLB.Defs",
    "SuperquadVolLB.SpecDefs",
    "SuperquadVolLB.SpecGate",
})

EXPORT_TARGETS: tuple[str, ...] = tuple(
    [f"{MAIN_MODULE}.{name}" for name in HEADLINE_NAMES]
    + [f"{MAIN_MODULE}.{name}_rfl" for name in HEADLINE_NAMES]
    + [f"{MAIN_MODULE}.verified_bundle"]
)

COMPUTABLE_ROUTINES: tuple[str, ...] = (
    "SuperquadVolLB.SpecDefs.dotQ",
    "SuperquadVolLB.SpecDefs.sqNormQ",
    "SuperquadVolLB.SpecDefs.firstViolatingQ",
    "SuperquadVolLB.SpecDefs.twoBlockOracleQ",
    "SuperquadVolLB.SpecDefs.inTwoBlockQ",
    "SuperquadVolLB.SpecDefs.MembershipAlgQ.depth",
    "SuperquadVolLB.SpecDefs.evalMembershipQ",
    "SuperquadVolLB.SpecDefs.evalRowTranscriptQ",
    "SuperquadVolLB.SpecDefs.outOfLeafQ",
    "SuperquadVolLB.SpecDefs.padRowOracleQ",
    "SuperquadVolLB.SpecDefs.compileMembershipToRowQ",
    "SuperquadVolLB.SpecDefs.fourCornerCheckQ",
    "SuperquadVolLB.SpecDefs.sixthMomentSOSQ",
    "SuperquadVolLB.SpecDefs.coreRationalCertificatesQ",
)

AXIOM_CHECK_TARGETS = EXPORT_TARGETS

FORBIDDEN_PATTERN = re.compile(
    r"(?m)^[ \t]*(?:(?:public|private|protected)\s+)?axioms\b"
    r"|\b(?:sorry|admit|native_decide|sorryAx|unsafe|axiom|implemented_by|extern|partial|opaque)\b"
    r"|\bset_option\s+linter\s*\."
)
AXIOM_BLOCK_RE = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]", re.S)
NO_AXIOM_BLOCK_RE = re.compile(r"'([^']+)' does not depend on any axioms")
SOURCE_IMPORT = re.compile(r"^\s*(?:(?:public|private)\s+)?import\s+([\w.]+)", re.M)
SPEC_DEF = re.compile(r"^\s*def\s+(\w+)\s*:\s*Prop\s*:=", re.M)
DECL = re.compile(r"^(?:theorem|lemma)\s+([\w]+(?:\.\w+)*)(?:\.\{[^}]*\})?", re.M)
NAMESPACE_LINE = re.compile(r"^(namespace|end)\s+([\w.]+)")


def build_base_env() -> dict[str, str]:
    env = dict(os.environ)
    elan_home = Path(env.get("ELAN_HOME") or (Path.home() / ".elan"))
    elan_bin = elan_home / "bin"
    if elan_bin.is_dir():
        env["PATH"] = f"{elan_bin}{os.pathsep}{env.get('PATH', '')}"
    return env


def resolve_lake_binaries(root: Path, env: dict[str, str]) -> dict[str, Path]:
    names = ("lake", "lean", "leanexport", "leanchecker", "leanchecker-paranoid", "nanoda_bin")
    bins: dict[str, Path] = {}
    lake_path = shutil.which("lake", path=env.get("PATH", ""))
    if lake_path is None:
        raise FileNotFoundError("Could not locate `lake` on PATH or under ELAN_HOME/bin")
    bins["lake"] = Path(lake_path)
    probe = " ; ".join(f"command -v {name} || true" for name in names[1:])
    proc = subprocess.run(
        [str(bins["lake"]), "env", "sh", "-c", probe],
        cwd=root,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        check=True,
    )
    resolved = [Path(line.strip()) for line in proc.stdout.splitlines() if line.strip()]
    by_name = {p.name: p for p in resolved}
    for name in names[1:]:
        if name in by_name:
            bins[name] = by_name[name]
    return bins


def require(ok: bool, msg: str) -> None:
    if not ok:
        raise RuntimeError(msg)


def lean_code(src: str, name: str) -> str:
    """Elide nested comments and strings, retaining positions and newlines."""
    buf = list(src)
    closing = dict(zip("([{⟨", ")]}⟩"))
    stack = []
    i = depth = 0
    while i < len(src):
        c = src[i]
        if src.startswith("/-", i):
            depth += 1
            buf[i:i+2] = "  "
            i += 2
        elif depth and src.startswith("-/", i):
            depth -= 1
            buf[i:i+2] = "  "
            i += 2
        elif depth:
            if c != "\n":
                buf[i] = " "
            i += 1
        elif src.startswith("--", i):
            j = src.find("\n", i)
            j = len(src) if j < 0 else j
            buf[i:j] = " " * (j - i)
            i = j
        elif c == '"':
            j = i + 1
            while j < len(src) and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            require(j < len(src), f"{name}: unterminated string")
            buf[i:j+1] = ["\n" if ch == "\n" else " " for ch in src[i:j+1]]
            i = j + 1
        else:
            if c in closing:
                stack.append((closing[c], i))
            elif c in closing.values():
                if not stack or stack.pop()[0] != c:
                    raise RuntimeError(f"{name}:{src.count(chr(10), 0, i)+1}: unexpected {c}")
            i += 1
    require(not depth, f"{name}: unterminated block comment")
    require(not stack, f"{name}: unclosed delimiters {stack[-3:]}")
    return "".join(buf)


def qualified_declarations(source: str):
    stack = []
    for line in source.splitlines():
        scope = NAMESPACE_LINE.match(line)
        if scope:
            if scope[1] == "namespace":
                stack.append(scope[2])
            elif stack and scope[2] == stack[-1]:
                stack.pop()
        decl = DECL.match(line)
        if decl:
            yield ".".join([*stack, decl[1]])


def check_exports(sources: dict[str, str]) -> None:
    main = sources[MAIN_MODULE]
    spec = sources["SuperquadVolLB.SpecGate"]
    decls = list(DECL.finditer(main))
    chunks = {
        m[1]: main[m.start():(decls[i+1].start() if i+1 < len(decls) else len(main))]
        for i, m in enumerate(decls)
    }
    require(len(chunks) == len(decls), "Duplicate main declaration")
    require(len(set(EXPORT_TARGETS)) == len(EXPORT_TARGETS), "Duplicate export target")
    expected = {x.split(".")[-1] for x in EXPORT_TARGETS if x.startswith(MAIN_MODULE + ".")}
    require(expected == set(chunks), f"Main registration mismatch: {expected ^ chunks.keys()}")

    # Hard-coded canonical SpecGate definitions check (blocks renaming/omission/substitution).
    actual_spec_defs = SPEC_DEF.findall(spec)
    expected_spec_defs = [stmt for _, stmt in CANONICAL_GATES]
    require(actual_spec_defs == expected_spec_defs,
            f"SpecGate closed Prop list mismatch:\n  expected={expected_spec_defs}\n  actual={actual_spec_defs}")

    bundle = chunks["verified_bundle"]
    require(re.match(r"theorem\s+verified_bundle\s*:\s*SuperquadVolLB\.SpecGate\.", bundle),
            "Unexpected bundle signature")
    bundle_types = []
    bundle_proofs = []
    for name, expected_stmt in CANONICAL_GATES:
        require(name in chunks, f"Missing theorem: {name}")
        require(name + "_rfl" in chunks, f"Missing rfl gate: {name}")
        decl = chunks[name]
        m = re.match(rf"theorem\s+{re.escape(name)}\s*:\s*SuperquadVolLB\.SpecGate\.(\w+)\s*:=", decl)
        require(m is not None, f"Unexpected premise or signature on {name}")
        statement = m[1]
        require(statement == expected_stmt,
                f"Gate substitution detected on `{name}`: expected `{expected_stmt}`, got `{statement}`")
        require(re.search(rf"^def {re.escape(expected_stmt)}\s*:\s*Prop\s*:=", spec, re.M),
                f"Missing statement in SpecGate: {expected_stmt}")
        bundle_types.append("SuperquadVolLB.SpecGate." + expected_stmt)
        bundle_proofs.append(name)

        gate = chunks[name + "_rfl"]
        require(re.search(r":=\s*rfl\s*$", gate), f"Non-reflexive gate: {name}_rfl")
        require(re.match(rf"theorem\s+{re.escape(name)}_rfl\s*:\s*SuperquadVolLB\.SpecGate\.{re.escape(expected_stmt)}\s*=", gate),
                f"Expected proposition readback: {name}_rfl")
        body = spec.split(f"def {expected_stmt} : Prop :=", 1)[1].strip().split("\n\n", 1)[0].strip()
        rhs = gate.split("=", 1)[1].rsplit(":=", 1)[0].strip()
        require(" ".join(rhs.split()) == "(" + " ".join(body.split()) + ")",
                f"Readback mismatch on {name}_rfl")

    expected_bundle = (
        "theorem verified_bundle : " + " ∧ ".join(bundle_types)
        + " := ⟨" + ", ".join(bundle_proofs) + "⟩ end SuperquadVolLB.MainTheorem"
    )
    require(" ".join(bundle.split()) == expected_bundle,
            "verified_bundle type or proof differs from the closed SpecGate theorems")

    # Pure specification firewall: Defs, SpecDefs, and SpecGate NEVER import proof modules!
    for m in PURE_SPEC_MODULES:
        for imp in SOURCE_IMPORT.findall(sources[m]):
            require(imp.startswith("Mathlib.") or imp in PURE_SPEC_MODULES,
                    f"Proof module import `{imp}` forbidden inside pure spec module `{m}`")

    # Module DAG & reachability audit
    visited, visiting = set(), set()

    def visit(module: str) -> None:
        if module in visited:
            return
        require(module not in visiting, f"Import cycle: {module}")
        require(module in sources, f"Unknown project module: {module}")
        visiting.add(module)
        for dep in SOURCE_IMPORT.findall(sources[module]):
            if dep.split(".")[0] == "SuperquadVolLB":
                visit(dep)
        visiting.remove(module)
        visited.add(module)

    visit("SuperquadVolLB")
    require(MAIN_MODULE in visited, "Unreachable MainTheorem")
    require(set(sources) == visited, f"Unreachable files: {sources.keys() - visited}")
    available = {name for module in visited for name in qualified_declarations(sources[module])}
    for name in EXPORT_TARGETS:
        require(name in available, f"Missing declaration: {name}")


def scan_sources(root: Path) -> tuple[int, int]:
    sources: dict[str, str] = {}
    total_lines = 0
    hits: list[str] = []
    for path in [root / "SuperquadVolLB.lean", *sorted((root / "SuperquadVolLB").rglob("*.lean"))]:
        rel = path.relative_to(root)
        source = path.read_text(encoding="utf-8")
        total_lines += len(source.splitlines())
        code = lean_code(source, str(rel))
        sources[".".join(rel.with_suffix("").parts)] = code
        for match in FORBIDDEN_PATTERN.finditer(code):
            line = code.count("\n", 0, match.start()) + 1
            hits.append(f"{rel}:{line}: {match.group()}")
    if hits:
        raise RuntimeError(f"Forbidden Lean constructs ({len(hits)} hits):\n" + "\n".join(hits[:20]))
    lakefile = (root / "lakefile.toml").read_text(encoding="utf-8")
    require((root / "lean-toolchain").read_text(encoding="utf-8").strip() == "leanprover/lean4:v4.35.0",
            "Lean toolchain pin mismatch")
    require("SuperquadVolLB" in set(re.findall(r'\[\[lean_lib\]\]\s*name\s*=\s*"([^"]+)"', lakefile)),
            "Missing SuperquadVolLB lean_lib")
    require(f'rev = "{PIN}"' in lakefile, "Mathlib lakefile pin mismatch")
    manifest_path = root / "lake-manifest.json"
    if manifest_path.exists():
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        require([p["rev"] for p in manifest["packages"] if p["name"] == "mathlib"] == [PIN],
                "Mathlib manifest pin mismatch")
    check_exports(sources)
    return len(sources), total_lines


def source_digest(root: Path) -> str:
    files = ["lakefile.toml", "lean-toolchain", "SuperquadVolLB.lean"]
    if (root / "lake-manifest.json").exists():
        files.append("lake-manifest.json")
    files += sorted(p.relative_to(root).as_posix() for p in (root / "SuperquadVolLB").rglob("*.lean"))
    h = hashlib.sha256()
    for path in files:
        h.update(path.encode() + bytes(1))
        h.update(hashlib.sha256((root / path).read_bytes()).digest())
    return h.hexdigest()


def run_checked(cmd: list[str], root: Path, env: dict[str, str], label: str) -> str:
    proc = subprocess.run(
        cmd,
        cwd=root,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    if proc.returncode != 0:
        tail = proc.stdout[-4000:] if proc.stdout else "(no output)"
        raise RuntimeError(f"{label} failed with exit code {proc.returncode}:\n{tail}")
    return proc.stdout


def check_computability_and_eval(root: Path, env: dict[str, str], lake_bin: Path) -> str:
    """Verify via Lean's own environment API:
    (1) Transitive import firewall for pure SpecGate modules (`Defs`, `SpecDefs`, `SpecGate`),
    (2) Exact elaborated constant types of all 22 MainTheorem gates and `verified_bundle`,
    (3) `env.contains` AND `Lean.isNoncomputable == false` for all 14 executable rational routines,
    (4) Exact-line concrete `#eval` assertions covering arithmetic, depth, multi-violation order,
        boundary equality, empty families, and early-termination padding."""
    firewall_snippet = (
        "import SuperquadVolLB.SpecGate\n"
        "import Lean\n"
        "open Lean in\n"
        "run_meta do\n"
        "  let env ← getEnv\n"
        "  let allowed : List Name := [`SuperquadVolLB.Defs, `SuperquadVolLB.SpecDefs, `SuperquadVolLB.SpecGate]\n"
        "  for m in env.header.moduleNames do\n"
        "    if m.getRoot == `SuperquadVolLB && !allowed.contains m then\n"
        "      throwError \"FIREWALL_VIOLATION: {m} transitively imported by SpecGate\"\n"
        '  IO.println "FIREWALL_ELAB_OK"\n'
    )
    fw_proc = subprocess.run(
        [str(lake_bin), "env", "lean", "--stdin"],
        cwd=root,
        env=env,
        input=firewall_snippet,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    if fw_proc.returncode != 0 or "FIREWALL_ELAB_OK" not in fw_proc.stdout.splitlines():
        raise RuntimeError(f"Lean-level SpecGate import firewall check failed:\n{fw_proc.stdout}")

    comp_checks = "\n".join(
        f'  if !(env.contains `{name}) then throwError "MISSING_ROUTINE: {name}"\n'
        f'  if (Lean.isNoncomputable env `{name}) then throwError "NONCOMPUTABLE_ROUTINE: {name}"'
        for name in COMPUTABLE_ROUTINES
    )
    gate_checks = "\n".join(
        f'  match env.find? `{MAIN_MODULE}.{name} with\n'
        f'  | none => throwError "MISSING_GATE: {name}"\n'
        f'  | some ci =>\n'
        f'    if !(← Meta.isDefEq ci.type (Lean.mkConst `SuperquadVolLB.SpecGate.{stmt})) then\n'
        f'      throwError "GATE_TYPE_MISMATCH: {name}"'
        for name, stmt in CANONICAL_GATES
    )
    bundle_rhs = " ∧ ".join(f"SuperquadVolLB.SpecGate.{stmt}" for _, stmt in CANONICAL_GATES)
    snippet = (
        "import SuperquadVolLB\n"
        "import Lean\n"
        "open Lean SuperquadVolLB SuperquadVolLB.SpecDefs in\n"
        "run_meta do\n"
        "  let env ← getEnv\n"
        f"{comp_checks}\n"
        f"{gate_checks}\n"
        '  IO.println "COMPUTABILITY_AND_GATES_OK"\n'
        f"example : SuperquadVolLB.MainTheorem.verified_bundle = SuperquadVolLB.MainTheorem.verified_bundle := rfl\n"
        f"example : ({bundle_rhs}) := SuperquadVolLB.MainTheorem.verified_bundle\n"
        '#eval ("1_coreRationalCertificatesQ", SuperquadVolLB.SpecDefs.coreRationalCertificatesQ)\n'
        '#eval ("2_fourCornerCheckQ", SuperquadVolLB.SpecDefs.fourCornerCheckQ ![1, -2] ![3, 1/2] ![-1/3, 4] ![2, -5])\n'
        '#eval ("3_sixthMomentSOSQ", SuperquadVolLB.SpecDefs.sixthMomentSOSQ (3/5) (-7/4), SuperquadVolLB.SpecDefs.sixthMomentSOSQ (-1) (3))\n'
        '#eval ("4_twoBlockOracleQ_and_inTwoBlockQ", let X : Fin 2 → Fin 2 → ℚ := ![![1, 0], ![0, 2]]; let Y : Fin 2 → Fin 2 → ℚ := ![![-1, 0], ![0, -1]]; (SuperquadVolLB.SpecDefs.inTwoBlockQ X Y ![1/2, 1/4, 0], SuperquadVolLB.SpecDefs.twoBlockOracleQ X Y ![1/2, 1/4] 0, SuperquadVolLB.SpecDefs.inTwoBlockQ X Y ![2, 0, 0], SuperquadVolLB.SpecDefs.twoBlockOracleQ X Y ![2, 0] 0))\n'
        '#eval ("5_compileMembershipToRowQ", let X : Fin 2 → Fin 2 → ℚ := ![![1, 0], ![0, 2]]; let Y : Fin 2 → Fin 2 → ℚ := ![![-1, 0], ![0, -1]]; let alg : SuperquadVolLB.SpecDefs.MembershipAlgQ 3 Nat := .query ![1/2, 1/4, 0] (fun b => if b then .query ![2, 0, 0] (fun b2 => .done (if b2 then 10 else 20)) else .done 30); let ralg := SuperquadVolLB.SpecDefs.compileMembershipToRowQ (n := 2) (N := 2) 2 alg (by decide); (SuperquadVolLB.SpecDefs.outOfLeafQ ralg (SuperquadVolLB.SpecDefs.evalRowTranscriptQ ralg X Y), (SuperquadVolLB.SpecDefs.evalMembershipQ alg X Y).1))\n'
        '#eval ("6_dot_sqNorm_depth", SuperquadVolLB.SpecDefs.dotQ ![3/4, -1] ![2, 1/2], SuperquadVolLB.SpecDefs.sqNormQ ![3/4, -1], (SuperquadVolLB.SpecDefs.MembershipAlgQ.query ![0] (fun _ => .done 0) : SuperquadVolLB.SpecDefs.MembershipAlgQ 1 Nat).depth)\n'
        '#eval ("7_order_boundary_empty", let X : Fin 3 → Fin 1 → ℚ := ![![1], ![2], ![3]]; let Y : Fin 3 → Fin 1 → ℚ := ![![0], ![0], ![1]]; let X0 : Fin 0 → Fin 1 → ℚ := Fin.elim0; (SuperquadVolLB.SpecDefs.inTwoBlockQ X Y ![1, 0], SuperquadVolLB.SpecDefs.twoBlockOracleQ X Y ![1] 0, SuperquadVolLB.SpecDefs.twoBlockOracleQ X Y ![1] (1/2), SuperquadVolLB.SpecDefs.inTwoBlockQ X Y ![1/3, 0], SuperquadVolLB.SpecDefs.inTwoBlockQ X0 X0 ![5, -2], SuperquadVolLB.SpecDefs.twoBlockOracleQ X0 X0 ![5] (-2)))\n'
        '#eval ("8_padding_early_leaf", let X : Fin 1 → Fin 1 → ℚ := ![![2]]; let Y : Fin 1 → Fin 1 → ℚ := ![![2]]; let alg : SuperquadVolLB.SpecDefs.MembershipAlgQ 2 Nat := .query ![2, 0] (fun b => if b then .done 99 else .done 42); let ralg := SuperquadVolLB.SpecDefs.compileMembershipToRowQ (n := 1) (N := 1) 3 alg (by decide); (SuperquadVolLB.SpecDefs.outOfLeafQ ralg (SuperquadVolLB.SpecDefs.evalRowTranscriptQ ralg X Y), (SuperquadVolLB.SpecDefs.evalMembershipQ alg X Y).1))\n'
    )
    proc = subprocess.run(
        [str(lake_bin), "env", "lean", "--stdin"],
        cwd=root,
        env=env,
        input=snippet,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    line_set = set(lines)
    if proc.returncode != 0 or "COMPUTABILITY_AND_GATES_OK" not in line_set:
        raise RuntimeError(f"Computability / #eval / gate check failed:\n{proc.stdout}")
    expected_smoke = (
        '("1_coreRationalCertificatesQ", true)',
        '("2_fourCornerCheckQ", true)',
        '("3_sixthMomentSOSQ", true, true)',
        '("4_twoBlockOracleQ_and_inTwoBlockQ", true, (0, 0), false, 1, 0)',
        '("5_compileMembershipToRowQ", 20, 20)',
        '("6_dot_sqNorm_depth", 1, 25 / 16, 1)',
        '("7_order_boundary_empty", false, (2, 0), (2, 3), true, true, 0, 0)',
        '("8_padding_early_leaf", 42, 42)',
    )
    for expected in expected_smoke:
        if expected not in line_set:
            raise RuntimeError(f"Exact-line smoke test assertion failed (missing {expected!r}):\n{proc.stdout}")
    return "FIREWALL_ELAB_OK\n" + "\n".join(lines)


def check_print_axioms(root: Path, env: dict[str, str], lake_bin: Path) -> tuple[dict[str, list[str]], str]:
    snippet_lines = ["import SuperquadVolLB"]
    for target in AXIOM_CHECK_TARGETS:
        snippet_lines.append(f"#print axioms {target}")
    proc = subprocess.run(
        [str(lake_bin), "env", "lean", "--stdin"],
        cwd=root,
        env=env,
        input="\n".join(snippet_lines) + "\n",
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"`#print axioms` failed:\n{proc.stdout}")
    reported: dict[str, list[str]] = {}
    for m in AXIOM_BLOCK_RE.finditer(proc.stdout):
        name, raw_ax = m.group(1), m.group(2).strip()
        reported[name] = [part.strip() for part in raw_ax.split(",") if part.strip()]
    for m0 in NO_AXIOM_BLOCK_RE.finditer(proc.stdout):
        reported[m0.group(1)] = []
    missing = [t for t in AXIOM_CHECK_TARGETS if t not in reported]
    if missing:
        raise RuntimeError(f"Missing `#print axioms` output for: {missing}\n{proc.stdout}")
    for name, axioms in reported.items():
        extra = set(axioms) - ALLOWED_AXIOMS
        if extra:
            raise RuntimeError(f"Unpermitted axioms for {name}: {sorted(extra)}")
    return reported, proc.stdout


def audit_ndjson_export(export_path: Path, expected_thms: tuple[str, ...]) -> dict[str, object]:
    names: dict[int, str] = {0: ""}
    axioms: set[str] = set()
    found_thms: set[str] = set()
    decl_counts: dict[str, int] = {}
    digest = hashlib.sha256()

    with export_path.open("rb") as stream:
        header = stream.readline()
        if not header:
            raise RuntimeError("Empty leanexport output")
        digest.update(header)
        meta = json.loads(header)["meta"]
        line_count = 1
        for raw_line in stream:
            line_count += 1
            digest.update(raw_line)
            if raw_line.startswith(b'{"in":'):
                record = json.loads(raw_line)
                part = record.get("str") or record["num"]
                atom = part["str"] if "str" in part else str(part["i"] if "i" in part else part.get("num"))
                prefix = names[part["pre"]]
                names[record["in"]] = f"{prefix}.{atom}" if prefix else atom
                continue
            record = json.loads(raw_line)
            if "axiom" in record:
                ax_name = names[record["axiom"]["name"]]
                if ax_name not in ALLOWED_AXIOMS:
                    raise RuntimeError(f"Unpermitted axiom in NDJSON export: {ax_name}")
                axioms.add(ax_name)
                decl_counts["axiom"] = decl_counts.get("axiom", 0) + 1
            elif "thm" in record:
                thm = record["thm"]
                thm_name = names[thm["name"]]
                if thm_name in expected_thms:
                    if "type" not in thm or "value" not in thm:
                        raise RuntimeError(f"Exported theorem {thm_name} missing type or proof term")
                    found_thms.add(thm_name)
                decl_counts["thm"] = decl_counts.get("thm", 0) + 1
            else:
                for key in ("def", "opaque", "inductive", "ctor", "rec", "quot"):
                    if key in record:
                        decl_counts[key] = decl_counts.get(key, 0) + 1
                        break

    missing = set(expected_thms) - found_thms
    if missing:
        raise RuntimeError(f"Missing target theorems in NDJSON export: {sorted(missing)}")

    return {
        "lean_githash": meta["lean"]["githash"],
        "lean_version": meta["lean"].get("version"),
        "bytes": export_path.stat().st_size,
        "lines": line_count,
        "sha256": digest.hexdigest(),
        "axioms": sorted(axioms),
        "targets": sorted(found_thms),
        "decl_counts": decl_counts,
        "total_exported_decls": sum(decl_counts.values()),
    }


def write_gzip_archive(src: Path, dest: Path) -> str:
    dest.parent.mkdir(parents=True, exist_ok=True)
    h = hashlib.sha256()
    with src.open("rb") as inp, dest.open("wb") as out:
        with gzip.GzipFile(filename="", mode="wb", fileobj=out, mtime=0, compresslevel=5) as gz:
            while chunk := inp.read(1 << 20):
                gz.write(chunk)
    with dest.open("rb") as out:
        while chunk := out.read(1 << 20):
            h.update(chunk)
    return h.hexdigest()


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--static-only", action="store_true",
                        help="Check source, pins, imports and exports without invoking Lean binaries")
    parser.add_argument("--skip-build", action="store_true")
    parser.add_argument("--fresh", action="store_true")
    parser.add_argument("--allow-missing-nanoda", action="store_true")
    parser.add_argument("--threads", type=int, default=8)
    parser.add_argument("--archive", type=Path)
    parser.add_argument("--json-out", type=Path)
    parser.add_argument("--report-out", type=Path)
    return parser.parse_args()


def main() -> int:
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    args = parse_args()
    root = Path(__file__).resolve().parent
    t0 = time.monotonic()
    log_lines: list[str] = []

    def emit(msg: str) -> None:
        print(msg, flush=True)
        log_lines.append(msg)

    digest = source_digest(root)
    harness_sha256 = hashlib.sha256(Path(__file__).resolve().read_bytes()).hexdigest()
    file_count, total_lines = scan_sources(root)
    emit(f"[1/6] Source audit OK: {file_count} files, {total_lines} lines, 0 forbidden constructs, "
         f"{len(HEADLINE_NAMES)} closed SpecGate theorems + {len(HEADLINE_NAMES)} rfl readbacks + verified_bundle")
    emit(f"Source SHA-256: {digest}")
    emit(f"Harness SHA-256 (check_lean.py): {harness_sha256}")

    if args.static_only:
        emit(f"STATIC ONLY: {len(EXPORT_TARGETS)} registered targets. No elaboration or kernel replay.")
        if args.json_out:
            args.json_out.parent.mkdir(parents=True, exist_ok=True)
            args.json_out.write_text(json.dumps(dict(
                mode="static-only", source_sha256=digest, file_count=file_count,
                total_lines=total_lines, targets=EXPORT_TARGETS
            ), indent=2) + "\n", encoding="utf-8")
        if args.report_out:
            args.report_out.parent.mkdir(parents=True, exist_ok=True)
            args.report_out.write_text("\n".join(log_lines) + "\n", encoding="utf-8")
        return 0

    if sys.platform == "darwin":
        raise RuntimeError("Run the build and proof replay on the remote Colab node. Use --static-only locally.")

    env = build_base_env()
    bins = resolve_lake_binaries(root, env)
    for required in ("lean", "leanexport", "leanchecker", "leanchecker-paranoid"):
        if required not in bins:
            raise FileNotFoundError(f"Required Lean binary `{required}` not found in `lake env`")

    k1_out = ""
    if args.skip_build:
        emit("[2/6] Build skipped (--skip-build)")
    else:
        k1_out = run_checked([str(bins["lake"]), "--wfail", "build", "SuperquadVolLB"], root, env, "lake --wfail build")
        emit("[2/6] K1 `lake --wfail build SuperquadVolLB` exited 0 (0 errors, 0 warnings)")

    axioms_map, raw_axioms = check_print_axioms(root, env, bins["lake"])
    emit(f"[3/6] `#print axioms` OK across ALL {len(AXIOM_CHECK_TARGETS)} targets (strictly ⊆ [Classical.choice, Quot.sound, propext]):")
    for name in AXIOM_CHECK_TARGETS:
        emit(f"      - {name}: {axioms_map[name]}")

    comp_out = check_computability_and_eval(root, env, bins["lake"])
    emit(f"      Firewall elaboration + canonical gate `isDefEq` + computability (`env.contains` & `isNoncomputable == false` on {len(COMPUTABLE_ROUTINES)} routines) + exact-line `#eval` OK:")
    for line in comp_out.splitlines():
        emit(f"        {line}")

    binary_sha256 = {
        name: hashlib.sha256(path.resolve().read_bytes()).hexdigest()
        for name, path in sorted(bins.items())
    }
    harness_sha256 = hashlib.sha256(Path(__file__).resolve().read_bytes()).hexdigest()

    report: dict[str, object] = {
        "file_count": file_count,
        "source_sha256": digest,
        "check_lean_py_sha256": harness_sha256,
        "platform": platform.platform(),
        "python_version": sys.version.split()[0],
        "binary_sha256": binary_sha256,
        "headline_gate_count": len(HEADLINE_NAMES),
        "targets": EXPORT_TARGETS,
        "computable_routines": COMPUTABLE_ROUTINES,
        "computability_and_eval": comp_out,
        "build_ran": not args.skip_build,
        "fresh_flag": bool(args.fresh),
        "k1_build_stdout": k1_out.strip(),
        "total_lines": total_lines,
        "axioms": axioms_map,
        "raw_print_axioms": raw_axioms.strip(),
    }

    with tempfile.TemporaryDirectory(prefix="superquad-vol-lb-lean-") as tmp:
        workdir = Path(tmp)
        ndjson_path = workdir / "superquad_vol_lb_export.ndjson"
        with ndjson_path.open("wb") as out:
            subprocess.run(
                [str(bins["lake"]), "env", str(bins["leanexport"]), MAIN_MODULE, "--", *EXPORT_TARGETS],
                cwd=root,
                env=env,
                stdout=out,
                check=True,
            )
        summary = audit_ndjson_export(ndjson_path, EXPORT_TARGETS)
        report["export"] = summary
        emit(
            "[4/6] `leanexport` OK: "
            f"{summary['bytes']} bytes, {summary['lines']} lines, "
            f"{summary['total_exported_decls']} exported records (before inductive expansion), "
            f"axioms={summary['axioms']}, sha256={summary['sha256']}"
        )

        lc_out = run_checked(
            [str(bins["leanchecker"]), "--from-export", str(ndjson_path)],
            root,
            env,
            "leanchecker --from-export",
        )
        lc_line = lc_out.strip().splitlines()[-1] if lc_out.strip() else "exit 0"
        emit(f"[5/6] K2 `leanchecker --from-export`: {lc_line}")
        report["leanchecker_from_export"] = lc_line

        lcp_out = run_checked(
            [str(bins["leanchecker-paranoid"]), "--from-export", str(ndjson_path)],
            root,
            env,
            "leanchecker-paranoid --from-export",
        )
        lcp_line = lcp_out.strip().splitlines()[-1] if lcp_out.strip() else "exit 0"
        emit(f"      K3 `leanchecker-paranoid --from-export`: {lcp_line}")
        report["leanchecker_paranoid_from_export"] = lcp_line

        if args.fresh:
            run_checked(
                [str(bins["lake"]), "env", str(bins["leanchecker"]), "--fresh", MAIN_MODULE],
                root,
                env,
                "lake env leanchecker --fresh",
            )
            emit(f"      `lake env leanchecker --fresh {MAIN_MODULE}`: exit 0")
            report["leanchecker_fresh"] = "exit 0"

        if "nanoda_bin" in bins:
            cfg_path = workdir / "nanoda_config.json"
            cfg_path.write_text(
                json.dumps(
                    {
                        "export_file_path": str(ndjson_path),
                        "permitted_axioms": sorted(ALLOWED_AXIOMS),
                        "unpermitted_axiom_hard_error": True,
                        "nat_extension": True,
                        "string_extension": True,
                        "pp_to_stdout": True,
                        "print_success_message": True,
                        "num_threads": args.threads,
                    },
                    indent=2,
                ),
                encoding="utf-8",
            )
            nanoda_out = run_checked([str(bins["nanoda_bin"]), str(cfg_path)], root, env, "nanoda_bin")
            last_line = nanoda_out.strip().splitlines()[-1] if nanoda_out.strip() else "exit 0"
            emit(f"[6/6] K4 `nanoda_bin`: {last_line}")
            report["nanoda_bin"] = last_line
            report["nanoda_stdout"] = nanoda_out.strip()
        elif args.allow_missing_nanoda:
            emit("[6/6] `nanoda_bin` skipped (--allow-missing-nanoda)")
        else:
            raise FileNotFoundError("`nanoda_bin` not found in `lake env`")

        if args.archive:
            gz_sha = write_gzip_archive(ndjson_path, args.archive.resolve())
            emit(f"      Wrote archive {args.archive} (sha256={gz_sha})")
            report["archive_sha256"] = gz_sha

    elapsed = time.monotonic() - t0
    report["elapsed_seconds"] = round(elapsed, 2)
    require(digest == source_digest(root), "Project inputs changed during the audit")
    full = not args.skip_build and "nanoda_bin" in report and "leanchecker_paranoid_from_export" in report
    report["mode"] = "full-4k-replay" if full else "partial-replay"
    emit(f"ALL 4/4 VERIFICATION CHECKS PASSED in {elapsed:.1f}s" if full else
         f"PARTIAL REPLAY finished in {elapsed:.1f}s.")
    if args.json_out:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    if args.report_out:
        args.report_out.parent.mkdir(parents=True, exist_ok=True)
        full_text = "\n".join(log_lines) + "\n\n--- RAW #print axioms ---\n" + raw_axioms.strip() + "\n"
        args.report_out.write_text(full_text, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
