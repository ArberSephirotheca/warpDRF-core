#!/usr/bin/env python3
"""Checks on the sources that the Lean compiler does not make. Run by check.sh.

  registered  every file of WarpDRF/ is imported by WarpDRF.lean, so that
              `lake build` builds it and Audit.lean audits it
  restated    every theorem whose axioms Audit.lean prints is restated in
              Statements.lean and proved there by the theorem itself
  rocq        every declaration of ../src/Warp/<File>.v has a Lean
              declaration of the same name in WarpDRF/<File>.lean; the
              exceptions are in rocq-exceptions.txt, each with its reason

Standard library only.
"""
import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROCQ = HERE.parent / "src" / "Warp"
problems = []


def problem(check, text):
    problems.append(f"{check}: {text}")


def strip_comments(text, open_, close):
    """Remove nested block comments."""
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith(open_, i):
            depth += 1
            i += len(open_)
        elif depth and text.startswith(close, i):
            depth -= 1
            i += len(close)
        else:
            if not depth:
                out.append(text[i])
            i += 1
    return "".join(out)


# ---- registered ------------------------------------------------------------
root = (HERE / "WarpDRF.lean").read_text()
imported = set(re.findall(r"^import WarpDRF\.(\w+)\s*$", root, re.M))
files = {p.stem for p in (HERE / "WarpDRF").glob("*.lean")}
for name in sorted(files - imported):
    problem("registered", f"WarpDRF/{name}.lean is not imported by WarpDRF.lean")
for name in sorted(imported - files):
    problem("registered", f"WarpDRF.lean imports WarpDRF.{name}, which is not a file")

# ---- restated --------------------------------------------------------------
audited = re.findall(r"^#print axioms WarpDRF\.([\w.]+)\s*$", (HERE / "Audit.lean").read_text(), re.M)
statements = strip_comments((HERE / "Statements.lean").read_text(), "/-", "-/")
if not audited:
    problem("restated", "Audit.lean prints the axioms of no theorem")
for name in audited:
    # `theorem NAME ... :=\n  WarpDRF.NAME` followed by arguments or the end of the term
    body = re.search(
        r"^theorem " + re.escape(name) + r"\b(?:(?!^theorem ).)*?:=\s*WarpDRF\." + re.escape(name) + r"\b",
        statements, re.M | re.S)
    if not body:
        problem("restated", f"{name} is audited and not restated in Statements.lean")

# ---- rocq ------------------------------------------------------------------
DECL = re.compile(
    r"^\s*(Definition|Fixpoint|Lemma|Theorem|Corollary|Inductive|Record|Example|Ltac)\s+([A-Za-z_][\w']*)", re.M)
LEAN_DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*"
    r"(?:theorem|def|abbrev|inductive|structure|instance|class)\s+«?([A-Za-z_][\w'.]*)»?", re.M)


def spellings(name):
    """How a Rocq name may be written in Lean: as it is, or as a type name."""
    yield name
    yield name[:1].upper() + name[1:]
    yield "".join(part[:1].upper() + part[1:] for part in name.split("_"))


def normal(name):
    return name.replace("_", "").lower()


def lean_declarations(stem):
    path = HERE / "WarpDRF" / f"{stem}.lean"
    if not path.exists():
        return None
    return {m.group(1).split(".")[-1]
            for m in LEAN_DECL.finditer(strip_comments(path.read_text(), "/-", "-/"))}


# rocq-exceptions.txt: `File.name moved LeanFile` or `File.name none reason ...`
exceptions = {}
for n, line in enumerate((HERE / "rocq-exceptions.txt").read_text().splitlines(), 1):
    fields = line.split()
    if not fields or fields[0].startswith("#"):
        continue
    if len(fields) < 3 or fields[1] not in ("moved", "none"):
        problem("rocq", f"rocq-exceptions.txt:{n}: expected `File.name moved LeanFile` or `File.name none reason`")
        continue
    exceptions[fields[0]] = [fields[1], fields[2], False]

if not ROCQ.is_dir():
    problem("rocq", f"{ROCQ} is missing")
else:
    for v in sorted(ROCQ.glob("*.v")):
        declared = lean_declarations(v.stem)
        if declared is None:
            problem("rocq", f"{v.name} has no WarpDRF/{v.stem}.lean")
            continue
        for m in DECL.finditer(strip_comments(v.read_text(), "(*", "*)")):
            kind, name = m.group(1), m.group(2)
            key = f"{v.stem}.{name}"
            found = any(s in declared for s in spellings(name)) or \
                kind in ("Inductive", "Record") and normal(name) in {normal(d) for d in declared}
            if key not in exceptions:
                if not found:
                    problem("rocq", f"{kind} {name} of {v.name} has no declaration in WarpDRF/{v.stem}.lean")
                continue
            how, where, _ = exceptions[key]
            exceptions[key][2] = True
            if found:
                problem("rocq", f"{key} is in rocq-exceptions.txt and has a declaration in WarpDRF/{v.stem}.lean")
            elif how == "moved" and name not in (lean_declarations(where) or set()):
                problem("rocq", f"{key} is said to be in WarpDRF/{where}.lean and is not")
    for key, (_, _, used) in exceptions.items():
        if not used:
            problem("rocq", f"rocq-exceptions.txt lists {key}, which is not a declaration of src/Warp")

for p in problems:
    print(p)
if problems:
    sys.exit(f"checks.py: {len(problems)} problem(s)")
print(f"checks.py: ok ({len(files)} files registered, {len(audited)} theorems restated, "
      f"src/Warp matched with {len(exceptions)} exceptions)")
