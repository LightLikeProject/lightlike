#!/usr/bin/env python3
"""A Lean pull request says what it reuses; a new definition that looks like an existing one is flagged.

    python3 -I scripts/reuse_check.py --base <ref> --head <ref> --body-file pr_body.txt [--outside]
    python3 -I scripts/reuse_check.py --base origin/main --head HEAD          (definitions only, no body)
    python3 -I scripts/reuse_check.py --selftest

Before building, an author searches the library (docs/methods.md, the area's API-map.md,
docs/RESULTS.md), Mathlib and Physlib, and names what was found. A pull request that changes a Lean
file under Lightlike/ carries, outside HTML comments, a line

    Reuses: <library results and methods it builds on>
    Reuses: none (searched: <the search terms>)

A pull request without one fails, unless it is a proof-task pull request (its `Task:` line names one
proof task, `T-<milestone>-P<n>`, whose file is the one changed) or comes from a fork (`--outside`:
an outside contributor's pull request, where a missing line is only a warning). `none` needs its
search terms.

Every new definition (def, abbrev, structure, class, inductive) on an added line under Lightlike/
is compared with the definitions of the library at the head: one with the same last name component
in another namespace, or with the same signature (the text after the name up to `:=` or `where`,
whitespace removed; signatures shorter than 12 characters are not compared), is printed as a
warning. Warnings never fail the check: a match may be intended (a variant, an instance of a general
notion), but it should be a choice, named in the docstring. Exit 0 = pass, 1 = no `Reuses:` line.
"""
from __future__ import annotations

import argparse
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import proof_task_check as ptc  # noqa: E402
import tasks as T  # noqa: E402

REUSES = re.compile(r"^\s*Reuses:\s*(?P<what>.*\S)\s*$", re.M | re.I)
NONE = re.compile(r"^none\b", re.I)
SEARCHED = re.compile(r"^none\s*\(\s*searched:\s*[^)\s][^)]*\)", re.I)
MIN_SIGNATURE = 12


def git(root, *args):
    return subprocess.run(["git", "-C", str(root), *args], check=True, capture_output=True, text=True).stdout


def changed_files(root, base, head):
    return [l for l in git(root, "diff", "--name-only", f"{base}...{head}").splitlines() if l]


def added_lines(root, base, head, path):
    """Line numbers (1-based, at the head) of the lines the diff adds to `path`."""
    out, lines = git(root, "diff", "-U0", f"{base}...{head}", "--", path), set()
    for m in re.finditer(r"^@@ -\S+ \+(\d+)(?:,(\d+))? @@", out, re.M):
        start, n = int(m.group(1)), int(m.group(2) or 1)
        lines.update(range(start, start + n))
    return lines


def body_problem(body, files):
    """None if the body names what the pull request reuses (or need not), else the problem."""
    text = re.sub(r"<!--.*?-->", "", body or "", flags=re.S)
    tid = ptc.task_from_body(text)
    if tid and re.fullmatch(r"T-[A-Za-z0-9]+-P\d+", tid):
        return None  # a proof task: the statement is locked, the proof is the contribution
    lines = [m.group("what") for m in REUSES.finditer(text)]
    if not lines:
        return ("no `Reuses:` line: name the library results and methods the change builds on "
                "(docs/methods.md, the area's API-map.md), or write `Reuses: none (searched: <terms>)`")
    if all(NONE.match(w) and not SEARCHED.match(w) for w in lines):
        return "`Reuses: none` needs the search terms: `Reuses: none (searched: <terms>)`"
    return None


def similar_definitions(decls, new):
    """Warnings for each new definition: same last name component elsewhere, or same signature."""
    by_short, by_key = {}, {}
    for d in decls:
        if d["kind"] != "def":
            continue
        by_short.setdefault(d["name"].rsplit(".", 1)[-1], []).append(d)
        if len(d["key"]) >= MIN_SIGNATURE:
            by_key.setdefault(d["key"], []).append(d)
    out = []
    for n in new:
        short = n["name"].rsplit(".", 1)[-1]
        same = [d for d in by_short.get(short, []) if d["name"] != n["name"]]
        sig = [d for d in by_key.get(n["key"], []) if d["name"] != n["name"]] if len(n["key"]) >= MIN_SIGNATURE else []
        for d in same:
            out.append(f"{n['file']}:{n['line']}: new definition {n['name']} has the name of "
                       f"{d['name']} ({d['file']}:{d['line']})")
        for d in sig:
            if d not in same:
                out.append(f"{n['file']}:{n['line']}: new definition {n['name']} has the signature of "
                           f"{d['name']} ({d['file']}:{d['line']})")
    return out


def new_definitions(root, base, head, files):
    decls = T.library_declarations(root)
    added = {f: added_lines(root, base, head, f) for f in files}
    return decls, [d for d in decls if d["kind"] == "def" and d["file"] in added and d["line"] in added[d["file"]]]


def run(root, base, head, body=None, outside=False):
    files = [f for f in changed_files(root, base, head) if f.startswith("Lightlike/") and f.endswith(".lean")]
    if not files:
        print("reuse check: no Lean file under Lightlike/ changed; nothing to check")
        return 0
    decls, new = new_definitions(root, base, head, [f for f in files if (root / f).exists()])
    for w in similar_definitions(decls, new):
        print("warning:", w)
    if body is None:
        print(f"reuse check: {len(new)} new definitions compared (no pull request body given)")
        return 0
    p = body_problem(body, files)
    if p and outside:
        print(f"warning: {p} (a pull request from a fork: not required)")
        p = None
    if p:
        print("error:", p)
    print(f"reuse check: {'FAILED' if p else 'OK'} ({len(files)} Lean files, {len(new)} new definitions)")
    return 1 if p else 0


def selftest():
    fails = 0
    cases = [("planted: Lean change without a Reuses line", "Summary.\n", 1),
             ("Reuses line with results", "Reuses: kerrS_pos (Lightlike/GR/Kerr.lean), Mathlib Real.sqrt_sq\n", 0),
             ("Reuses none with search terms", "Reuses: none (searched: Kerr g_tt, Boyer-Lindquist)\n", 0),
             ("planted: Reuses none without search terms", "Reuses: none\n", 1),
             ("planted: Reuses line only inside an HTML comment", "<!-- Reuses: x -->\n", 1),
             ("proof-task pull request is exempt", "Task: T-GE6-P3\n", 0)]
    for label, body, want in cases:
        got = 1 if body_problem(body, ["Lightlike/X.lean"]) else 0
        ok = got == want
        fails += not ok
        print(f"  {'ok  ' if ok else 'FAIL'} {label}")
    lib = [dict(name="Lightlike.A.foo", kind="def", file="Lightlike/A.lean", line=3, key="(x:ℝ)(y:ℝ):ℝ"),
           dict(name="Lightlike.B.bar", kind="def", file="Lightlike/B.lean", line=5, key="(n:ℕ)(m:ℕ):Set(Fin n)")]
    new = [dict(name="Lightlike.C.foo", kind="def", file="Lightlike/C.lean", line=1, key="(k:ℕ):ℕ"),
           dict(name="Lightlike.C.baz", kind="def", file="Lightlike/C.lean", line=4, key="(n:ℕ)(m:ℕ):Set(Fin n)"),
           dict(name="Lightlike.C.qux", kind="def", file="Lightlike/C.lean", line=7, key="(z:ℂ):ℂ→ℂ→Prop")]
    w = similar_definitions(lib + new, new)
    ok = len(w) == 2 and "has the name of Lightlike.A.foo" in w[0] and "signature of Lightlike.B.bar" in w[1]
    fails += not ok
    print(f"  {'ok  ' if ok else 'FAIL'} planted: a new definition with an existing name, one with an existing signature ({len(w)} warnings)")
    print(f"reuse_check selftest: {'OK' if not fails else 'FAILED'}")
    return 1 if fails else 0


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--base")
    ap.add_argument("--head", default="HEAD")
    ap.add_argument("--body-file")
    ap.add_argument("--outside", action="store_true", help="a pull request from a fork")
    ap.add_argument("--selftest", action="store_true")
    a = ap.parse_args(argv)
    if a.selftest:
        return selftest()
    if not a.base:
        ap.error("--base is required")
    body = pathlib.Path(a.body_file).read_text() if a.body_file else None
    return run(ROOT, a.base, a.head, body, a.outside)


if __name__ == "__main__":
    sys.exit(main())
