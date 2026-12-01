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
warning. Every new theorem on an added line is compared in the same way with the theorems of the library:
one whose statement (`block_key` of scripts/tasks.py: the text after the name up to the `:=` that starts
the proof, a `let`/`have` inside the statement included, docstring and whitespace removed; statements shorter than 20 characters are not compared) is that of another
theorem is printed as a warning; the two may still differ through the `variable` and `open` lines of
their files. Warnings never fail the check: a match may be intended (a variant, an instance of a general
notion), but it should be a choice, named in the docstring. The comparison is bounded (the library index,
about 10 s, is given 300 s) and an error in it is a note, never a failure. Exit 0 = pass, 1 = no
`Reuses:` line.
"""
from __future__ import annotations

import argparse
import pathlib
import re
import subprocess
import sys
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import proof_task_check as ptc  # noqa: E402
import tasks as T  # noqa: E402

REUSES = re.compile(r"^\s*Reuses:\s*(?P<what>.*\S)\s*$", re.M | re.I)
NONE = re.compile(r"^none\b", re.I)
SEARCHED = re.compile(r"^none\s*\(\s*searched:\s*[^)\s][^)]*\)", re.I)
MIN_SIGNATURE = 12
MIN_STATEMENT = 20  # shorter statements (`: True`, `(n : ℕ) : n = n`) are too generic to compare
BUDGET = 300  # seconds for the library index; the whole library takes about 10 s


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


def restated_theorems(decls, new):
    """Warnings for each new theorem whose statement (`statement_key`: the text after the name up to
    `:=`, docstring and whitespace removed) is that of another theorem of the library. Statements
    shorter than MIN_STATEMENT characters are not compared. Two theorems with the same text can still
    differ through the `variable` and `open` lines of their files, so this is a pointer, not a proof."""
    by_key = {}
    for d in decls:
        if d["kind"] == "theorem" and len(d["key"]) >= MIN_STATEMENT:
            by_key.setdefault(d["key"], []).append(d)
    out = []
    for n in new:
        for d in by_key.get(n["key"], []) if len(n["key"]) >= MIN_STATEMENT else []:
            if d["name"] != n["name"] or d["file"] != n["file"]:
                out.append(f"{n['file']}:{n['line']}: new theorem {n['name']} restates "
                           f"{d['name']} ({d['file']}:{d['line']}): the same statement")
    return out


def new_declarations(root, base, head, files):
    """(the library's declarations, the definitions and the theorems on lines the diff adds)."""
    decls = T.library_declarations(root)
    added = {f: added_lines(root, base, head, f) for f in files}
    new = [d for d in decls if d["file"] in added and d["line"] in added[d["file"]]]
    return decls, [d for d in new if d["kind"] == "def"], [d for d in new if d["kind"] == "theorem"]


def warnings(root, base, head, files, budget=BUDGET):
    """The advisory warnings (look-alike definitions, restated theorems) and the counts. Never raises:
    a failure or a run over `budget` seconds becomes a note, since these warnings never fail the check."""
    t0 = time.monotonic()
    try:
        decls, defs, thms = new_declarations(root, base, head, files)
        if time.monotonic() - t0 > budget:
            return [f"note: the library index took more than {budget} s; definitions and theorems not compared"], 0, 0
        return similar_definitions(decls, defs) + restated_theorems(decls, thms), len(defs), len(thms)
    except Exception as e:  # advisory: report and go on
        return [f"note: definitions and theorems not compared ({type(e).__name__}: {e})"], 0, 0


def run(root, base, head, body=None, outside=False):
    files = [f for f in changed_files(root, base, head) if f.startswith("Lightlike/") and f.endswith(".lean")]
    if not files:
        print("reuse check: no Lean file under Lightlike/ changed; nothing to check")
        return 0
    ws, ndefs, nthms = warnings(root, base, head, [f for f in files if (root / f).exists()])
    for w in ws:
        print(w if w.startswith("note:") else "warning: " + w)
    counts = f"{ndefs} new definitions, {nthms} new theorems compared"
    if body is None:
        print(f"reuse check: {counts} (no pull request body given)")
        return 0
    p = body_problem(body, files)
    if p and outside:
        print(f"warning: {p} (a pull request from a fork: not required)")
        p = None
    if p:
        print("error:", p)
    print(f"reuse check: {'FAILED' if p else 'OK'} ({len(files)} Lean files, {counts})")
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
    old = [dict(name="Lightlike.A.add_comm'", kind="theorem", file="Lightlike/A.lean", line=2, key="(abc:ℕ)(h:a≤b):a+(b-a)+c=b+c:="),
           dict(name="Lightlike.A.trivial'", kind="theorem", file="Lightlike/A.lean", line=4, key=":True")]
    fresh = [dict(name="Lightlike.C.my_comm", kind="theorem", file="Lightlike/C.lean", line=2, key="(abc:ℕ)(h:a≤b):a+(b-a)+c=b+c:="),
             dict(name="Lightlike.C.my_triv", kind="theorem", file="Lightlike/C.lean", line=4, key=":True"),
             dict(name="Lightlike.C.other", kind="theorem", file="Lightlike/C.lean", line=6, key="(abc:ℕ)(h:a≤b):a*(b-a)+c=b+c:=")]
    w = restated_theorems(old + fresh, fresh)
    ok = len(w) == 1 and "restates Lightlike.A.add_comm'" in w[0]
    fails += not ok
    print(f"  {'ok  ' if ok else 'FAIL'} planted: a new theorem restating an existing one; short and different statements pass ({len(w)} warnings)")
    fails += fixture()
    print(f"reuse_check selftest: {'OK' if not fails else 'FAILED'}")
    return 1 if fails else 0


def fixture():
    """End to end on a throwaway repository: a commit that adds a theorem restating an existing one, in
    another namespace and file, gets one warning and still passes; the check reads the diff, not the tree."""
    def sh(root, *a):
        subprocess.run(["git", "-C", str(root), *a], check=True, capture_output=True)
    lean = ".lean"
    with tempfile.TemporaryDirectory() as d:
        root = pathlib.Path(d)
        (root / "Lightlike/A").mkdir(parents=True)
        (root / ("Lightlike/A/Basic" + lean)).write_text(
            "namespace Lightlike.A\n\n/-- Old. -/\ntheorem old_comm (a b c : ℕ) (h : a ≤ b) : a + (b - a) + c = b + c := by omega\n\n"
            "end Lightlike.A\n")
        sh(root, "init", "-q")
        sh(root, "-c", "user.name=t", "-c", "user.email=t@t", "add", "-A")
        sh(root, "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "base")
        (root / "Lightlike/B").mkdir()
        (root / ("Lightlike/B/New" + lean)).write_text(
            "namespace Lightlike.B\n\n/-- New. -/\ntheorem new_comm (a b c : ℕ) (h : a ≤ b) : a + (b - a) + c = b + c := by\n  omega\n\n"
            "/-- Different. -/\ntheorem new_mul (a b c : ℕ) (h : a ≤ b) : a * (b - a) + c = a * b - a * a + c := by\n  simp [Nat.mul_sub]\n\nend Lightlike.B\n")
        sh(root, "-c", "user.name=t", "-c", "user.email=t@t", "add", "-A")
        sh(root, "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "head")
        T._LIBRARY.pop(root, None)
        import io, contextlib
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = run(root, "HEAD~1", "HEAD", "Reuses: none (searched: commutativity)\n")
        out = buf.getvalue()
        ok = (rc == 0 and out.count("restates") == 1 and "new_comm restates Lightlike.A.old_comm" in out
              and "2 new theorems compared" in out)
    print(f"  {'ok  ' if ok else 'FAIL'} fixture: a commit restating a theorem gets one warning and passes")
    return 0 if ok else 1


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
