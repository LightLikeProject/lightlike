#!/usr/bin/env python3
"""A proven proof task becomes part of the library: promoted, or marked as a duplicate.

    python3 -I scripts/promote_tasks.py status              every proven proof task and its state
    python3 -I scripts/promote_tasks.py check               fail if one is neither promoted nor a duplicate
    python3 -I scripts/promote_tasks.py promote T-GE6-P1 --name Lightlike.kerrMetric_tt_eq
                         [--file Lightlike/GR/KerrHorizon.lean] [--contributor <GitHub handle>] [--dry-run]
    python3 -I scripts/promote_tasks.py duplicate T-GE6-P7 LL-0270     (or a catalogued declaration)
    python3 -I scripts/promote_tasks.py duplicate T-CS2-P1 Lightlike.CausalSets.myrheimMeyer_eq --catalogue
    python3 -I scripts/promote_tasks.py preclose T-SF10-P2 [--timeout 300]
    python3 -I scripts/promote_tasks.py --selftest

A proof task is proven when its declaration in `Tasks/` has no sorry (`tasks.py`); the forbidden
constructs and the axioms are checked by CI on its pull request. A proven task is then

  promoted   the library (Lightlike/) has a theorem with the task's statement (the same text, keyword,
             name and docstring aside), proven and catalogued as `proven` in docs/results.yaml. The task
             file keeps its locked statement; its proof becomes a reference to the library theorem.
             The library theorem needs a name of its own: the task file imports the library and
             declares the task's name, so the two cannot share it. Computed, nothing to record.
  duplicate  the library had the result before the task was proven (in another form, or under another
             name): its entry in docs/tasks/decomposition.yaml carries `duplicate_of:` with the LL ID,
             or a declaration catalogued in docs/results.yaml; tasks.yaml shows the LL ID. Nothing is
             copied into the library.

`check` is the CI step: it fails while a proven task is in neither state, so a batch carries the
promotion or the mark of every proven task (see `strict`: on a proof-task pull request, which
may change only its task file and merges by itself, a pending task is a warning).

`promote` does the mechanical part of a promotion, on the working tree:
  * appends the task's docstring, statement and proof to a library file (default: the task file's
    import that imports all its other imports), inside a `section` that repeats the task file's
    `open` and `variable` lines, under `--name` (in the task's namespace or one below it);
  * replaces the task's proof by `exact <name> <explicit arguments>`;
  * adds a draft entry to the pending registry file in docs/results.d/ (`PROMOTED`; title, decls, file, area; status proven,
    review kernel-checked; tier, and the sources of the milestone that the task's title cites, from
    docs/tasks/sources.yaml; `contributor` with --contributor) and the declaration to the area's
    API map (to the file's entry, or a new entry with a sentence that cites it).
Then build the library file and the task file and run the gate; check the docstring, which the task
wrote for a proof task (a note on the lock, for example, may not fit the library).

`duplicate` writes the mark into docs/tasks/decomposition.yaml, after checking that it names a
proven entry of the registry. With --catalogue the mark is a library theorem without an entry: its
draft entry (as for `promote`, with a note that the task follows from it) and API-map citation are
added first.

`preclose` is run before a new task is published (`tasks.py lock` runs it): it tries to close the
statement from the library, with `exact?` and with `apply` of every proven, catalogued declaration of
the task's area, in a temporary copy of the task file, within --timeout seconds and a finite
heartbeat limit. Exit 0: nothing closed it; exit 1: it closes (do not publish the task; mark it a
duplicate of what closed it); exit 2: Lean could not be run (no build). It needs the library built.
"""
from __future__ import annotations

import argparse
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import textwrap

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import leansrc  # noqa: E402
import proof_task_check as ptc  # noqa: E402
import tasks as T  # noqa: E402

DECOMP = "docs/tasks/decomposition.yaml"
SOURCES = "docs/tasks/sources.yaml"
# File suffixes kept apart from names, so that the example names of the docstrings and the self-test
# are not read as paths of the repository by scripts/doc_refs_check.py.
LEAN, MD, YAML = ".lean", ".md", ".yaml"
API_MAP = "API-map" + MD
PROMOTED = "docs/results.d/promoted" + YAML
HANDLE = re.compile(r"[A-Za-z0-9](?:[A-Za-z0-9]|-(?=[A-Za-z0-9])){0,38}")  # a GitHub user name
PREAMBLE = re.compile(r"^(open|variable|universe|set_option|noncomputable section|section|namespace|end)\b")


def load(root):
    cfg, ms, tasks = T.build(root)
    return cfg, {t["id"]: t for t in tasks}


# --- status and check ---------------------------------------------------------------------------

def cmd_status(root=ROOT, only_pending=False):
    cfg, by = load(root)
    state = T.promotion_state(list(by.values()))
    for p in cfg["promotion_problems"]:
        print("error:", p)
    for tid, st in state.items():
        t = by[tid]
        if only_pending and st != "pending":
            continue
        what = t.get("duplicate_of") if st == "duplicate" else t.get("promoted_to") if st == "promoted" else ""
        if t.get("partial"):
            what += f" (partial: {t['partial']} is narrower than its source; the task is not done)"
        print(f"{tid:12} {st:9} {what}")
    return state, cfg["promotion_problems"]


def strict(env=None):
    """Whether a pending task fails the check here. It does in the local gate (the batch's gate
    included), on a push to main or a run on demand, and on a pull request from an integration
    branch (a batch). It does not on any other pull request or in the merge queue: a proof-task pull
    request may change only its task file, so it cannot carry the promotion of the task it proves,
    and it merges by itself; the next batch promotes it, and main fails the check until then."""
    env = os.environ if env is None else env
    if env.get("GITHUB_ACTIONS") != "true":
        return True
    event = env.get("GITHUB_EVENT_NAME", "")
    if event == "pull_request":
        return env.get("GITHUB_HEAD_REF", "").startswith("integration/")
    return event not in ("merge_group", "pull_request_target")


def cmd_check(root=ROOT, env=None):
    cfg, by = load(root)
    state = T.promotion_state(list(by.values()))
    pend = [i for i, s in state.items() if s == "pending"]
    hard = strict(env)
    for p in cfg["promotion_problems"]:
        print("error:", p)
    for i in pend:
        print(f"{'error' if hard else 'warning'}: {i} is proven ({by[i]['file']}) but neither promoted into the library nor marked "
              f"as a duplicate: run `python3 -I scripts/promote_tasks.py promote {i} --name <name>` "
              f"or `... duplicate {i} <LL id>` (docs in the script)")
    n = {s: sum(v == s for v in state.values()) for s in ("promoted", "duplicate", "pending")}
    bad = (pend and hard) or cfg["promotion_problems"]
    print(f"promotion check: {'FAILED' if bad else 'OK'} ({len(state)} proven proof tasks: "
          f"{n['promoted']} promoted, {n['duplicate']} duplicates, {n['pending']} pending"
          f"{'' if hard or not pend else '; not failing on this pull request: the next batch promotes them'})")
    return 1 if bad else 0


# --- duplicate ----------------------------------------------------------------------------------

def mark_duplicate(text, tid, mark):
    """decomposition.yaml with `duplicate_of: <mark>` in the entry of `tid` (after its `decl:` line;
    an existing mark is replaced)."""
    lines = text.split("\n")
    try:
        s = lines.index(f"  - id: {tid}")
    except ValueError:
        raise SystemExit(f"promote: {tid} has no entry in {DECOMP}")
    e = s + 1
    while e < len(lines) and lines[e].startswith("    "):
        e += 1
    block = [l for l in lines[s:e] if not l.startswith("    duplicate_of:")]
    at = next((i for i, l in enumerate(block) if l.startswith("    decl:")), len(block) - 1)
    block.insert(at + 1, f"    duplicate_of: {mark}")
    return "\n".join(lines[:s] + block + lines[e:])


def cmd_duplicate(tid, mark, catalogue=False, contributor=None, root=ROOT):
    cfg, by = load(root)
    t = by.get(tid)
    if t is None or t["kind"] != "proof":
        raise SystemExit(f"promote: {tid} is not a proof task")
    ids, decls, part = T.registry_index(root, partial=True)
    if catalogue and mark not in decls:
        import api_map
        th = [x for x in T.library_theorems(root) if x["name"] == mark and x["proven"]]
        if not th:
            raise SystemExit(f"promote: {mark} is not a proven theorem of the library")
        area = area_of(th[0]["file"])
        eid = next_draft_id(api_map.load(root))
        entry = registry_entry(t, eid, mark, th[0]["file"], area, milestone_refs(t["milestone"], t["title"], root),
                               contributor, note="The statement of a proof task follows from this theorem by one "
                               "application (the task's proof). Comparison with the source at the cited location pending.")
        pp = root / PROMOTED
        pp.parent.mkdir(exist_ok=True)
        pp.write_text((pp.read_text() if pp.exists() else "") + entry)
        amap = root / "Lightlike" / area / API_MAP
        rel = mark[len("Lightlike."):]
        if f"`{rel}`" not in amap.read_text() and f"`{mark}`" not in amap.read_text():
            amap.write_text(api_map_add(amap.read_text(), th[0]["file"], rel,
                                        t["title"][0].upper() + t["title"][1:]))
        print(f"{mark}: catalogued as {eid} in {PROMOTED}")
        ids, decls = ids | {eid}, {**decls, mark: eid}
    r = T.resolve_duplicate(mark, ids, decls)
    if r is None:
        raise SystemExit(f"promote: {mark} is neither an LL ID of the registry nor a declaration of a "
                         f"proven or partial entry; catalogue the library result first")
    p = root / DECOMP
    p.write_text(mark_duplicate(p.read_text(), tid, mark))
    print(f"{tid}: duplicate_of {mark} ({r}{', partial: the task stays not done' if r in part else ''}) in {DECOMP}")
    return 0


# --- promote ------------------------------------------------------------------------------------

def imports(path, root):
    return re.findall(r"^import\s+(\S+)", (root / path).read_text(), re.M)


def module_file(mod):
    return mod.replace(".", "/") + ".lean"


def closure(mod, root, seen=None):
    seen = set() if seen is None else seen
    for m in imports(module_file(mod), root):
        if m.startswith("Lightlike") and m not in seen and (root / module_file(m)).exists():
            seen.add(m)
            closure(m, root, seen)
    return seen


def default_target(task_file, root):
    mods = [m for m in imports(task_file, root) if m.startswith("Lightlike")]
    for m in mods:
        if all(o == m or o in closure(m, root) for o in mods):
            return module_file(m)
    return None


def preamble(before):
    """The `open`, `variable` and `universe` lines of the task file before its declaration (with
    their continuation lines), and its namespace. Anything else there (a helper definition) stops the
    promotion: the library copy would miss it."""
    code = T.blank_comments(before).split("\n")
    lines, keep, ns, cur = before.split("\n"), [], [], False
    for c, l in zip(code, lines):
        if not c.strip():
            cur = cur and bool(l.strip()) and l.startswith(" ")
            continue
        if c.startswith((" ", "\t")):
            if cur:
                keep.append(l)
            continue
        cur = False
        if c.startswith("import "):
            continue
        m = re.match(r"^namespace\s+(\S+)", c)
        if m:
            ns.append(m.group(1))
            continue
        if re.match(r"^(open|variable|universe)\b", c):
            keep.append(l)
            cur = True
            continue
        raise SystemExit(f"promote: the task file has `{l.strip()[:60]}` before its declaration; "
                         f"promote by hand")
    if len(ns) != 1:
        raise SystemExit("promote: the task file should open exactly one namespace")
    return keep, ns[0]


def binder_names(header, variables):
    """The names of the explicit arguments of the declaration: the explicit `variable` names the
    statement mentions (Lean puts them first), then its explicit binders, in order. None if one of
    them is anonymous or a pattern."""
    code = T.blank_comments(header)
    m = re.search(r"\b(?:theorem|lemma)\s+\S+", code)
    rest, out, depth, i = code[m.end():], [], 0, 0

    def group_names(g):
        names = g[1:].split(":")[0].split()
        return names if names and all(re.fullmatch(r"[^\W\d][\w'.!?₀-₉]*", n) and n != "_" for n in names) else None

    def groups(text):
        res, d, start = [], 0, None
        for j, ch in enumerate(text):
            if ch in leansrc.OPEN:
                if d == 0:
                    start = j
                d += 1
            elif ch in leansrc.CLOSE:
                d -= 1
                if d == 0 and start is not None:
                    res.append(text[start:j + 1])
            elif d == 0 and ch == ":" and text.startswith(":", j) and not text.startswith(":=", j):
                break
        return res

    used = set(re.findall(r"[^\W\d][\w'.]*", code[m.end():]))
    for v in variables:
        for g in groups(T.blank_comments(v)[len("variable"):] if v.startswith("variable") else T.blank_comments(v)):
            if g.startswith("("):
                ns = group_names(g)
                if ns is None:
                    return None
                out += [n for n in ns if n in used]
    for g in groups(rest):
        if g.startswith("("):
            ns = group_names(g)
            if ns is None:
                return None
            out += ns
    return out


def area_of(file):
    parts = pathlib.PurePosixPath(file).parts
    return parts[1] if len(parts) > 2 and parts[0] == "Lightlike" else None


def milestone_refs(mid, title, root):
    data = T.yaml_load((root / SOURCES).read_text())
    refs = ((data.get("milestones") or {}).get(mid) or {}).get("refs") or []

    def label(loc):
        m = re.search(r"\(([\d.]+[a-z]?)\)|(\d+(?:\.\d+)+)", str(loc))
        return m and (m.group(1) or m.group(2))

    hit = [r for r in refs if label(r.get("location")) and re.search(
        r"(?<![\d.])" + re.escape(label(r["location"])) + r"(?![\d])", title)]
    return hit or refs


def next_draft_id(reg):
    used = {str(e.get("id")) for e in reg}
    if "LL-XXXX" not in used and not any(u.startswith("LL-XXXX-") for u in used):
        return "LL-XXXX-a"
    letters = sorted(u[len("LL-XXXX-"):] for u in used if u.startswith("LL-XXXX-"))
    last = letters[-1] if letters else "a"
    nxt = ""
    carry = True
    for ch in reversed(last):  # a, b, ..., z, aa, ab, ...
        if carry:
            if ch == "z":
                nxt = "a" + nxt
            else:
                nxt = chr(ord(ch) + 1) + nxt
                carry = False
        else:
            nxt = ch + nxt
    if carry:  # past z: the registry's draft IDs have one letter
        raise SystemExit("promote: the draft IDs LL-XXXX-a to -z are used; let the batch number them first")
    return "LL-XXXX-" + nxt


def yaml_str(s):
    import json
    return json.dumps(s, ensure_ascii=False)


def registry_entry(t, eid, name, file, area, refs, contributor, note=None):
    lines = [f"- id: {eid}", f"  title: {yaml_str(t['title'])}", f"  area: {area}", f"  file: {file}",
             f"  decls: [{name}]", "  status: proven", f"  tier: {t['tier']}"]
    if refs:
        lines.append("  source:\n    refs:")
        for r in refs:
            fields = [f"ref: {r['ref']}", f"location: {yaml_str(r['location'])}"]
            if r.get("check"):
                fields.append(f"check: {yaml_str(r['check'])}")
            lines.append("      - {" + ", ".join(fields) + "}")
    else:
        lines.append("  source: pending")
    lines.append("  review: kernel-checked")
    if contributor:
        lines.append(f"  contributor: {contributor}")
    lines.append("  note: " + yaml_str(note or "The locked statement of a proof task, proven there and promoted "
                                       "into the library with its proof. Comparison with the source at the cited "
                                       "location pending."))
    lines.append("  since: unreleased")
    return "\n".join(lines) + "\n"


def api_map_add(text, file, rel, sentence):
    """The API map with `rel` cited: added to the entry of `file` in `## Lean References`, or as a
    new entry with `sentence [n]` at the end of `## Content (Alpha)`."""
    lines = text.split("\n")
    s = lines.index("## Lean References")
    e = next(i for i in range(s + 1, len(lines)) if lines[i].startswith("## "))
    entry = None
    nums = []
    for i in range(s + 1, e):
        m = re.match(r"^(\d+)\. (\S+) - ", lines[i])
        if m:
            nums.append(int(m.group(1)))
            if m.group(2) == file:
                entry = i
    if entry is not None:
        j = entry + 1
        while j < e and lines[j].startswith("    "):
            j += 1
        lines[j - 1] = lines[j - 1].rstrip() + f", `{rel}`"
        return "\n".join(lines)
    n = (max(nums) if nums else 0) + 1
    last = max((i for i in range(s + 1, e) if lines[i].strip()), default=s)
    lines.insert(last + 1, f"{n}. {file} - `{rel}`")
    c = lines.index("## Content (Alpha)")
    ce = next(i for i in range(c + 1, len(lines)) if lines[i].startswith("## "))
    end = max(i for i in range(c + 1, ce) if lines[i].strip())
    lines.insert(end + 1, "")
    lines.insert(end + 2, f"{sentence} [{n}].")
    return "\n".join(lines)


def cmd_promote(tid, name, file=None, contributor=None, dry=False, root=ROOT):
    import api_map
    cfg, by = load(root)
    t = by.get(tid)
    if t is None or t["kind"] != "proof" or not t.get("file"):
        raise SystemExit(f"promote: {tid} is not a proof task with a file")
    state = T.promotion_state(list(by.values())).get(tid)
    if state is None:
        raise SystemExit(f"promote: {tid} is not proven (its declaration still has a sorry)")
    if state != "pending":
        raise SystemExit(f"promote: {tid} is already {state}")
    if contributor and not HANDLE.fullmatch(contributor):
        raise SystemExit(f"promote: {contributor!r} is not a GitHub user name")
    if not name.startswith("Lightlike.") or name == t["decl"]:
        raise SystemExit("promote: --name is a full name under Lightlike, other than the task's own")
    names = {th["name"] for th in T.library_theorems(root)}
    if name in names:
        raise SystemExit(f"promote: {name} is already a theorem of the library")
    text = (root / t["file"]).read_text()
    short = t["decl"].split(".")[-1]
    before, header, proof, after = ptc.split_block(text, short)
    keep, ns = preamble(before)
    lib_ns, lib_short = name.rsplit(".", 1)
    if not (lib_ns == ns or lib_ns.startswith(ns + ".")):
        raise SystemExit(f"promote: --name must be in the task's namespace {ns} or below it "
                         f"(the statement's names resolve there)")
    target = file or default_target(t["file"], root)
    if target is None:
        raise SystemExit("promote: no single library file imports all the task file's imports; "
                         "give --file (a new file needs its imports and an entry in Lightlike.lean)")
    tpath = root / target
    tmods = closure(target[:-5].replace("/", "."), root) | {target[:-5].replace("/", ".")}
    missing = [m for m in imports(t["file"], root) if m.startswith("Lightlike") and m not in tmods]
    if missing and not file:
        raise SystemExit(f"promote: {target} does not import {', '.join(missing)}")
    if missing:
        print(f"warning: {target} does not import {', '.join(missing)} (given with --file: the build decides)")
    args = binder_names(header, keep)
    if args is None:
        raise SystemExit("promote: an explicit argument is anonymous; write the task's reference by hand")
    # a `set_option ... in` right above the declaration goes with it
    pre = before.rstrip("\n").split("\n")
    opt = pre[-1] if pre and re.match(r"^set_option\s.*\bin\s*$", pre[-1]) else None
    code = T.blank_comments(header)
    m = re.search(r"\b(theorem|lemma)\s+(\S+)", code)
    new_header = header[:m.start(2)] + lib_short + header[m.end(2):]
    block = ["", "section", "", *[l for l in keep if l.startswith("open")], "",
             f"namespace {lib_ns}", "", *[l for l in keep if not l.startswith("open")], "",
             *([opt] if opt else []), new_header.strip("\n") + proof.rstrip("\n"), "", f"end {lib_ns}", "",
             "end", ""]
    block = re.sub(r"\n{3,}", "\n\n", "\n".join(block))
    ref = name[len("Lightlike."):] if True else name
    new_proof = " by\n  exact " + " ".join([name, *args]) + "\n"
    new_task = "\n".join([before, header + new_proof.rstrip("\n")]) + ("\n" + after if after else "")
    reg = api_map.load(root)
    eid = next_draft_id(reg)
    area = area_of(target)
    refs = milestone_refs(t["milestone"], t["title"], root)
    entry = registry_entry(t, eid, name, target, area, refs, contributor)
    amap = root / "Lightlike" / area / API_MAP
    sentence = t["title"][0].upper() + t["title"][1:]
    new_map = api_map_add(amap.read_text(), target, ref, sentence)
    if dry:
        print(f"--- {target} (appended)\n{block}\n--- {t['file']} (proof)\n{new_proof}--- {PROMOTED}\n{entry}"
              f"--- {amap.relative_to(root)}: `{ref}`")
        return 0
    tpath.write_text(tpath.read_text().rstrip("\n") + "\n" + block)
    (root / t["file"]).write_text(new_task)
    pp = root / PROMOTED
    pp.parent.mkdir(exist_ok=True)
    pp.write_text((pp.read_text() if pp.exists() else "") + entry)
    amap.write_text(new_map)
    print(f"{tid}: {name} appended to {target}; task proof is `exact {name} ...`; {eid} in {PROMOTED}; "
          f"cited in {amap.relative_to(root)}. Build both files, then read the docstring.")
    return 0


# --- preclose -----------------------------------------------------------------------------------

def area_decls(t, root):
    """The proven, catalogued declarations of the areas the task's file imports from."""
    import api_map
    areas = {area_of(module_file(m)) for m in imports(t["file"], root) if m.startswith("Lightlike")}
    return [d for e in api_map.load(root) if e.get("status") == "proven" and e.get("area") in areas
            for d in e.get("decls") or []]


def preclose_file(text, short, decls, heartbeats):
    before, header, proof, after = ptc.split_block(text, short)
    alts = [f"(apply {d} <;> assumption)" for d in decls] + ["exact?"]
    tac = " by\n  first\n" + "".join(f"  | {a}\n" for a in alts)
    return f"{before}\nset_option maxHeartbeats {heartbeats} in\n{header}{tac}\n{after}"


def cmd_preclose(tid, timeout=300, heartbeats=400000, root=ROOT):
    cfg, by = load(root)
    t = by.get(tid)
    if t is None or t["kind"] != "proof" or not t.get("file"):
        raise SystemExit(f"promote: {tid} is not a proof task with a file")
    decls = area_decls(t, root)
    src = preclose_file((root / t["file"]).read_text(), t["decl"].split(".")[-1], decls, heartbeats)
    lake = os.environ.get("LAKE") or (str(root / ".venv/bin/lake") if (root / ".venv/bin/lake").exists() else "lake")
    with tempfile.TemporaryDirectory() as d:
        f = pathlib.Path(d) / ("Preclose" + LEAN)
        f.write_text(src)
        try:
            r = subprocess.run([lake, "env", "lean", "-DautoImplicit=false", str(f)], cwd=root,
                               capture_output=True, text=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            print(f"preclose {tid}: not closed within {timeout} s")
            return 0
        except FileNotFoundError:
            print(f"preclose {tid}: cannot run Lean ({lake})")
            return 2
    out = r.stdout + r.stderr
    if r.returncode == 0:
        hint = re.findall(r"Try this: (.*)", out)
        print(f"preclose {tid}: CLOSES from the library ({hint[0] if hint else 'apply of a catalogued declaration'}): "
              f"do not publish it; mark it with `duplicate_of`")
        return 1
    if "unknown module" in out or "object file" in out:
        print(f"preclose {tid}: the library is not built ({out.strip().splitlines()[0][:120]})")
        return 2
    print(f"preclose {tid}: not closed by {len(decls)} catalogued declarations of its areas or exact?")
    return 0


# --- selftest -----------------------------------------------------------------------------------

def selftest():
    """Planted cases on a temporary copy of the plan and the library: a proven task that is neither
    promoted nor marked fails `check`; a mark naming nothing fails; a valid mark and a promotion pass."""
    import shutil
    fails = 0
    with tempfile.TemporaryDirectory() as d:
        r = pathlib.Path(d)
        for p in ("docs/tasks", "docs/results.d", "Lightlike/Toy", "Tasks/TY", "scripts"):
            (r / p).mkdir(parents=True, exist_ok=True)
        for p in ("docs/tasks/board.yaml", "docs/tasks/checklists.yaml"):
            if (ROOT / p).exists():
                shutil.copy(ROOT / p, r / p)
        (r / "docs/tasks/milestones.md").write_text(
            "# Milestones\n\n## Mathematical and QFT foundations\n\n### Toy area\n\n"
            "| ID | Milestone | Needs | Size | Done when |\n|---|---|---|---|---|\n"
            "| TY1 | A toy milestone | — | S | the toy theorem is proven. Trust checks: none |\n")
        (r / "docs/tasks/sources.yaml").write_text(
            "references: {}\nmilestones:\n  TY1:\n    class: exploratory\n    reason: toy\n")
        base = ("areas:\n  Toy area: toy\ntasks:\n  - id: T-TY1-P1\n    milestone: TY1\n    kind: proof\n"
                "    title: \"Toy\"\n    file: Tasks/TY/T_TY1_P1" + LEAN + "\n    decl: Lightlike.toy_task\n"
                "    size: XS\nlocked: {}\n")
        (r / ("Tasks/TY/T_TY1_P1" + LEAN)).write_text(
            "import Lightlike.Toy.Basic\n\nnamespace Lightlike\n\n/-- Toy. -/\ntheorem toy_task (n : ℕ) : n + 0 = n := by\n"
            "  simp\n\nend Lightlike\n")
        lib = "namespace Lightlike\n\n/-- Toy. -/\ntheorem toy_lib (n : ℕ) : n = n + 0 := rfl\n\nend Lightlike\n"
        reg = ("- id: LL-0001\n  title: toy\n  area: Toy\n  file: Lightlike/Toy/Basic" + LEAN + "\n  decls: [Lightlike.toy_lib]\n"
               "  status: proven\n  tier: established\n  source: structural\n  review: kernel-checked\n  since: 0.1.0\n")
        (r / "Lightlike/Toy" / API_MAP).write_text("# Toy\n")
        cases = [("planted: proven task neither promoted nor marked", base, lib, reg, 1),
                 ("planted: duplicate_of naming no entry", base.replace("    size: XS", "    duplicate_of: LL-0099\n    size: XS"),
                  lib, reg, 1),
                 ("marked duplicate of an LL id", base.replace("    size: XS", "    duplicate_of: LL-0001\n    size: XS"),
                  lib, reg, 0),
                 ("marked duplicate of a catalogued declaration",
                  base.replace("    size: XS", "    duplicate_of: Lightlike.toy_lib\n    size: XS"), lib, reg, 0),
                 ("promoted: same statement in the library, catalogued", base,
                  lib + "\nnamespace Lightlike\n\n/-- Toy. -/\ntheorem toy_promoted (n : ℕ) : n + 0 = n := by\n  simp\n\nend Lightlike\n",
                  reg.replace("decls: [Lightlike.toy_lib]", "decls: [Lightlike.toy_lib, Lightlike.toy_promoted]"), 0),
                 ("planted: same statement in the library but not catalogued", base,
                  lib + "\nnamespace Lightlike\n\ntheorem toy_promoted (n : ℕ) : n + 0 = n := by\n  simp\n\nend Lightlike\n",
                  reg, 1),
                 ("marked duplicate of a declaration of a partial entry",
                  base.replace("    size: XS", "    duplicate_of: Lightlike.toy_lib\n    size: XS"), lib,
                  reg.replace("status: proven", "status: partial\n  gap: toy gap"), 0),
                 ("promoted onto a partial entry",
                  base, lib + "\nnamespace Lightlike\n\n/-- Toy. -/\ntheorem toy_promoted (n : ℕ) : n + 0 = n := by\n  simp\n\nend Lightlike\n",
                  reg.replace("status: proven", "status: partial\n  gap: toy gap").replace("decls: [Lightlike.toy_lib]", "decls: [Lightlike.toy_lib, Lightlike.toy_promoted]"), 0)]
        for label, dec, lean, rg, want in cases:
            (r / DECOMP).write_text(dec)
            (r / ("Lightlike/Toy/Basic" + LEAN)).write_text(lean)
            (r / "docs/results.yaml").write_text(rg)
            T._LIBRARY.pop(r, None)
            import io, contextlib
            buf = io.StringIO()
            try:
                with contextlib.redirect_stdout(buf):
                    got = cmd_check(r, env={})
            except Exception as ex:  # a broken fixture is a failure of the self-test
                got = f"error {ex}"
            ok = got == want
            fails += not ok
            print(f"  {'ok  ' if ok else 'FAIL'} {label} (exit {got}, want {want})")
            if "partial entry" in label:
                # resting on a partial entry: a duplicate (or promoted) for the check, never done
                try:
                    cfg, _, ts = T.build(r)
                    st = T.progress(ts, dict(cfg, stated=["TY1"]))
                    ok = (st["T-TY1-P1"][0] == "partial" and st["T-TY1"][0] != "done"
                          and next(t for t in ts if t["id"] == "T-TY1-P1").get("partial") == "LL-0001")
                except Exception as ex:
                    ok, st = False, ex
                fails += not ok
                print(f"  {'ok  ' if ok else 'FAIL'} {label}: the task is partial, its milestone not done")
    # where a pending task fails: the gate and batches, not a proof-task pull request
    gh = {"GITHUB_ACTIONS": "true"}
    want = [({}, True), ({**gh, "GITHUB_EVENT_NAME": "push"}, True),
            ({**gh, "GITHUB_EVENT_NAME": "pull_request", "GITHUB_HEAD_REF": "integration/97"}, True),
            ({**gh, "GITHUB_EVENT_NAME": "pull_request", "GITHUB_HEAD_REF": "proof/T-GE6-P7"}, False),
            ({**gh, "GITHUB_EVENT_NAME": "merge_group"}, False)]
    ok = all(strict(e) == w for e, w in want)
    fails += not ok
    print(f"  {'ok  ' if ok else 'FAIL'} strict in the gate, on main and on a batch; a warning on other pull requests")
    # the helpers that promote relies on
    hdr = "/-- d -/\ntheorem foo {a : ℕ} (x y : ℕ) [Inhabited ℕ] (h : x = y) : y = x :="
    got = binder_names(hdr, ["variable (z : ℕ) (w : ℕ)"])
    ok = got == ["x", "y", "h"]
    fails += not ok
    print(f"  {'ok  ' if ok else 'FAIL'} explicit arguments of a statement ({got})")
    got = binder_names("theorem foo (z : ℕ) : z = z :=", ["variable {E : Type*} (w : E)"])
    ok = got == ["z"]
    fails += not ok
    print(f"  {'ok  ' if ok else 'FAIL'} explicit variables only when the statement uses them ({got})")
    got = mark_duplicate("tasks:\n  - id: T-A1-P1\n    decl: X\n    size: S\n  - id: T-A1-P2\n", "T-A1-P1", "LL-0001")
    ok = got == "tasks:\n  - id: T-A1-P1\n    decl: X\n    duplicate_of: LL-0001\n    size: S\n  - id: T-A1-P2\n"
    fails += not ok
    print(f"  {'ok  ' if ok else 'FAIL'} the duplicate mark goes into the task's own entry")
    ok = next_draft_id([{"id": "LL-0001"}]) == "LL-XXXX-a" and next_draft_id([{"id": "LL-XXXX-a"}, {"id": "LL-XXXX-b"}]) == "LL-XXXX-c"
    fails += not ok
    print(f"  {'ok  ' if ok else 'FAIL'} draft IDs continue the pending ones")
    print(f"promote_tasks selftest: {'OK' if not fails else 'FAILED'}")
    return 1 if fails else 0


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--selftest", action="store_true")
    sub = ap.add_subparsers(dest="cmd")
    sub.add_parser("status").add_argument("--pending", action="store_true")
    sub.add_parser("check")
    p = sub.add_parser("promote")
    p.add_argument("task")
    p.add_argument("--name", required=True)
    p.add_argument("--file")
    p.add_argument("--contributor")
    p.add_argument("--dry-run", action="store_true")
    p = sub.add_parser("duplicate")
    p.add_argument("task")
    p.add_argument("mark")
    p.add_argument("--catalogue", action="store_true",
                   help="the mark is a library theorem with no entry yet: add its draft entry first")
    p.add_argument("--contributor")
    p = sub.add_parser("preclose")
    p.add_argument("task")
    p.add_argument("--timeout", type=int, default=300)
    p.add_argument("--heartbeats", type=int, default=400000)
    a = ap.parse_args(argv)
    if a.selftest:
        return selftest()
    if a.cmd == "status":
        _, problems = cmd_status(only_pending=a.pending)
        return 1 if problems else 0
    if a.cmd == "check":
        return cmd_check()
    if a.cmd == "promote":
        return cmd_promote(a.task, a.name, a.file, a.contributor, a.dry_run)
    if a.cmd == "duplicate":
        return cmd_duplicate(a.task, a.mark, a.catalogue, a.contributor)
    if a.cmd == "preclose":
        return cmd_preclose(a.task, a.timeout, a.heartbeats)
    ap.print_help()
    return 2


if __name__ == "__main__":
    sys.exit(main())
