# How Lean libraries make their machinery findable, and what Lightlike should copy

Question: what do Mathlib, Physlib, Tau Ceti, EpsilonEridani and the Lean Pachner-moves library do so that a
contributor finds an existing result before writing a new one, and which of these practices does Lightlike lack?

Method: one reading pass of each project's public pages (cited below), compared with what Lightlike has
(`docs/methods.md`, the API maps, `docs/RESULTS.md`, `scripts/promote_tasks.py`, `scripts/reuse_check.py`).
Each claim is marked *read* (on the cited page), *summary* (from a search result, page not opened) or
*proposal* (ours, not tested). No tool of another project was run.

## Comparison

| Practice | Mathlib | Physlib | Tau Ceti | EpsilonEridani | Pachner library | Lightlike |
|---|---|---|---|---|---|---|
| Naming rules so a name can be guessed | yes: a naming guide "to make it easier for users to guess the name of a theorem or find it using tab completion" (read [1]) | review item "suitably named" (read [3]) | defers to Mathlib (read [5]) | "naming" is a review-rubric item (read [6]) | file names after the concept (read [8]) | none written down; `docs/CONVENTIONS.md` has no naming section |
| Generated API docs of every declaration | yes, with a fuzzy name search (read [2]) | yes (summary) | not stated (read [5]) | doc-gen4 docs, hyperlinked into Mathlib, stamped with the source commit (read [6]) | not stated | a doc-gen4 project in `docbuild/`; no published link in README.md |
| Search tools named for contributors | docs search, Loogle (by type), LeanSearch/LeanExplore (natural language), `exact?`, `apply?`, `rw?` (read [2]) | not stated on the review page (read [3]) | not stated | none named (read [6]) | none | `exact?` only, inside `promote_tasks.py preclose` |
| Index of reusable machinery | library overview pages (read [2]) | a TODO list of informal lemmas and definitions (summary [4]) | human-written roadmaps (read [5]) | one roadmap per area, `README.md` plus `Suggested.lean`, "read the roadmap first" (read [6], [7]) | none | `docs/methods.md` and one API map per area; read at session start (AGENTS.md) |
| Rule against re-proving upstream results | no stated rule (read [1], [2]) | review item: "not reproving things which are already proved" (read [3]) | "defers to Mathlib's design decisions"; switch "promptly" to a Mathlib version (read [5]) | "check all four before declaring a gap"; "Mathlib owns its API decisions" (read [7]) | none | AGENTS.md: search Mathlib, Physlib and the listed libraries; no switch-over rule |
| Mechanical duplicate check | none stated (read [1], [2]) | `theorem_lint`: docstrings and the `theorem`/`lemma` split; duplicate TODO tags (read [3], summary [4]) | AI review against the roadmap (read [5]) | a "reuse" review rubric; a daily lint run opens repair pull requests (read [6]) | none | identical statements of open tasks (`tasks.py`); proven tasks promoted or marked duplicate (`promote_tasks.py check`); new definitions with an existing name or signature warned (`reuse_check.py`) |
| Size and scope of a contribution | no rule found here | "a single new concept"; 200 or more lines "should be broken up" (read [3]) | not stated | not stated | not stated | one task per pull request (AGENTS.md) |

What none of them has: a mechanical check that a new *theorem* restates an existing one. Lightlike's index
(`scripts/tasks.py`, `library_declarations`) already computes a normalised statement for every theorem, so
it is the one library that could add such a check cheaply.

## Five things to copy

1. **A naming section in `docs/CONVENTIONS.md`, taken from Mathlib's guide** (*proposal*, from [1]): name a
   theorem after its conclusion, with hypotheses after `_of_` in the order they appear
   (`C_of_A_of_B`); `le`/`lt`, never `ge`/`gt`, unless the arguments are swapped; `left`/`right` for
   the argument that changes; a predicate as a prefix (`isOpen_…`); properties of a structure in its
   namespace, so that dot notation finds them. A guessable name is what makes tab completion and a
   name search work. The promoted theorems already follow it (`kerrMetric_tt_of_kerrD_eq_zero`,
   `chronFuture_causalFuture_trans_of_boundaryless`).
2. **A local search ladder in AGENTS.md, in a fixed order** (*proposal*, from [2]; local only, no
   remote search service): (a) `docs/methods.md` and the area's API map; (b) a name search over the
   library index (the last name component, as `reuse_check.py` does for definitions); (c) `exact?`,
   `apply?` and `rw?` at the goal, with the area's files imported; (d) Loogle run locally against a
   build (its source is public, so no query leaves the machine). Mathlib's post explains why one tool
   is not enough: `exact?` misses a lemma stated as `a = b + c` when the goal is `a - b = c`, and a
   name search misses a lemma named unexpectedly [2].
3. **A warning for a new theorem that restates an existing one** (*proposal*): extend
   `reuse_check.py` from definitions to theorems, comparing the normalised statement
   (`statement_key`) of every theorem a pull request adds with the library's. The check exists for
   open proof tasks (`tasks.py duplicate_problems`); no library in the comparison has it for its own
   theorems.
4. **A switch-over rule for upstream results** (*proposal*, from [5] and [7]): when Mathlib or
   Physlib proves a result that Lightlike proved first, the Lightlike declaration becomes a
   deprecated alias of the upstream one in the next batch, and its uses move to the upstream name.
   Tau Ceti states this as its default ("switch promptly"); EpsilonEridani adds that upstream
   libraries own their API decisions. Without the rule, the two versions drift apart.
5. **Reuse and placement items in `docs/review-rubric.md`** (*proposal*, from [3]): Physlib's
   reviewers check "Correct use of lemmas from Mathlib, e.g. not reproving things which are already
   proved", that "Lemmas and definitions appear in the correct place", and that a pull request "adds
   a single new concept". The rubric's five sections are about the match with the source; none asks
   whether the result was already in the library or belongs in another file.

Already in place, so not on the list: an index of machinery read at session start (`docs/methods.md`,
as EpsilonEridani's roadmaps), a `Reuses:` line in every Lean pull request, and promotion of proven
tasks into the library.

## Limitations

- Physlib's `scripts/README.md`, which lists its linters, returned HTTP 503 twice and was not read; the
  linter row rests on its review page and a forum summary.
- Tau Ceti's review repository, EpsilonEridani's review rubrics and its `COORDINATION.md` were not
  read. EpsilonEridani's `AGENTS.md` is headed "Working in Tau Ceti", so parts of it may be copied from
  Tau Ceti.
- The Pachner library was judged from its README alone; whether its simplicial complexes could serve
  `Lightlike/PL/` was not checked.
- None of the five proposals has been tried here; the cost of (3) is the only one estimated (the
  index it needs exists).

## Sources

1. Mathlib naming conventions, <https://mathlib.org/contribute/naming.html> (moved from
   leanprover-community.github.io/contribute/naming.html).
2. B. Bailey, Searching for theorems in Mathlib, Lean community blog,
   <https://leanprover-community.github.io/blog/posts/searching-for-theorems-in-mathlib>.
3. Physlib review guidelines,
   <https://github.com/leanprover-community/physlib/blob/master/docs/ReviewGuidelines.md>.
4. Physlib forum threads on informal lemmas and the TODO list, Lean Zulip archive, stream PhysLean
   (summary only).
5. Tau Ceti, <https://lean-lang.org/use-cases/tau-ceti>.
6. EpsilonEridani, README and AGENTS.md, <https://github.com/veprbl/EpsilonEridani> (a fork of
   eic/EpsilonEridani).
7. EpsilonEridani roadmaps, README and CONTRIBUTING.md, <https://github.com/eic/EpsilonEridaniRoadmaps>.
8. Pachner moves in Lean, README, <https://github.com/not-gary/pachner>.
