# How other Lean libraries make machinery discoverable and avoid duplication

Leads only: each point is what a page or search result says, with its URL; nothing here was run, and the pages were read
once. Tags: `MEASURED` (read on the cited page), `PROXY` (inferred from a search summary, page not opened),
`ASSUMPTION` (our proposal, not checked).

## Question

What do Mathlib, Physlib, Tau Ceti and the Lean Pachner-moves library do so that a contributor finds an existing lemma
before writing a new one, and which of it could `Lightlike/` adopt next to `docs/methods.md`?

## Findings

### Mathlib

- Naming is the first search tool. The naming guide says its conventions exist "to make it easier for users to guess the name
  of a theorem or find it using tab completion", and that theorems are named after the declarations they concern.
  `PROXY` (search summary). <https://leanprover-community.github.io/contribute/naming.html>
- Three search tools are described together: Loogle (by constant, name substring or type pattern), LeanSearch and similar
  fuzzy search (by informal statement), and `exact?` in the editor (closes the current goal with one library lemma; it does
  not find a lemma stated in a rearranged form). `PROXY`.
  <https://leanprover-community.github.io/blog/posts/searching-for-theorems-in-mathlib>, <https://loogle.lean-lang.org/>
- `exact?` and its limits are discussed on Zulip: older versions searched only the current file and Mathlib, and it can
  succeed where Loogle fails. `PROXY`.
  <https://leanprover-community.github.io/archive/stream/113488-general/topic/exact.3F.20cares.20about.20imports.3F.html>

### Physlib

- The review guideline asks reviewers to check "Correct use of lemmas from Mathlib, e.g. not reproving things which are
  already proved", that "Lemmas and definitions appear in the correct place", that new files are "suitably named" and
  "suitably located", and that modules have enough documentation; it says nothing about how to find existing results.
  `MEASURED`. <https://github.com/leanprover-community/physlib/blob/master/docs/ReviewGuidelines.md>
- One pull request adds a single new concept (under 50 lines is easy, 200 or more should be split), and `lemma` is preferred to
  `theorem` except for the results listed in `scripts/lint/exemptions/Theorems.txt`, which a linter (`lake exe theorem_lint`)
  checks; the same linter requires a docstring on every `theorem`. `MEASURED` (same page).
- The library is organised by physics domain, not by mathematical abstraction, and depends on Mathlib. `PROXY`.
  <https://deepwiki.com/leanprover-community/physlib>

### Tau Ceti

- Roadmaps written by people say which mathematics is to be formalized; they live in a separate repository. `MEASURED`.
  <https://lean-lang.org/use-cases/tau-ceti>
- Duplication with Mathlib is handled by a rule, not a tool: the library "lives downstream of Mathlib", "defers to Mathlib's
  design decisions", and when material that began in Tau Ceti is formalized in Mathlib "Tau Ceti's default is to switch
  promptly to the Mathlib version". `MEASURED` (same page).
- Review is by adversarial AI reviewers checking that statements match the roadmap and that the code is "suitable for others
  to build on"; details are in a separate review repository that was not read. `MEASURED` (same page).
- The page gives no docs layout, naming guide, linter list or search tool of its own. `MEASURED` (absence on the page).
  Repository: <https://reservoir.lean-lang.org/@TauCetiProject/TauCeti>.

### EpsilonEridani

Two searches found no Lean library or project of this name. `MEASURED` (absence in the search results); the name may be
spelled differently or not public.

### Pachner moves in Lean

- The one Lean project found is `not-gary/pachner`, abstract simplicial complexes and stellar subdivisions in Lean 4, "partial
  progress toward formalizing a proof of Pachner's Theorem"; the paper is at ITP 2026. `MEASURED` (README).
  <https://github.com/not-gary/pachner>, paper <https://arxiv.org/pdf/2607.10216>
- Its README lists the layout (`Basic/`, `Constructions/`, `Maps/`, `Results/`, `Stellar/`, `Subcomplex/`), CamelCase file names
  after the concept, and one placement rule: `Results/` holds "complex proofs of identities organized into their own files". It
  says nothing on search tools, linters or duplicates. `MEASURED`.
- It overlaps `Lightlike/PL/` (stellar subdivisions, links, stars, bistellar moves); whether any definition could be shared was
  not checked. `ASSUMPTION`.

## What `Lightlike/` could adopt

`ASSUMPTION`, ordered by effort.

1. A name check before a new lemma: grep the declaration table for the last name component and, for statements, run
   `exact?` or Loogle on the statement with `Mathlib` imported. The reuse audit found that `exact?` finds one-step
   consequences only, so a name search is the more productive step. `PROXY`.
2. The Physlib review items as a checklist for the review rubric: "not reproving things already proved", "correct place",
   "suitably named", one concept per pull request. `docs/review-rubric.md` is the place; not edited here.
3. A "defer to Mathlib" rule with a stated switch-over (Tau Ceti): when Mathlib proves a statement the library proved first,
   the library lemma is deprecated and its uses move to Mathlib's.
4. A linter in the style of `theorem_lint` for duplicate statements: group declarations by the normalised statement text
   and refuse a new declaration whose statement already exists in another file. The audit found 94 such groups (197
   theorems) in `Lightlike/` at present.
5. `docs/methods.md` kept current by the merge step: one entry per batch, with the measured `Used in` line recomputed.

## Limitations

Search summaries are not the pages; the Mathlib points are not verified against the live guides. Physlib's and Tau Ceti's
practice beyond the pages cited may differ. No tool of any library was run.
