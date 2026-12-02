# Lightlike: instructions for AI coding agents

This file is for every coding agent that works on this repository, whatever tool runs it, the
maintainers' agents included: they follow the same CI, review and merge rules as everyone else.
[CONTRIBUTING.md](CONTRIBUTING.md) applies to agents as to people; this file adds what an agent
needs to work well here.

Lightlike is a Lean 4 library of formalized results and open problems in fundamental physics. The
code is in `Lightlike/`; what is proven is listed in [docs/RESULTS.md](docs/RESULTS.md), the plan
in [ROADMAP.md](ROADMAP.md) and the tasks on the [task board](docs/tasks/README.md).

## What to work on

The [Project board](https://github.com/orgs/LightlikeProject/projects) "Lightlike" is the plan. It
holds one issue per milestone of [docs/tasks/milestones.md](docs/tasks/milestones.md), in the
columns Ready, In progress, Done and Not scheduled.

1. **Take** the top Ready item of the GitHub Milestone
   [v1.0](https://github.com/LightlikeProject/lightlike/issues?q=is%3Aissue+is%3Aopen+milestone%3Av1.0+label%3A%22status%3A+ready%22)
   (the lowest Rank on the board), or a proof task ([the contributor loop](#the-contributor-loop)).
   Milestones outside v1.0 ([milestone issues without the v1.0 Milestone](https://github.com/LightlikeProject/lightlike/issues?q=is%3Aissue+is%3Aopen+label%3Amilestone+no%3Amilestone), the column Not
   scheduled) are open to you, but the maintainers' agents do not work on them. The exception is the 25 v2.0
   milestones (the list `v2.0:` of [docs/tasks/checklists.yaml](docs/tasks/checklists.yaml)): they are being worked on by
   the project and are not open for `/claim`.
2. **Claim** it as described in step 2 of the loop: comment `/claim` on its issue. A milestone has
   one holder at a time; if it is claimed or In progress, take the next one.
3. **Search before writing anything**: the library (`Lightlike/`, [docs/RESULTS.md](docs/RESULTS.md)
   and the API maps), Mathlib, Physlib, and the open work (open pull requests and claimed issues).
   Reuse what exists; do not define a notion twice.
   Start every session by reading [docs/methods.md](docs/methods.md) (the reusable techniques and
   machinery of each area, where they live and where they are used) and the API map of your area
   (`Lightlike/<Area>/API-map.md`).
4. **Work its checklist.** The issue body is the milestone's checklist (from
   [docs/tasks/checklists.yaml](docs/tasks/checklists.yaml)): its main theorem, pieces, trust
   checks, catalogue entry and review items. Each item names the declarations that satisfy it. A
   script ticks an item once its declarations are on `main` with no `sorry` and only the standard
   axioms. Nobody ticks an item or edits a status by hand.
5. **Pull requests** for a milestone carry the line `Task: T-<ID>` (for example `Task: T-HA4`), never
   `Closes #<issue>`. Review items (a comparison with a source) are ticked by whoever does the work:
   write the evidence (what was compared with what, and the result) into the item's
   `review_evidence` in `docs/tasks/checklists.yaml`. Once every item is ticked, the script closes
   the issue; there is no separate review step.

## The contributor loop

For a proof task, repeat these steps; everything after step 4 runs by itself.

1. **Find** a ready proof task: an open issue with the labels `ready` and `proof-task`
   ([the list](https://github.com/LightlikeProject/lightlike/issues?q=is%3Aissue+is%3Aopen+label%3Aready+label%3Aproof-task)).
   Its issue names the file, `Tasks/<area>/T_<id>.lean`.
2. **Claim** it: comment `/claim` on its issue. You are assigned and the task is yours for 48 hours (or
   while your pull request is open); you may hold at most 3 claims, and `/unclaim` releases one. If the
   issue is already claimed, take another task.
3. **Prove** it on a branch `proof/<task ID>`: replace the `sorry` in the task's file, changing nothing
   else (the statement is locked), and run `python3 -I scripts/gate.py --task <task ID>` ([Build and
   verify](#build-and-verify)).
4. **Open the pull request** with the line `Task: <task ID>` in its body, the only changed file being the
   task's own file.
5. **CI runs and the pull request merges by itself.** CI checks the build, the locked statement, the axioms,
   the forbidden constructs and the comparator. A pull request that changes only its task's file gets the
   label `automerge` and merges once the checks pass, with no maintainer action. Any other pull request
   carries no review label either: a maintainer merges it once its checks pass. Reviews are of finished
   milestones, not of pull requests ([CONTRIBUTING.md](CONTRIBUTING.md#review)).
6. **Next**: go back to step 1.

If CI fails, fix the proof on the same branch and push; do not open a second pull request for the task.

## Requirements

Only the CI steps marked `[hard rule]` are required ([CONTRIBUTING.md](CONTRIBUTING.md#hard-rules)):

- `lake build` passes, and `Lightlike.lean` imports every Lean file of `Lightlike/`.
- No `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by` or `extern` in `Lightlike/`.
- Every declaration depends only on Lean's standard axioms `propext`, `Classical.choice` and
  `Quot.sound`.
- Finite compile limits: a heavy proof gets `set_option maxHeartbeats N in` for that declaration
  only, with `N` measured (about twice the need), never `maxHeartbeats 0`.
- Nothing outside an `Exploratory/` folder imports a module inside one.
- Every definition, and every declaration the catalog names, has a docstring.
- The catalog's literature sources check out (`scripts/sources.py check`).
- No local path, private e-mail address, token or key in a tracked file (`scripts/leak_check.py`).
- No change to a generated file (`docs/RESULTS.md`, the task board, `Tasks.lean`, the generated
  counts in `README.md`, `ROADMAP.md` and `CHANGELOG.md`): don't run `api_map.py generate` or
  `tasks.py generate` on a branch. The maintainers regenerate after merging, in one commit per
  batch (`scripts/generated.py check`; `reset` undoes such a change).
- No planning ID (milestone, gap, row or catalogue ID) in a Lean folder, file, namespace or
  declaration name under `Lightlike/`: files go in subject folders (`scripts/planning_ids.py`).

A proof-task pull request changes only the proof of its declaration: the statement is locked.
Everything below is recommended practice, with the reason for it.

## Pull requests

- **One task per pull request**, with the template's line `Task: <ID>` (or `Task: none`). Never
  write `Closes #<issue>` for a milestone's issue: the script closes it once every item is ticked
  ([What to work on](#what-to-work-on)). A proof task's issue closes by itself once its proof is on
  `main`.
- **AI assistance.** Fill in the template's field: the tool and the model.
- **Reuses.** A pull request that changes a Lean file under `Lightlike/` has a line
  `Reuses: <the library results and methods it builds on>`, or `Reuses: none (searched: <terms>)`.
  CI fails a pull request from a branch of this repository without it; a proof-task pull request is
  exempt, and one from a fork gets a warning. CI also warns when a new definition has the name or the
  signature of an existing one (`scripts/reuse_check.py`): reuse it, or say in its docstring why yours
  differs.
- **Methods index.** A batch that brings new reusable machinery (a technique, a tactic, a general
  construction that other results can build on) adds its entry to
  [docs/methods.md](docs/methods.md), in the format described at the top of that file.
- **Claims.** Comment `/claim` on a task before starting it (48 hours, or while a pull request naming
  it is open; at most 3 claims per person) and `/unclaim` to release it. A task has one claimant at a
  time (a second `/claim` is not recorded), so that two competing definitions of one notion do not
  appear. Claims are advisory: if two pull requests for one task arrive, the first that passes CI is
  merged. The old words `claiming`, `attempting` and `stopping` still work.
- **Branches.** Work on a branch, in a fork or, with write access, in this repository. To bring a
  pushed branch up to date, merge `main` into it (`git fetch origin` and `git merge origin/main`).
  Never force-push or rewrite pushed history.
- **Merging.** A maintainer squash-merges a pull request once every CI check is green. `main` gets
  one commit: the title with the pull request's number, and the description as its body. Write
  both for the history.

## Commits

- **Format (the same in [CONTRIBUTING.md](CONTRIBUTING.md#pull-requests)).** `type(scope): summary`,
  a blank line, then a body that says why. `type` is one of `feat`, `fix`, `proof`, `docs`, `test`,
  `refactor`, `ci`, `chore`; `scope` is the area folder in lower case (`regge`, `pl`, `sixj`). A
  proof-task commit is `proof(<area>): T-<ID>`, for example `proof(tv): T-QU1-P5`. Examples:
  `feat(regge): define deficit angles`, `fix(curvature): sign of the Ricci term`.
- The author is the person, or the account, directing the agent. The trailer
  `Co-Authored-By: <agent and model name>` names the agent, without an e-mail address.

## Recommended practice

- **Weaken statements openly, never silently.** If a goal is too hard, say exactly what is
  missing and propose a smaller version; an open identity becomes an explicit hypothesis (as with
  `BiedenharnElliott`), not a hidden `sorry`. A quietly weakened statement is a wrong result that
  type-checks. A statement that differs from its cited source needs a maintainer's approval
  ([Review](#review)).
- **Document every `sorry` while exploring:** a comment saying what it stands for and how hard it
  looks. None may reach `Lightlike/`.
- **Trust checks.** Prove that a new definition gives known values on non-trivial cases, and that
  a deliberately wrong model or input gives a different answer. This catches a definition that
  type-checks but means something else.
- **Non-vacuity.** Give a concrete example that satisfies the hypotheses of each main theorem.
- **Junk values.** Check that no statement holds only because of a Lean junk value
  ([docs/CONVENTIONS.md](docs/CONVENTIONS.md#leans-junk-values)).
- **No axioms.** A physical postulate enters as the definition of a model, and a theorem says
  what follows from it ([Lightlike/Assumptions.lean](Lightlike/Assumptions.lean)). `native_decide`
  adds the axiom `Lean.ofReduceBool`; `decide +kernel` does not.
- **Reuse Mathlib and Physlib** where they fit, and explain any custom definition. Before
  building a new component, check Physlib's main branch (Physlib, PhyslibAlpha, QuantumInfo) and
  its open pull requests, then these libraries:
  - TauCetiProject/TauCeti and physicslib/physicslib4: operator algebras and spectral theory;
  - oliver-butterley/SpectralThm: the spectral theorem;
  - mrdouglasny/gaussian-field, mrdouglasny/bochner, mrdouglasny/OSforGFF and
    mrdouglasny/hille-yosida: Gaussian measures, Wick's formula, Bochner–Minlos and semigroups;
  - CloK-Lab/OpenGA: Riemannian geodesics and the exponential map.

  Port with attribution: name the source project, its license and the revision ported in the
  module docstring.
- **Numerics.** Cross-check independently with SymPy (`scripts/`, each check with a wrong-input
  control) and label the results as numerical evidence, not proof.
- **Write for outside readers.** Commit bodies, docstrings and pull requests should make sense to
  someone who has not seen the session that produced them. Session state, agent notes, local paths
  and e-mail addresses stay out of tracked files.
- **Push when there are no loose ends:** the build and the local checks pass, finished results
  have trust checks and a non-vacuity example, docstrings exist, and every limitation is fixed or
  reported. A gap that cannot be closed yet is reported, never hidden.

## Review

- **A statement that differs from its source needs a maintainer's approval.** When a statement
  cites the theorem it formalizes, every difference from that theorem is named in its docstring
  and in the catalogue entry's note: an added or stronger hypothesis, a narrower range (a
  dimension, a class of spaces, no boundary), a weaker conclusion, a convention that changes the
  meaning, or a different form of the result (an energy-level limit where the source proves
  convergence of eigenpairs, for example). Until a maintainer approves the difference on the
  result's issue or pull request, the result counts as partial: its task or milestone stays open,
  and the statement as the source gives it stays as it was, never replaced by the narrower one.
  A difference found later, in a review or an audit, is reported on an issue and handled the same
  way.
- **A comparison with a source needs the source read.** A statement may be presented as compared
  with a source only if that source was read at the cited location; otherwise its note says that
  the comparison is pending.
- A statement or definition is compared with its cited source for conventions, quantifier
  ranges, hypotheses, junk values and non-vacuity ([CONTRIBUTING.md](CONTRIBUTING.md#review)). An agent asked
  to review works in a fresh context, preferably as a different model, never on its own work, and
  posts its findings on the result's issue.
- **Private correspondence never enters the repository.** Nothing from a private message (an
  e-mail, a direct message, a chat) goes into a file, a commit message, an issue or a pull request:
  no quote, no example, no name taken from one. Documentation states facts and cites public sources
  only. The one existing example, the quadrant grid, stays as it is until the maintainers decide how
  to credit it.
- **An outside statement review is recorded by one issue.** A reviewer outside the project sends the
  review by e-mail and consents to be named. Once a maintainer has the consent, one issue titled
  `Statement review: <LL id> <title>` is opened that says only: reviewed by `<name>` on `<date>`, the
  Lean statement matches `<source>`. The result's entry in `docs/results.yaml` links that issue as
  `review_ref` and is marked `review: human-reviewed`. The issue holds nothing else from the e-mail.
- A change of scope or of the tier definitions is proposed in an issue first.
- A surprising result in an `Exploratory/` folder is flagged on an issue; work continues meanwhile.

## Set up

From nothing to a first build (macOS, Linux or WSL; measured on a fresh clone: 1 min for the cache download, 3.6 min until the first task file is built, on a fast connection):

```bash
curl -sSfL https://elan.lean-lang.org/elan-init.sh | sh -s -- -y --default-toolchain none
. ~/.elan/env                       # puts lake and lean on PATH; add it to your shell profile
git clone https://github.com/LightlikeProject/lightlike && cd lightlike
lake exe cache get                  # the compiled Mathlib; elan installs the toolchain of lean-toolchain
python3 -m venv .venv && . .venv/bin/activate && pip install -r requirements.txt   # for scripts/
```

Then `lake build Tasks.<Area>.<File>` builds one proof task (the first build also compiles the parts
of Physlib and Lightlike the task imports). To prove a task, follow
[Your first proof task](CONTRIBUTING.md#your-first-proof-task) and check it with
`python3 -I scripts/gate.py --task T-<ID>`, which builds only that task file and runs the proof-task
checks; CI does the full build. A change to `Lightlike/` needs the full `python3 scripts/gate.py`.

## Build and verify

```bash
lake exe cache get
lake build
lake build Tasks.QU.T_QU1_P5
python3 -I scripts/gate.py --task T-QU1-P5
lake env lean -DautoImplicit=false Lightlike/Tests/SixJ.lean
python3 scripts/gate.py
```

- `lake exe cache get` downloads the compiled Mathlib; `lake build Tasks.<Area>.<File>` builds a
  single proof task; `gate.py --task T-<ID>` also checks it (no full library build). `lake env lean` checks a single file but does not read the options in
  `lakefile.toml`, hence `-DautoImplicit=false`.
- `scripts/gate.py` runs the steps of `.github/workflows/ci.yml` in order. It needs Python 3.9 to
  3.14 and the packages pinned in `requirements.txt`. Commit before running it.
- `scripts/context-pack <declaration>` prints everything one declaration depends on in one block.
- CI runs on every pull request. One that changes no Lean or build file gets only the text checks.
- Lean and Mathlib `v4.35.0`. Physlib is pinned to one commit in `lakefile.toml`; its 6j symbols
  are in the lightly reviewed Alpha tier, with no maintenance promise.
- SymPy checks: `python3 -m venv .venv && .venv/bin/pip install -r requirements.txt`, then for
  example `.venv/bin/python -I scripts/be_check.py`. `scripts/sixj_support.py j1,…,j6` lists the
  admissible projection tuples for a 6j value proof. [scripts/README.md](scripts/README.md) lists
  the rest.
- **Never `lake clean` casually.** It wipes the dependency builds too, and Mathlib and Physlib then
  compile from source for hours. To rebuild only this library, delete `.lake/build`.

## Layout

| Path | Content |
|---|---|
| `Lightlike/<Area>/` | The library, one folder per area; each `API-map.md` lists its contents and what is missing |
| `Lightlike/Tests/` | Checks of definitions against known values, wrong-model tests |
| `Tasks/` | One file per proof task, with the locked statement and `sorry` |
| `ROADMAP.md` | Milestones with definitions of done and status |
| `docs/` | The catalog of results, the conventions and the task board |
| `scripts/` | CI checks, SymPy cross-checks, task and catalog tools |
| `docbuild/` | The doc-gen4 project for the API documentation |

## Conventions

The full list is [docs/CONVENTIONS.md](docs/CONVENTIONS.md). The ones met most often:

- **Spacetime:** signature (−,+,+,+), index 0 is time, coordinates `Fin n → ℝ`. Physlib uses
  (+,−,−,−) with `Fin 1 ⊕ Fin d`.
- **6j symbols:** Physlib's `sixJSym` takes **doubled** spins (`2j ∈ ℕ`) in the standard
  arrangement, with triads (j₁j₂j₃)(j₁j₅j₆)(j₄j₂j₆)(j₄j₅j₃). Normalisation and phase are the
  standard Racah–Wigner ones, so Ponzano–Regge needs no rescaling. `sixJSymEdge` indexes by pairs of
  *triads*, i.e. the dual tetrahedron. Biedenharn–Elliott in doubled units has weight `x+1` and
  sign `(-1)^((S₂+x₂)/2)`.

## Lean gotchas

- **Junk values:** Lean's `(g x)⁻¹ = 0` for singular `g`, `a/0 = 0`, and `fderiv = 0` where a
  function isn't differentiable. Every curvature predicate therefore requires `IsCoordMetric`.
- **`ring` doesn't fail cleanly:** Mathlib's `ring` falls back to `ring_nf` instead of failing,
  so inside `first | … ` use `ring1`.
- **Partial applications:** `simp only [f]` does not unfold a partially applied `f`. For example
  `jcol φ y c` stays as is; only fully applied occurrences unfold.
- **Lambda forms:** `HasFDerivAt.add`/`.mul` produce Pi forms (`f + g`). Rewrite with
  `show (fun y => f y + g y) = f + g from rfl` before using `.fderiv`.
- **Kernel `decide` over 6j projection boxes:** it works up to about 3000 tuples. Bundle the four
  admissibility conditions into one `Bool` function (`adm4`); four separate `Decidable` instances
  hit instance-synthesis limits. Set `maxRecDepth` to 100000. For larger spins use
  `sixJSym_eq_triple` (three free projections) instead of the box.
- **Exact 6j values:** evaluate factorials (`Nat.factorial`) *before* splitting square roots, then
  close surd identities with `surd_finish` (`Lightlike/Tests/SixJ.lean`).
- **`set` vs `rw`:** after `set J := …`, a `rw` can reintroduce the unfolded term, and patterns
  stated with `J` then won't match. Use the explicit term instead.
- **`set x := …` then unfolding a definition** brings back the unabstracted term. Unfold first,
  then `generalize … = x`.
- **`omega` performance traps:**
  - Never leave a hypothesis containing `min x y` of variables in context when calling `omega`,
    and never let `↑m` appear for `m : Fin (min … + 1)`. `omega` reduces `min` and blows up.
    Prove such conditions as side goals, and `generalize (m : ℕ) = mv` first.
  - `% 2` parity facts make `omega` slow. Drop parities already implied by linear relations.
  - Anonymous constructors `⟨by omega, …⟩` against Physlib's `ValidA`/`ValidB` abbreviations time
    out in `whnf`. Use `unfold ValidA; refine ⟨?_, ?_, ?_⟩ <;> omega` instead.
  - `omega` treats pair projections like `(i, k, l).2.1` as opaque atoms; state lemmas with
    explicit variables instead.
  - `maxHeartbeats` is per declaration: many `omega` calls in one lemma need
    `set_option maxHeartbeats N in` with a finite `N`.
- **`rw` vs `simp only`:** `rw` fails with "motive is not type correct" when the term also occurs
  inside a `Decidable` instance or a proof. Use `simp only [show … by omega]` there.
- **Deprecated in this toolchain:** `if_pos`/`if_neg`/`dif_pos`/`dif_neg` (use
  `ite_eq_left`/`ite_eq_right`/`dite_eq_left`/`dite_eq_right`, same arguments), `push_neg` (use
  `not_forall`/`not_imp`), `ContinuousLinearMap.mul_apply` (use `mul_apply_eq_comp`).
- **`first | exact f (by tac) | …` does not backtrack on a failing `by tac`.** Write
  `(refine f ?_ ?_ <;> first | (tac₁; done) | (tac₂; done))` instead.
- **Reusable simp sets over local hypotheses:** `set_option hygiene false in macro "ev14" … ` can
  name `hAB … hDE` from the call site (`Lightlike/PonzanoRegge/Move14.lean`). Name any
  Biedenharn–Elliott hypothesis something other than `hBE` there.
- **`rw [prod_congr rfl fun e he => by …]` can time out in `isDefEq`.** State the product equality
  as a `have` with explicit types first.
- **Matrices as a Lie algebra:** `LieRing.ofAssociativeRing` is only a *local* instance. Use
  `attribute [local instance 100] LieRing.ofAssociativeRing` in a section.
- **Matrix norms:** use `attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra`.
  The topology is definitionally the product one, but goals can show two different instance
  terms; then `rw` fails where `exact`, or a closing `rfl`, succeeds. `NormOneClass` needs
  `[NeZero d]`.
- **Imports for trigonometry:** `import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv`
  does not expose `π`, `Real.sin_pos_of_pos_of_lt_pi` or `Finset.sum_div`; some files use
  `import Mathlib`.
- **Finite case checks:** reduce real-valued identities to an integer table, prove the table
  equals the real function, then use kernel `decide`. Never `native_decide`: it adds an axiom.
