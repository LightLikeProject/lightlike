# Card: catalogue status `partial` and checklist items with a `gap`

Tags: MEASURED = computed (command named), PROXY = inferred or estimated, ASSUMPTION = unverified.

Matches source: n/a (tooling; no mathematical statement).

## What it enforces

A result is done only if its Lean statement is as strong as what its title and cited source claim. Before this
change the catalogue had no status for a proven statement that is narrower than its source, and a checklist item was
ticked as soon as its declarations passed the axiom audit. Now:

- `docs/results.yaml`: `status: partial` with a required `gap` (what the source claims that the Lean statement does
  not). `gap` is rejected on any other status. A main result is `proven` or `partial`. A partial entry is not proven,
  so a catalogue item naming its declarations stays unticked (`scripts/milestone_status.py`, as before for
  conditional and stated entries). `docs/RESULTS.md` and the README summary name the partial entries and their gaps;
  their text is unchanged while no entry is partial.
- `docs/tasks/checklists.yaml`: an item may carry `gap`. `scripts/milestone_status.py` never ticks an item with a
  gap, whatever its declarations, and shows `partial: gap: ...` in the milestone's issue body; the schema check
  rejects an empty gap. This enforces the existing done-when; it does not change any done-when.

## Checks

- `python3 scripts/api_map.py --selftest`: OK, with four new cases (partial with gap accepted, partial without gap,
  gap on a proven entry, partial main result). MEASURED.
- `python3 scripts/milestone_status.py --selftest`: OK, with new cases (main, catalogue and review items with a gap
  are not ticked; the why line; schema accepts a gap and rejects empty ones; a gap on the main item keeps a
  milestone open and shows in the issue body). MEASURED.
- `python3 scripts/api_map.py check`: 38 maps, 743 entries, OK (generated files unchanged). MEASURED.
- `python3 scripts/milestone_status.py schema`: OK. `scripts/tooling_selftest.py`: OK. `scripts/run_python_checks.py
  --changed`: 90 checks OK. MEASURED.
