# Card: LL-0068 is partial, and the uniform-cutoff counterexample

Tags: MEASURED = computed (command named), PROXY = inferred or estimated, ASSUMPTION = unverified.

Matches source: no (gap: the title says the gauge-fixed state sum at finite cutoff is constant along every chain
of 4D Pachner moves; the Lean statement `amplitudeGF_eqvGen4` holds along chains of `GFStep4` steps, whose cutoffs
are re-chosen per move under the move inequalities, and 3-3 steps need the removed triangle outside the gauge set.
At one uniform cutoff the claim is false.) The cited source, Freidel–Louapre (gr-qc/0212001) §IV, is the 3D
maximal-tree gauge fixing that the 4D gauge rule generalizes; it states no 4D theorem, and the entry calls itself a
new result.

## Change

- `docs/results.yaml`, LL-0068: `status: partial` with its `gap`. `amplitudeGF_eq_one_of_forces` (the "1 at every
  cutoff" half of the title) is added to the decls. A note sentence records the counterexample. The title is not
  changed.
- `scripts/spinfoam/gauge_chain_uniform_cutoff.py` (registered in `scripts/run_python_checks.py`) evaluates
  `amplitudeGF` as defined in `Lightlike/SpinFoam/Ooguri.lean`. Each tetrahedron has one virtual spin, shared by its
  two 4-simplices and summed by tensor contraction; the vertex is `ampP` with exact 3j symbols. The complex is the
  24-simplex 4-sphere with the non-forcing gauge set of `gauge_manifold_check.py`.

## Results (MEASURED: `python3 scripts/spinfoam/gauge_chain_uniform_cutoff.py`, OK, about 2 s)

| move | cutoffs | before | after |
|---|---|---|---|
| 3-3, σ = {1,2,5} ∉ T, τ = {0,4,8}, T unchanged | uniform (triangles 2, tetrahedra 4) | 3.5 | 1 |
| same | GFStep4 (σ, τ: 6; their tetrahedra 12) | 1 | 1 |
| 2-4, tetrahedron {0,1,2,4}, edge {5,7}, gauge triangle {0,5,7} | uniform | 3.5 | 4.19444444444 (151/36 to 1e-9) |
| same | GFStep4 (new triangles 24, 48, 48; new tetrahedra 144) | 3.5 | 3.5 |

The uniform-cutoff value 3.5 agrees with `gauge_manifold_check.py` and `gauge_cutoff_limit.py`. The GFStep4
controls agree with the Lean theorem, which checks the evaluator. A 1-5 move with the prescribed gauge triangles
gave equal sums at uniform cutoffs 2, 4 and 6 at the one location tried (MEASURED, not in the script).
