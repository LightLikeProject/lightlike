# Reuse audit of `Lightlike/`

Snapshot: `main` at `ee7247e95`. Read-only audit: nothing in `Lightlike/` was changed. Tags: `MEASURED` (computed from the
source, command given in the last section), `PROXY` (inferred, assumption stated), `ASSUMPTION` (not checked).

## Business question

Where does the library define the same notion twice, prove again a statement that already follows from another library
result, or re-derive the same technique in several areas, and how much code is involved?

## Key finding

The duplication that matters is concentrated in a few places, not spread evenly. Of 37,290 declarations in 3,121 modules,
136 definition groups have identical binders, type and body under different names, but 80 of them are the vendored
`Upstream/` copies and 33 more are generated certificate families, case families, test copies or variants in one file;
only 23 are ordinary copies between two files. The large, real cases are: the vendored `Upstream/` tree, whose declarations have a
same-name, same-statement twin elsewhere in 408 of 590 cases (4,333 of 7,396 declaration lines), and which the rest of the
library already imports in part; the sphere-recognition lemmas of `Surfaces/` proved a second time in `PonzanoRegge/`
(13 pairs, about 400 lines); the Gaussian integral `∫ exp(−½ xᵀAx)` proved four times in four areas; about 50 small
basic lemmas (partial-derivative rules, derivative of a matrix inverse, sums over `piFinset`, signs, cardinalities of
four-element sets, integrability of continuous functions) restated in three to six areas each. Systematic families of near-identical lemmas (`Conv3/ChartCases`,
`Linear3/SaintVenantSigma`, `GR/Kerr*`, Racah certificates) account for about 5,900 lines and are not accidents, but
each is a candidate for one parametric statement. A bounded `exact?` run on 512 sampled theorems closes 38; 14 of them (2.7 %) are genuine one-step consequences of a
named result (9 of the library, 5 of Mathlib), the other 24 are definitional restatements or artifacts, so one-step
restatement exists but is small, and most repetition is of techniques, not of statements.

## Evidence

### Counts per area

`MEASURED`. Columns four to seven count declarations: all declarations of the area; those in groups of definitions with
identical binders, type and body (excluding `Upstream/` and generated families); those in groups of theorems with
identical statements under different names (at least 40 characters, excluding `Upstream/`); those in near-duplicate
pairs of different files (Jaccard similarity of 4-token shingles at least 0.7, body at least 200 characters, excluding
the two case families `ChartCases` and `GR/Kerr*`; a declaration counts once per pair).

| Area | Files | Lines | Declarations | In identical-body definition groups | In identical-statement theorem groups | In near-duplicate cross-file pairs |
|---|---:|---:|---:|---:|---:|---:|
| Spacetime | 547 | 87590 | 4145 | 0 | 61 | 50 |
| Lorentz | 274 | 54175 | 3478 | 3 | 13 | 40 |
| OperatorAlgebras | 272 | 57515 | 3473 | 13 | 24 | 11 |
| Regge | 216 | 48510 | 2907 | 9 | 8 | 168 |
| Asymptotics | 224 | 45975 | 2519 | 6 | 4 | 9 |
| PL | 224 | 47375 | 2240 | 2 | 8 | 3 |
| SpinFoam | 119 | 26184 | 2118 | 21 | 19 | 16 |
| GR | 141 | 30753 | 2110 | 13 | 8 | 21 |
| TuraevViro | 88 | 18021 | 1446 | 2 | 8 | 10 |
| Canonical | 112 | 19345 | 1312 | 3 | 8 | 6 |
| Dirac | 65 | 15079 | 1005 | 0 | 1 | 3 |
| Poincare | 57 | 10891 | 865 | 2 | 3 | 0 |
| Geometry | 150 | 20798 | 777 | 0 | 0 | 11 |
| TemperleyLieb | 46 | 12493 | 754 | 0 | 6 | 3 |
| Spin4 | 24 | 10299 | 748 | 1 | 0 | 2 |
| PonzanoRegge | 42 | 13075 | 716 | 1 | 6 | 22 |
| Cosmology | 78 | 9555 | 606 | 0 | 0 | 2 |
| Upstream | 46 | 9755 | 592 | 0 | 0 | 0 |
| Gauge | 61 | 9980 | 588 | 0 | 0 | 3 |
| FieldTheory | 38 | 7346 | 580 | 0 | 0 | 1 |
| Bundles | 25 | 7536 | 565 | 0 | 3 | 0 |
| NCG | 27 | 5156 | 521 | 6 | 0 | 1 |
| Surfaces | 25 | 8537 | 489 | 0 | 1 | 16 |
| Oscillatory | 17 | 6430 | 385 | 0 | 0 | 1 |
| HarmonicAnalysis | 40 | 5701 | 341 | 1 | 5 | 1 |
| Tests | 24 | 3168 | 286 | 2 | 2 | 13 |
| GFT | 25 | 4460 | 278 | 0 | 0 | 0 |
| CausalSets | 25 | 3883 | 276 | 0 | 0 | 0 |
| Recoupling | 15 | 5521 | 272 | 0 | 5 | 3 |
| SU2 | 9 | 3089 | 242 | 1 | 4 | 1 |
| FourD | 6 | 1920 | 178 | 0 | 0 | 0 |
| Geodesic | 23 | 5806 | 141 | 0 | 0 | 1 |
| ODE | 18 | 4050 | 120 | 0 | 0 | 0 |
| DynamicalTriangulations | 9 | 1370 | 86 | 0 | 0 | 1 |
| QuantumGroups | 4 | 647 | 85 | 0 | 0 | 0 |
| QM | 4 | 463 | 46 | 0 | 0 | 0 |
| **Total** | 3121 | 622485 | 37290 | 86 | 197 | 419 |

### Notions defined twice

`MEASURED` unless marked. 136 groups (314 definitions) of `def`/`abbrev` with identical binders, type and body under
different names, by kind:

| Kind | Groups |
|---|---:|
| vendored copy (`Upstream/` against an original) | 80 |
| case family or generated certificate family | 19 |
| copy in a `Tests` file | 11 |
| parallel variants in one file | 3 |
| ordinary copy between two files of the library | 23 |

The 23 ordinary copies are mostly one-line abbreviations of local sets, for example `PL.cross` and `PL.Schoenflies.cross`,
`GR.eucRegion` and `GR.schRegion`, `Poincare.minkowski` and `Lorentz.Poincare.mink`, `Spinor.eps` and `SpinorHelicity.epsU`,
`Canonical.MatConn` and `Canonical.Fl`, `Spin4.torusExp` and `SU2.curveZ` (129 characters).

Same notion on a different carrier, found by shared short names across areas (413 short names of definitions occur in at
least two areas; most are accidental, these are the ones read and judged to be one notion) `PROXY`:

- Irreducibility of a representation: `HarmonicAnalysis.MatrixRep.IsIrreducible`, `HarmonicAnalysis.UnitaryMatrixRep.IsIrreducible`,
  `OperatorAlgebras.CCRRep.IsIrreducible`, `Lorentz.Poincare.IsIrreducible`, `Poincare.IsIrreducibleRep`,
  `Lorentz.SL2R.IsTopologicallyIrreducible`; Mathlib defines `IsIrreducible` for representations
  (`Mathlib/RepresentationTheory/Irreducible.lean`) and the vendored `Upstream/SU2Spin` imports that file.
- Partial derivative `pd`: `pd` (`Spacetime/Curvature.lean:38`, root namespace), `FieldTheory.Forest.pd`
  (`FieldTheory/Forest/Partial.lean:20`, general index type and Banach target), `Spinor.pd` (`GR/ZeroRestMass.lean:310`, complex
  coordinates); `dirDeriv` is defined four times (`Canonical/ADM.lean:129`, `Spacetime/LieDerivation.lean:34`,
  `Spacetime/PenroseSingularity/NullVariation.lean:23`, `Spacetime/WaveEquationGreenOperators/Model.lean:71`).
- Bilinear pairing: `pairing` is defined five times with different meanings (`Poincare`, `Geodesic.Gauss`, `Gauge.Constraints`,
  `Lorentz.Density`, `Lorentz.Poincare`), `gram` four times (`Regge/AreaRegge`, `HarmonicAnalysis.Unitarisable`, `Lorentz.SU2Decomposition`,
  `Spacetime/HypersurfaceNormal`): shared name, different objects, so these are naming collisions, not duplicates.
- Surface notion: `Surfaces.IsSurface` and `PR.IsSurfaceSphere` (`PonzanoRegge/SphereRecognition.lean`) with 13 lemma pairs
  (next section).
- Combinatorial manifold: `PR.IsCombManifold` (3-complexes), `PL.SComplex.IsClosedCombManifold`, `PL.IsCombManifold4`,
  `DynamicalTriangulations.IsCombManifold4In`, `FourD`'s own complex type: related by `isCombManifold_iff` lemmas in three
  areas (`DynamicalTriangulations`, `PL`, `PonzanoRegge`); not judged duplicates.

### Theorems that follow from another library result

1. Identical statements under different names. `MEASURED`, excluding `Upstream/`: 94 groups (197 theorems); 61 groups span
   at least two files, 13 at least two areas (the rest lie in one file, for example `NondegMetric.coordMetric_chart_change` and
   `coordMetric_chart_change`, both in `Spacetime/VolumeMeasure.lean`). Most are restatements in a new namespace; the 13
   cross-area groups need a reader to decide whether the namespaces mean the same object.
2. One-step wrappers. `PROXY` (regular-expression classification of the proof text): 2,755 theorems have a proof that is a
   single application of one named result, at most 160 characters; for 443 the named result is a theorem of the library in
   another file (areas: `PL` 60, `Spacetime` 50, `Lorentz` 45, `Regge` 42, `OperatorAlgebras` 37, `Poincare` 32). Most are
   specialisations; the list is a starting point for a reader, not a list of duplicates.
3. Bounded `exact?` on a sample. The run: 512 theorems of 102 modules (modules of at most 450 lines, up to three per area, up to six theorems per module,
   seed fixed), the proof of each replaced by `by exact?` inside a copy of its module, default `maxHeartbeats`. `MEASURED`.

   | Outcome | Theorems |
   |---|---:|
   | closed by `exact?` | 38 (7.4 %) |
   | not closed | 419 (81.8 %) |
   | stopped at the heartbeat limit (200,000) | 43 (8.4 %) |
   | statement or module error | 7 |
   | no result | 5 |

   Of the 38 closed: 21 are definitional restatements (the goal closes by `rfl`, `Eq.symm`, `Complex.ext rfl rfl`,
   `List.map_inj.mp rfl`, `isOpen_univ`; mostly `*_apply` lemmas), 3 are artifacts (the statement is data and `exact?`
   returned a type), and 14 are one-step consequences of a named result. The 14, with the length in lines of the original proof:

   | Theorem (file:line, proof lines) | Closed by | Kind |
   |---|---|---|
   | `DynamicalTriangulations.dtAction3_S3_14_23` (`DynamicalTriangulations/Tests3.lean:43`, 5) | `dtAction3_move23` (`DynamicalTriangulations/Action3.lean:93`) | library |
   | `SpinorHelicity.angleBr_smul_left'` (`GR/BCFWFactorization.lean:303`, 3) | `angleBr_smul_left` (`GR/SpinorHelicity.lean:229`) | library |
   | `CARShale.parseval_sq` (`OperatorAlgebras/CARShaleNec.lean:230`, 13) | `hasSum_norm_sq_inner_basis`, declared in `OperatorAlgebras/HilbertSchmidtBasis.lean:27` and again in `OperatorAlgebras/TraceClass/Basic.lean:86` | library |
   | `TraceClass.trace_eq_of_hilbertBasis` (`OperatorAlgebras/TraceClass/GeneralIdeal.lean:130`, 5) | `trace_eq_of_hilbertBasis_unconditional` (same file, 120) | library |
   | `PR.TreeConnected.flatOn` (`PonzanoRegge/TriangulationIndependence/Cocycle.lean:98`, 5) | `flatOn_iff_of_eqvGen_exchange` (same file, 87) | library |
   | `Regge.Conv3.christoffel_one` (`Regge/Conv3/JetSlice.lean:246`, 4) | `christoffel_const`, declared in `Spacetime/Curvature.lean:116` and again in `Spacetime/ConjugatePoints/Jacobi.lean:56` | library |
   | `SU2.σ_apply` (`SU2/Completeness.lean:221`, 2) | `exp_smul_injective` (`SU2/Differential.lean:33`; a copy is in `Upstream/SU2Spin/Differential.lean:37`) | library |
   | `SpinFoam.EPRLStateSum.neg_one_pow_sq'` (`SpinFoam/EPRLStateSum/SortedVertex.lean:38`, 2) | `negOnePow_mul_self` (`SpinFoam/EPRLStateSum/NodeRecoupling.lean:22`) | library |
   | `Surfaces.isOrientation_pull` (`Surfaces/Relabel.lean:145`, 18) | `ho.rot`, a projection of the hypothesis | library |
   | `Canonical.trace_cyc3` (`Canonical/KineticCovariance.lean:36`, 4) | `trace_mul_cycle'` | Mathlib |
   | `Surfaces.ne_of_pair_card` (`Surfaces/Arc.lean:78`, 4) | `card_pair_eq_two_iff` | Mathlib |
   | `SU2.isSl2Triple_ops` (`SU2/Completeness.lean:135`, 10) | `LinearEquiv.map_ne_zero_iff` | Mathlib |
   | `Canonical.extChartAt_modelSpace` (`Canonical/HypersurfaceBridge.lean:21`, 4) | `extChartAt_model_space_eq_id` | Mathlib |
   | `Poincare.card_spinHalf_fibre` (`Poincare/MassCasimir.lean:41`, 2) | `Fintype.card_fin` | Mathlib |

   Reading: 14 of 512 (2.7 %, Wilson 95 % interval 1.6 % to 4.5 %) are one-step consequences, and for most the proof is
   already that one step (2 to 5 lines), so these are thin wrappers, not duplicated work; the exceptions are `parseval_sq`
   (13 lines to one) and `isOrientation_pull` (18 lines to one). If the rate carried over to the 28,655 theorems outside
   `Upstream/` it would be about 470 to 1,300 theorems, `PROXY` (the sample is of small modules, not random over the
   library). More useful than the count: three of the closing lemmas are themselves declared twice in the library
   (`hasSum_norm_sq_inner_basis`, `christoffel_const`, `exp_smul_injective` against its `Upstream` copy). The 43 stops
   at the heartbeat limit say nothing about the statements.
4. Hand-picked leaf lemmas, each checked by compiling a short proof from Mathlib only `MEASURED`:
   `neg_one_pow_eq_of_mod` is stated identically in four areas (`Spin4/Intertwiner4.lean:632`,
   `SpinFoam/EPRLStateSum/SignedVertex.lean:47`, `PonzanoRegge/BEPositive.lean:34`, `SU2/Recoupling6j.lean:147`) and follows from
   Mathlib's `neg_one_pow_eq_pow_mod_two` by `rw [neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]`;
   `card_four` (`Finset` of four distinct elements has four elements) is stated three times
   (`SpinFoam/EPRLStateSum/BoneCollapse.lean:61`, `PonzanoRegge/Amplitude.lean:161`, `Regge/D4/Manifold.lean:50`) and closes by
   `simp [Finset.card_insert_of_notMem, *]`; `pd_congr` (`Spacetime/RiemannSymmetry.lean:43`, `GR/Schwarzschild.lean:37`)
   is `unfold pd; rw [h.fderiv_eq]` with Mathlib's `Filter.EventuallyEq.fderiv_eq`; the first copy is `simp only [pd, h.fderiv_eq]`.

### Techniques re-derived in several areas

`PROXY` (declaration names matching a pattern; a high count shows where a technique is used, and a count in many areas
shows where it is likely to have been written more than once, not that it was). Counts exclude `Upstream/`.

| Family | Pattern | Declarations | Modules | Areas | Largest areas |
|---|---|---:|---:|---:|---|
| Gaussian integrals | `gauss` | 202 | 55 | 10 | OperatorAlgebras 68, Oscillatory 46, Geometry 44, Asymptotics 16 |
| Partial-derivative calculus on ℝⁿ | `pd_*`, `contDiff_pd` | 311 | 109 | 9 | Spacetime 98, GR 90, Geometry 38, Canonical 32 |
| Christoffel symbols | `christoffel` | 134 | 70 | 7 | Spacetime 82, Regge 12, Canonical 11, GR 10 |
| Pachner and bistellar moves | `pachner`, `bistellar`, `move23`, ... | 220 | 44 | 7 | PonzanoRegge 97, PL 63, Tests 22, TuraevViro 19 |
| Schur orthogonality and matrix coefficients | `schur`, `matrixCoeff`, `mcoef` | 124 | 47 | 8 | Lorentz 95, HarmonicAnalysis 13, Oscillatory 5, TemperleyLieb 4 |
| Ladder (raising and lowering) operators | `ladder`, `ladUp`, `ladDown` | 97 | 36 | 5 | Lorentz 83, Recoupling 7, SpinFoam 3, OperatorAlgebras 3 |
| Haar integrals | `haar` | 82 | 36 | 7 | Lorentz 37, Asymptotics 19, Poincare 8, SpinFoam 7 |
| Euler characteristic | `euler` | 88 | 38 | 14 | Surfaces 17, PL 14, Asymptotics 12, GFT 8 |
| Cut-off and bump functions | `bump`, `cutoff` | 70 | 30 | 11 | OperatorAlgebras 20, Lorentz 15, Oscillatory 13, Geometry 8 |
| Reindexing finite sums | `sum_reindex`, `sum_piFinset`, ... | 18 | 10 | 5 | Recoupling 6, SpinFoam 6, Spin4 2, TuraevViro 2 |
| Signs `(-1)^n` | `neg_one_pow` | 20 | 18 | 7 | SpinFoam 6, TuraevViro 5, Spin4 3, PonzanoRegge 2 |
| Derivative of a matrix inverse | `inv_entry`, `fderiv_inv` | 18 | 14 | 3 | Spacetime 8, Canonical 5, Gauge 5 |
| Integrability of continuous functions | `integrable_of_continuous`, ... | 11 | 11 | 6 | Asymptotics 3, Lorentz 3, OperatorAlgebras 2, Spin4 1 |


Concrete repeated proofs, each read and compared (`MEASURED` for the statements, `PROXY` for "same technique"):

- Multivariate Gaussian integral, `∫ exp(−½ xᵀAx) = (√2π)ⁿ/√det A`: `Asymptotics/GaussianIntegralPi.lean:81`
  `integral_exp_neg_mul_quadForm` (50 lines, `Fin n → ℝ`, positive definite), `FieldTheory/Gaussian/Integral.lean:113`
  `integral_exp_neg_half_quad` (22 lines, `EuclideanSpace`), `OperatorAlgebras/ShaleNecessity.lean:146`
  `integral_exp_neg_half_quad_pi` (9 lines, `ι → ℝ`), `Oscillatory/Gaussian.lean:633` `integral_gauss_eq_invSqrtDet` (102 lines,
  complex symmetric matrix with positive real part). The complex statement implies the real ones; the three real ones state
  the same formula on three carriers.
- Derivative of a matrix inverse, entrywise: 11 theorems (223 lines) named `*_inv_entry` in `Canonical/MatrixSmooth.lean`,
  `Canonical/MatrixInverseAt.lean`, `Gauge/MatrixInverse.lean`, `Spacetime/VariationDet.lean`, `Spacetime/VariationExchange.lean`,
  `Spacetime/RicciContinuous.lean`, `Spacetime/PenroseSingularity/JacobiRiccati.lean`, `Spacetime/PenroseSingularity/JacobiMatrix.lean`,
  with the same names `differentiableAt_inv_entry` (3 files), `fderiv_inv_entry` (2 files), `contDiffAt_inv_entry` (2 files).
- Rules for `pd`: `pd_coord` (5 files), `pd_add` (3), `pd_congr` (2), `contDiff_pd` (4): 13 lemmas, 75 lines, in `Canonical`,
  `FieldTheory`, `GR`, `Geometry`, `Regge`, `Spacetime`.
- Splitting a sum over `Fintype.piFinset`: 14 lemmas (215 lines) `sum_piFinset_*` in `Spin4/Vertex.lean`, `Recoupling/Span.lean`,
  `Recoupling/Network.lean`, `SpinFoam/SNet.lean`, `SpinFoam/BarrettCraneValues.lean` (over `ℕ`, `ℚ`),
  `SpinFoam/EPRLStateSum/VertexPerm.lean`, `SpinFoam/EPRLStateSum/PiFive.lean`.
- Continuity implies integrability on a compact space: `integrable_of_continuous` in `Spin4/Haar.lean:48`,
  `Canonical/ProjectiveLimitMeasure/Extension.lean:28`, `OperatorAlgebras/KernelHilbertSchmidt.lean:52`,
  `OperatorAlgebras/Wasserstein.lean:51`.
- Ladder-operator adjointness on `(0, ∞)`: `ladder_adjoint_on_Ioi` (`Lorentz/SL2RPlancherel/DiscreteProfileImages.lean:27`) and
  `ladder_adjoint_boundary` (`Lorentz/SL2RPlancherel/LadderLocal.lean:19`) have identical statements and 68-line proofs.

## The ten largest cases

Sizes are the lines of the smaller copy of the duplicated declarations unless a total is stated. No refactoring was done.

| # | Case | Files | Size | Kind |
|---:|---|---|---:|---|
| 1 | Vendored copies | `Upstream/GeodesicExpansion/*` ↔ `Regge/Geodesic/*` (150 declarations), `Upstream/SU2Spin/*` ↔ `SU2/*` (118), `Upstream/SpinReps2/*` ↔ `PonzanoRegge/*` (87) and `SU2/*` (27), `Upstream/Spin4/*` ↔ `Spin4/*` (4) | 4,333 of 7,396 lines of `Upstream/` | intended copy; four library files import it (`Lorentz/PoincareIrreps/{Classification,SpinCasimir,Wigner}` import `Upstream/SU2Spin`; `Geometry/HeatKernel/WorldFunctionBounds` imports `Upstream/GeodesicExpansion`), so both versions are in the build |
| 2 | Generated and systematic families | `Regge/Linear3/SaintVenantSigma0..5` (3,018 lines, generated by `scripts/regge/gen_sv_sigma.py`), `Regge/Conv3/ChartCases0..5` (1,152 lines, 630 near-identical pairs), `GR/KerrControl.lean` + `GR/KerrJetEntries.lean` (1,014 lines, 535 pairs), `TuraevViro/Reflect/RacahCert*` (698 lines, generated by `scripts/qracah/`) | about 5,900 lines | case families; one parametric lemma each is possible |
| 3 | Sphere recognition proved twice | `PonzanoRegge/SphereRecognition.lean` (472 lines), `PonzanoRegge/SphereHomology.lean` (552) ↔ `Surfaces/Local.lean` (349), `Surfaces/Homology.lean` (177); 13 pairs with similarity 0.86 to 0.98, among them `link_triangle`, `eq_bdry`, `flip_lowers`, `remove_deg3`, `local_structure`, `ker_bd2`, `const_around` | 406 | notion (`PR.IsSurfaceSphere` against `Surfaces.IsSurface`) and its lemmas |
| 4 | Ponzano–Regge against Turaev–Viro model | `PonzanoRegge/Local.lean`, `PonzanoRegge/Amplitude.lean`, `PonzanoRegge/Move14.lean` ↔ `TuraevViro/Model.lean`: `tetAmp_eq`, `tetAmp_reindex`, `tetW_congr`, `weight_move14_eq`, `weight_move23`, `pachner23_local` (similarity 0.77 to 0.87) | 333 | theorems, parametrised by the 6j symbol |
| 5 | Schwarzschild computations | `GR/Schwarzschild.lean`, `GR/EuclideanSchwarzschild.lean` ↔ `Tests/Curvature.lean`: `schDD`/`wschDD`, `schΓ`/`wschΓ`, `ricci_sch`/`ricci_wsch`, `christoffel_sch`/`christoffel_wsch`, `pd_schD`/`pd_wschD`, `eucDD` (12 pairs, similarity 0.71 to 0.88) | 188 | a test file repeats the production computation |
| 6 | Gaussian integral | `Asymptotics/GaussianIntegralPi.lean`, `FieldTheory/Gaussian/Integral.lean`, `OperatorAlgebras/ShaleNecessity.lean`, `Oscillatory/Gaussian.lean` | 183 (four proofs) | technique |
| 7 | Ladder adjointness | `Lorentz/SL2RPlancherel/DiscreteProfileImages.lean`, `Lorentz/SL2RPlancherel/LadderLocal.lean` | 136 (2 × 68) | identical statement |
| 8 | Matrix-inverse differentiability | eight files in `Canonical`, `Gauge`, `Spacetime` (list above) | 223 | technique |
| 9 | `piFinset` sum splitting | seven files in `Spin4`, `Recoupling`, `SpinFoam` | 215 | technique |
| 10 | Rules for `pd` and small leaf lemmas | `pd_coord`, `pd_add`, `pd_congr`, `contDiff_pd` (13 lemmas); `neg_one_pow_eq_of_mod` ×4, `card_four` ×3, `integrable_of_continuous` ×4 | 75 + about 30 | technique; each follows from Mathlib in one or two lines |

## Implication

`PROXY`. Savings are real but modest against 622,485 lines: cases 3 to 10 total about 1,800 lines, case 2 about 5,900 lines
that are already generated or systematic, and case 1 is a decision about the `Upstream/` copies, not a clean-up. The
benefit of a methods index is larger than the benefit of deleting these copies: every case in the second half of the table
is a lemma that the author did not find, so the same lemma will be written a fifth time. The cheapest control is
`docs/methods.md` (one entry per technique) read before a new file, plus a name check of any lemma of the form
`<technique>_<shape>` against the declaration table (command below).

## Limitations

- The declaration parser is a regular-expression scanner, not Lean. It tracks `namespace`/`end` but not `mutual`, so full
  names are approximate for a few files; counts are within about 1 % of `grep` (29,127 theorem and lemma
  declarations by the parser, 28,811 by `grep` for lines starting with `theorem` or `lemma`). `MEASURED` for the counts,
  `PROXY` for any statement about a specific declaration name.
- Identical statements and bodies are compared as normalised text; two declarations with the same text in different
  namespaces may mean different objects (the names `pairing` and `gram` above do). Duplicates with different text are not
  found, except through the shingle similarity, which needs a body of at least 200 characters.
- `exact?` is a weak oracle: it finds one-step consequences only. On six statements of the library tried by hand
  (`neg_one_pow_eq_of_mod`, `card_four`, a `deriv` analogue of `pd_congr`, `sum_piFinset_succ`, `integrable_of_continuous`,
  the real Gaussian integral) it closed only the `deriv` analogue; two of the other five (`neg_one_pow_eq_of_mod`, `card_four`) are known to compile in
  one or two lines from Mathlib and `exact?` does not find them; for the remaining three it is not known whether Mathlib proves them. The sample count
  is therefore a lower bound for "follows from another result", `PROXY`.
- The sample covers modules of at most 450 lines in 34 areas, three modules per area, at most six theorems per module;
  heavy modules and `Upstream/` are not sampled.
- Whether a duplicate is accidental or deliberate is not decided here (`Upstream/` is deliberate; generated families are
  deliberate).

## Method and commands

Run from the repository root at the snapshot. The scripts were scratch files; the logic is listed so that the numbers can
be reproduced.

1. Declaration table: every `Lightlike/**/*.lean` is scanned line by line, tracking `namespace`/`section`/`end` and
   `/- ... -/` comments; a declaration is a line matching
   `^(@[...])* (private|protected|noncomputable|...)* (theorem|lemma|def|abbrev|structure|class|inductive|instance)\s+name`,
   its statement is the text up to the first `:=`, its body the following indented lines. Result: 37,290 declarations
   (15,702 theorems, 13,425 lemmas, 7,312 definitions, 300 instances, 281 abbreviations, 231 structures, 32 inductives, 7 classes).
   Cross-check: `grep -rhE "^(theorem|lemma|private theorem|private lemma|protected theorem|protected lemma)\b" Lightlike | wc -l`
   gives 28,811; `grep -rhE "^(@\[[^]]*\] )?(noncomputable )?(def|abbrev|structure|class|inductive)\b" Lightlike | wc -l` gives 7,873.
2. Identical definitions and statements: group by the whitespace-free text of (binders and type, body) for `def`/`abbrev`, and
   of the statement for `theorem`/`lemma`, keeping groups with at least two distinct names.
3. Near duplicates: 4-token shingles of statement plus body, 48-function MinHash with 16 bands of 3 rows, exact Jaccard on
   candidate pairs, threshold 0.7, declarations with body of at least 200 characters (15,870 of them).
4. One-step wrappers: proof text of at most 160 characters matching `^(by (exact|simpa using|apply|refine) )?<name> ...` and
   containing none of `; <;> fun intro nlinarith simp field_simp ring norm_num omega positivity rw calc have constructor obtain cases`.
5. Technique families: declaration names matching a case-insensitive pattern (`gauss`, `neg_one_pow`, `pd_`, `inv_entry`, ...).
6. `exact?` sample: modules of at most 450 lines, at least three non-private theorems each (areas with such modules: 34), up to
   three modules per area and six theorems per module, random seed fixed; in a scratch copy of each module the proof of
   each sampled theorem is replaced by `by exact?`, so only earlier declarations of the module and its imports are visible,
   and the module is elaborated with `lean` against the full build (`LEAN_PATH` of the main checkout), default
   `maxHeartbeats`; a theorem counts as closed if `exact?` returns a term.
7. Used-in counts of `docs/methods.md`: import closure of `Lightlike/**` (direct `import Lightlike.*` lines, transitive),
   identifier tokens of every file.
