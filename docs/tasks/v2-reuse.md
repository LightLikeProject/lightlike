# v2.0 reuse check (2 December 2026)

Before any checklist of v2.0 (`docs/tasks/checklists.yaml`, the block `v2.0:`), each of its 25
milestones was searched for in Mathlib, the Physlib package, Tau Ceti, the other Lean projects
named below, and this library. Verdicts: **exists** (repository, file, declaration, licence),
**partly**, **in progress elsewhere** (an open pull request or a roadmap line, and who), or
**absent**.

**Importable** are Mathlib and the Physlib package (Physlib, PhyslibAlpha, QuantumInfo). Tau Ceti
builds on Mathlib master and Lean v4.37.0-rc1, and this library on Lean and Mathlib v4.35.0, so
Tau Ceti cannot be imported: it is cited or ported by hand. Copying a file needs a compatible
licence (Tau Ceti: Apache 2.0), attribution and the maintainers' approval.

## Method and what was searched

- **Snapshots** (shallow clones, read-only, nothing built), heads of 1–2 December 2026: Mathlib
  `7b706cc`, Physlib `511abd5`, Tau Ceti `fec2c299` (with its `formalization.yaml`), EpsilonEridani
  (`eic/EpsilonEridani`, `0a09fa7`), BishopWolf/physics (`05c8b3c`, MIT), not-gary/pachner,
  OSforGFF, OSreconstruction, aqft-lean, grlab, physicslib4, gaussian-field, bochner,
  hille-yosida, SpectralThm, OpenGA (all Apache 2.0), and Unsolved Science's formal submissions
  (`raidwaleed/lean-proofs`, `444a022`, no licence file).
- **How:** a grep of declaration names and docstrings per milestone, with the terms listed per
  chain (four read-only search passes, one per chain). Every **exists** verdict below names a
  declaration. Those for RN4, TW2, GC1, GC5 and CF5 were opened and read for this note; the others
  come from the search passes (PROXY: located by grep, not read line by line).
- **Open pull requests:** GitHub search, one call every 11 seconds, of the open pull requests of
  Mathlib, Physlib and Tau Ceti, for 41 terms (the list is in §8).
- **Discovery:** web searches for other Lean projects on VOAs, modular and theta functions,
  Feynman graphs and Connes–Kreimer, BRST/BV, planar maps and random matrices, principal bundles
  and Chern–Simons, ODE stability, twistors; and the Lean Zulip archive.
- **PhyslibARENA:** its address is https://physcode.org/arena/ (given by the maintainers, 2 Dec 2026). Its goals load by
  JavaScript and there is no repository, so it was not searched here; it is to be checked by hand per milestone at
  the v2.0 start. Nothing in the Physlib tree (the word occurs only as prose in one API map).
- **Not checked:** the TauCetiRoadmap repository; the FLT project; whether a Tau Ceti file
  compiles on Mathlib v4.35.0.

## Counts

| Verdict | Milestones |
|---|---|
| exists (in this library) | FT1, GC1, TW1, TW2, TW4 (conditional) |
| exists (elsewhere) | RN1 (Tau Ceti; a finite-intensity version is ours), RN4 (Tau Ceti) |
| partly | CF1, CF2, CF3, CF4, CF5, FT2, FT3, FT4, FT5, FT6, GC2, GC4, GC5, RN2, RN3, DS1, DS2 |
| absent | GC3 |
| total | 25 |

## 1. CFT: CF1–CF5

- **CF1, partly.** Mathlib `Mathlib/Algebra/Lie/Extension.lean`: `LieAlgebra.Extension`,
  `LieAlgebra.ofTwoCocycle`, `LieAlgebra.LieEquiv.ofCoboundary` (the coboundary trust check). Tau
  Ceti `Algebra/Lie/Loop/Cocycle.lean` (539 lines) classifies 2-cocycles on loop algebras by the
  recurrence the Virasoro cocycle needs; `Algebra/Lie/KacMoody/Verma.lean` (248) and
  `HighestWeight/Verma.lean` are Verma modules, not of Virasoro. Witt, Virasoro, the Shapovalov form
  and the Kac determinant: absent. **Elsewhere:** Kytölä, *Virasoro algebra and Sugawara
  constructions formally in Lean*, arXiv:2510.21741 (the Virasoro algebra as a central extension of
  the Witt algebra; abstract read, code location not stated). The Zulip thread "Virasoro algebra
  (and cohomology of the Witt algebra)" (January 2025): Kytölä, Tanimoto, Carnahan.
- **CF2, partly.** Tau Ceti `Algebra/Lie/Heisenberg/Fock.lean` (483;
  `HeisenbergFockSpace.modeOperator_commutator`), `Algebra/Lie/Current/NormalOrder.lean` (497),
  `Current/Sugawara.lean` (207). No Virasoro relations with a central charge; bc and βγ: absent.
- **CF3, partly.** Mathlib `Mathlib/Algebra/Vertex/`: `VertexOperator`, `HVertexOperator`, no
  axioms. Tau Ceti `Algebra/Vertex/` (6016 lines; `Axioms.lean` 244, `VertexOperator.lean` 265,
  `Reconstruction.lean` 398) and `Algebra/Lie/Heisenberg/VertexAlgebra.lean` (289;
  `formalVertexAxioms`, `isLocalOfOrder_bosonField`): the Heisenberg vertex algebra, without a
  conformal vector, character or lattice VOA. **Elsewhere: LeanVOA** (Popov–Rastelli,
  arXiv:2611.06616, `github.com/Fedor-Popov/Lean_VOA`, Apache 2.0, Lean v4.35.0-rc3 and Mathlib
  `b63f6e8a`): `VOA.heisenbergVOA`, `VOA.VirModule.virasoroVOA`, `VOA.LatGen.latticeVOAGen` (the
  lattice VOA of every positive-definite even lattice), Zhu's modular invariance, the Moonshine
  module (paper read; code not opened). **In progress, Mathlib:** Carnahan's vertex-algebra pull
  requests (#25822 experiments, #29764 "API up to residue products", HahnSeries pieces).
- **CF4, partly.** Mathlib `ModularForm.eta`, `eta_comp_eq_csqrt_I_inv`, `jacobiTheta`,
  `jacobiTheta_S_smul`, Poisson summation. Tau Ceti `JacobiTheta/Basic.lean` (407),
  `JacobiTheta/Periodicity.lean` (285), `DedekindEta/Transformation.lean` (468),
  `ThetaSeries/Inversion.lean` (195), `QPochhammer` (952); Jacobi's identity only in the
  eta-quotient form `siegelFunction_pow_four_add_add` (`SiegelFunction/GammaTwo.lean`, 281). No
  compact boson. **In progress, Mathlib:** WenrongZou's #46546 (`jacobiTheta₂` under τ ↦ τ + 1),
  #46550 (θ₂ and θ₄) and #46565 (upstreaming Jacobi's identity).
- **CF5, partly; the counting form is in this library.** `Lightlike.Tauberian.cardy_mz`
  (`Lightlike/Asymptotics/Tauberian/CardyRelative.lean`) is Mukhametzhanov–Zhiboedov eq. (1.8) with
  its error term, read and compared. The chiral case only for c = 1 (`free_boson_growth`); the
  exact Hardy–Ramanujan asymptotic: absent. The done-when differs from the source (§7).

## 2. QFT and RG: FT1–FT6

- **FT1, exists here.** `Lightlike.FieldTheory.integral_homogPoly_pow_graphs`
  (`Lightlike/FieldTheory/Gaussian/FeynmanGraphs.lean`, LL-0323, read): E_S[(V/d!)^m]/m! is the sum
  over Feynman graphs of W(Γ)/|Aut Γ|, one vertex type. The 35/384 check: LL-0319 and LL-0320.
  Physlib: [TODO] lines on symmetry factors and diagram generation
  (`Physlib/QFT/PerturbationTheory/FeynmanDiagrams/API-map.md`, lines 19–28).
- **FT2, partly.** Mathlib `Mathlib/RingTheory/HopfAlgebra/Convolution.lean`:
  `HopfAlgebra.ofAntipodeOfAdjoin`, `eq_antipode_of_convMul_id_eq_one`, `AlgHom.convGroup`.
  Connes–Kreimer, BPHZ and the Birkhoff decomposition: absent everywhere. In progress, Mathlib:
  Hopf-algebra pull requests #42857 (the tensor algebra) and #42775 (Hopf algebras from primitive
  generators), not Connes–Kreimer.
- **FT3, partly.** Mathlib `Meromorphic.Gamma` (`Mathlib/Analysis/Meromorphic/Complex.lean`); Tau
  Ceti `Analysis/SpecialFunctions/Gamma/Order.lean` (393), `Gamma/Residue.lean` (187),
  `Beta/Basic.lean` (1370; `integral_sq_add_sq_rpow`, the one-dimensional tadpole). Integrals
  continued in d: absent. EpsilonEridani's `tadpole` is a record with a given pole, not an integral.
- **FT4, partly.** Tau Ceti `ODE/ExponentialDichotomy/Hyperbolic.lean` (400),
  `ODE/LyapunovPerron/VectorField.lean` (516; `exists_localStableGraph_of_contDiffAt`, local stable
  and unstable manifolds at a hyperbolic zero); our AS2 files (`EH.field_eq_zero_iff`). No
  Hartman–Grobman, RG flow or Wilson–Fisher point anywhere.
- **FT5, partly (ingredients).** Tau Ceti `Algebra/Lie/Cohomology/ChevalleyEilenberg.lean` (430),
  `RingTheory/KoszulComplex/Basic.lean` (499), `KoszulComplex/Regular.lean` (174; acyclic for
  regular sequences); our linear reduction in `Lightlike/Gauge/`. BRST and BV: absent (a
  self-published Zenodo record on "BRST measure existence" was seen in a search and not used).
- **FT6, partly; Fenchel–Moreau exists in Tau Ceti.** `TauCeti.fenchelConjugate_flip_fenchelConjugate_eq`
  (`Analysis/Convex/FenchelMoreau.lean:212`, read): a proper convex lower-semicontinuous function on
  a locally convex space equals its biconjugate. `Conjugate.lean` 371, `FenchelMoreau.lean` 388,
  `Legendre.lean` 117 (`legendreTransformToReal_norm_sq_div_two`, the Gaussian check), about 2190
  lines with their dependencies. Mathlib's `1000.yaml` lists the theorem as not formalized. The 1PI
  generation in zero dimensions: absent. Physlib: [TODO] on the Legendre map
  (`Physlib/ClassicalMechanics/HamiltonianMechanics/API-map.md`, lines 46–49).

## 3. Gauge and constrained systems: GC1–GC5

- **GC1, exists here.** `Lightlike.Gauge.squareHolonomy_eq` (`Lightlike/Gauge/Connection/SmallLoop.lean`,
  read): the holonomy around a parallelogram is 1 + ε² F(η, ξ) + O(ε³). U(1): `squareHolonomy_uniformField`;
  flat: only pure gauge (`squareHolonomy_pureGauge`). No catalogue entry yet. Elsewhere: Tau Ceti
  `Geometry/Manifold/FiberBundle/Principal/` (Connection 245, Curvature 288, LocalPotential 515) and
  `DifferentialForm/Gauge/Curvature.lean` (237), which duplicate our `PrincipalCocycle` approach.
  **In progress, Mathlib:** #38374 "Principal Bundles, Connection 1-forms and the Frame Bundle".
- **GC2, partly here.** `Lightlike/Canonical/SpinNetworkBasis/`: `phiHilbertBasis`, `gaugeInv`,
  `gauge_mem_Wn`. The span theorem, the theta-graph dimensions and the non-invariant example are
  missing. Tau Ceti `RepresentationTheory/Compact/Invariants.lean` (285; `haarAverageMap`) and
  `Intertwiner/Dimension.lean` (151).
- **GC3, absent** in every repository. Physlib names Chern–Simons and BF only as [TODO]
  (`Physlib/QFT/TopologicalFieldTheory/API-map.md`, lines 54–58). Tools: Tau Ceti degree theory,
  `Geometry/Manifold/Degree/Integral.lean` (380; ∫ f*φ = deg · ∫ φ) and `Degree/Global.lean` (291).
- **GC4, partly here; the missing theorem exists in Tau Ceti.** Ours: constraints, Dirac brackets,
  linear reduction, the circle tests (`Lightlike/Gauge/`, methods entry "Constrained Hamiltonian
  systems"). Tau Ceti `Geometry/Symplectic/Hamiltonian/Reduction/ReducedSpace.lean` (575;
  `existsUnique_isSymplectic_mpullback_quotientMk_eq_mpullback`) on the quotient-manifold theorem
  `ProperSMul.instIsManifoldOrbitRelQuotient` (`Geometry/Manifold/GroupAction/Quotient.lean`,
  1416): Marsden–Weinstein reduction for a free proper action at a regular value. Import closure
  about 930 files.
- **GC5, partly here.** `Lightlike.Canonical.holstDensity_tetradConn` (`Lightlike/Canonical/Holst.lean`,
  read): on the tetrad connection the Holst density is ½ det e · R for every γ. The equivalence of
  the field equations, the Schwarzschild tetrad and the e = 0 check are missing.

## 4. Random geometry: RN1–RN4

- **RN1, exists.** Tau Ceti `Probability/PointProcess/Poisson/Basic.lean` (314;
  `IsPoissonRandomMeasure`), `Construction.lean` (170; `isPoissonRandomMeasure_poissonLaw`,
  σ-finite intensity), conditioning at the count level `cond_pi_poissonMeasure`. Ours, finite
  intensity: `Lightlike/CausalSets/PoissonProcessCounts/` (`cond_poissonProcess_count`, the
  binomial check `not_indepCount_sample`). `Lightlike/CausalSets/API-map.md` still says RN1 is not
  defined.
- **RN2, partly.** Tau Ceti `TauCeti.PermutationTriple` (Basic 640, IsoClass 385,
  EulerCharacteristic 282: `genus`, `ConnectedTriple`, `MarkedIsoClass`). Tutte's count and the
  Cori–Vauquelin–Schaeffer bijection: absent.
- **RN3, partly.** Tau Ceti `IsGaltonWatson`, `extinctionProb_eq_one_iff` (four files, 824 lines;
  the subcritical trust check); ours `catalan_isEquivalent`. The singularity of the generating
  function and γ = 1/2: absent.
- **RN4, exists in Tau Ceti.** `tendsto_integral_integral_pow_spectralMeasure_wignerMatrix'`
  (`Probability/RandomMatrix/SpectralMoment/Expected.lean:312`, read): the expected k-th spectral
  moment of a triangular Wigner array converges to the k-th moment of the semicircle;
  `integral_pow_two_mul_semicircleMeasure` (Catalan moments) and the Marchenko–Pastur moments
  `integral_pow_succ_marchenkoPastur_eq_sum_range`. Import closure about 120k lines: cite, do not
  port. **Elsewhere:** FredRaj3/SemicircleLaw (Lean, moment method, after Kemp's notes, Theorem
  2.3); the lean-lang.org/eval problem `wigner_semicircle` (statement only).

## 5. Dynamical systems: DS1–DS2

- **DS1, partly, in Tau Ceti.** `exists_norm_exp_smul_le_of_aeval_eq_zero` (exponential decay
  without symmetry; line 219, with a complex variant at line 159) is in Tau Ceti
  `Analysis/ODE/ExponentialDichotomy/Hyperbolic.lean` (400 lines), not in this library. No stability
  predicate; instability absent. **Elsewhere:** a Lean ODE preprint, arXiv:2602.13247 (Picard–Lindelöf, Grönwall, integral
  curves; from a search snippet).
- **DS2, partly.** ω-limits: Mathlib `omegaLimit`, Tau Ceti `Dynamics/Flow/OmegaLimit.lean` (76);
  periodic orbits: Tau Ceti `Flow.ClosedOrbit` (`Dynamics/Flow/ClosedOrbit.lean`, 1158); Jordan
  curves: Tau Ceti `IsJordanCurve` (intrinsic only) and **ours, the full Jordan curve theorem**
  `Lightlike.PL.jordan_curve_theorem` (LL-0125). The classification and Poincaré–Bendixson: absent
  in Lean. Isabelle/HOL has Poincaré–Bendixson (Immler–Tan, CPP 2020); lean-lang.org/eval has the
  statement `poincare_bendixson` only.

## 6. Twistor foundations: TW1, TW2, TW4

- **TW1, exists here.** `Lightlike.twistorLine_inf_ne_bot_iff` (LL-0242) and `kleinEquiv`. No
  explicit lemma "timelike separation gives skew lines".
- **TW2, exists here.** `Lightlike.Spinor.penroseNeg_isZrmNeg`, `penroseScalar_isZrmScalar`,
  `penrosePos_isZrmPos` (`Lightlike/GR/PenroseTransform.lean`, read; LL-0249). The wrong-degree
  check is missing. The library uses Adamo's convention (homogeneity 2h−2, opposite helicity sign);
  the milestone writes Penrose's −2h−2.
- **TW4, exists here, conditional.** `trueAmp_eq_ptN` (LL-0398, conditional on `ClosedClass`),
  `trueAmp_four`, `Gen5_closed`. The bad-shift check exists only as prose
  (`docs/notes/g3-074-true-mhv-plan.md`, line 17).
- Physlib: `Physlib/Relativity/Fermions/Weyl/API-map.md`, line 55, "A massless spinor field obeys
  the Weyl equation. [TODO]".

## 7. Differences between a done-when and its source (for the maintainers)

Each of these was read at its location; none changes a done-when here.

- **CF5.** Mukhametzhanov–Zhiboedov eq. (1.8) is about the integrated count F_ρ(Δ) = ∫₀^Δ ρ
  (error O(Δ^{−1/2})), and their entropy S_δ(Δ) is the log of the count in a window of width 2δ;
  ρ is a sum of delta functions, and they note that a pointwise estimate is not correct. The
  done-when says log ρ(Δ). The chiral formula 2π√(ch/6) is not stated there (their chiral Monster
  example is reread as (12, 12)).
- **FT2.** The BPHZ counterterm is the antipode **twisted by the renormalization map**, not the
  antipode: Kreimer, q-alg/9707029, "the antipode S[R[X]] coincides with the counterterm Z[X]";
  Connes–Kreimer, hep-th/9912092, eqs. (25)–(29) (C(Γ) = −T(R̄(Γ))) and (48) (γ₋ = χ_z ∘ C).
- **FT4.** The cited location, Delamotte cond-mat/0702365 §2.5.3, is about critical exponents in
  the local potential approximation of the non-perturbative RG; the one-loop φ⁴ flow in 4 − ε and
  ν = 1/2 + ε/12 are not there.
- **FT6.** The cited location, Delamotte eq. (2.29), is the delta-function limit of the regulator;
  the Legendre transform is eq. (2.24), and Γ is called the generating functional of the 1PI
  functions there. Fenchel–Moreau (convexity, involutivity) is not in Delamotte.
- **TW2.** A convention, not an error: the library follows Adamo (homogeneity 2h−2), the
  milestone Penrose (−2h−2); the review item names it.
- **GC3.** Matches Dunne eq. (60), S → S − 8π²κN with κ = integer/(4π) (eq. (61)), on ℝ³ with
  boundary conditions at infinity, up to the sign of the change. **GC5.** Matches Holst eqs. (1)–(4)
  ("the right theory … for all complex values of α").
- Not read (books with no open copy, or unreachable): DMS (CF2, CF4), Lepowsky–Li and
  Frenkel–Ben-Zvi (CF3), Perko (DS2), Hamilton (GC1), Huggett–Tod (TW2).
  Anderson–Guionnet–Zeitouni (RN4) was read later, for its statement card, and matches. Their comparisons are pending in the review items.

## 8. Open pull requests searched

Terms, in Mathlib, Physlib and Tau Ceti: Virasoro, Witt algebra, Verma module, vertex algebra,
vertex operator, Dedekind eta, jacobiTheta, theta function, modular form, Tauberian, Wick,
Feynman, Hopf algebra, Connes Kreimer, dimensional regularization, renormalization, BRST,
Chevalley-Eilenberg, Legendre transform, convex conjugate, Fenchel, principal bundle, connection
curvature, holonomy, Chern-Simons, symplectic, moment map, tetrad, Palatini, Poisson point
process, planar map, Galton-Watson, Catalan, semicircle, random matrix, Lyapunov,
Poincare-Bendixson, linearization stability, twistor, spinor helicity, Parke-Taylor.

Open pull requests that touch v2.0 (search of 2 December 2026; title, author):

| Milestone | Repository | Pull request |
|---|---|---|
| CF1, CF2 | Tau Ceti | #41245 "Segal-Sugawara Virasoro relations, degree implementation, and vacuum state" (chrisflav) |
| CF1 | Tau Ceti | #42799 Kac–Moody integrable modules and category O (chrisflav) |
| CF3 | Mathlib | #25822 experiments with vertex algebras, #29764 "API up to residue products" (ScottCarnahan) |
| CF3 | Tau Ceti | #50495, #50506 weak vertex modules (jcguu95) |
| CF4 | Mathlib | #46546, #46550, #46565 θ₂, θ₄ and Jacobi's identity (WenrongZou) |
| CF4 | Tau Ceti | #47523 Jacobi theta product and Γ₀(4) multiplier (chrisflav) |
| FT5 | Tau Ceti | #41262 the Chevalley–Eilenberg complex of a Lie algebroid (chrisflav) |
| GC1 | Mathlib | #38374 "Principal Bundles, Connection 1-forms and the Frame Bundle" (idontgetoutmuch) |
| GC1 | Physlib | #2260 "add PrincipalBundle module" (apalessandro) |
| GC5 | Physlib | #2132 "Full Gravitation theories formalization", PhyslibAlpha (BishopWolf) |
| RN1 | Tau Ceti | #41496 Poisson point measures characterised from count paths (chrisflav); #50684 the doubled Poisson process (raresbuhai) |
| RN4 | Tau Ceti | #40691 free additive convolution, #41618 semicircular systems (chrisflav, mo271) |
| DS2 | Tau Ceti | #47362 nowhere-vanishing vector fields on a rectangle (rwst), matched by "Poincaré–Bendixson"; not opened |

The titles are as the search returned them; none of these pull requests was opened.
