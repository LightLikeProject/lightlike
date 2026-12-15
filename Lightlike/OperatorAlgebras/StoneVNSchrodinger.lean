import Lightlike.OperatorAlgebras.StoneVNSymplectic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# The Schrödinger representation and the Schrödinger form of the Stone-von Neumann theorem

Let `X` be a finite-dimensional real inner product space with its Lebesgue measure, and `X^#` its dual. The form
`ω((η₁, q₁), (η₂, q₂)) = η₁ q₂ - η₂ q₁` (Dereziński, eq. (16)) is symplectic on `X^# ⊕ X` (`omega`). The
**Schrödinger representation** (Dereziński, eq. (17)) is `(η, q) ↦ e^{i(ηx + qD)}` on `L²(X)`, `x` the position
and `D = -i∇` the momentum. Since `[ηx, qD] = -i ηq` is central, `e^{i(ηx + qD)} = e^{iηq/2} e^{iηx} e^{iqD}` and
`e^{iqD}` is the translation by `q`, so

  `(W(η, q) ψ)(x) = e^{i(η x + η q / 2)} ψ(x + q)`  (`schW`, `schW_apply`).

* `schrodingerRep`: this is a regular representation of the Weyl relations of `(X^# ⊕ X, ω)`, in the library's
  convention `W y W y' = e^{-iω(y, y')/2} W (y + y')` (Dereziński, p. 11).
* `schrodingerRep_isIrreducible`: it is irreducible (Dereziński, Theorem 3, p. 11).
* `stone_von_neumann_schrodinger`: every regular representation of the Weyl relations of `(X^# ⊕ X, ω)` on a
  Hilbert space is a Hilbert sum of closed invariant subspaces, on each of which it is unitarily equivalent to the
  Schrödinger representation (Dereziński, Theorem 4, p. 12, with `L²(X) ⊗ K` written as a Hilbert sum of copies of
  `L²(X)`); `isIrreducible_iff_schrodinger`: on a nonzero space it is irreducible iff it is unitarily equivalent to
  the Schrödinger representation.

* `stone_von_neumann_schrodinger_of_equiv`, `isIrreducible_iff_schrodinger_of_equiv`: the same for a regular
  representation of any real symplectic space `(V, ω)` with a symplectic isomorphism `S : (V, ω) ≃ (X^# ⊕ X, ω)`.
* `schW_momentum`, `schW_position`: `W(η, 0)` is the multiplication by `e^{iηx}` and `W(0, q)` the translation by
  `q`; `naive_phase_not_weyl`: without the factor `e^{iηq/2}` the Weyl relation fails.

The Fock form of these results, with the Fock representation of `ℂ^d` as the reference representation, is in
`StoneVN.lean` and `StoneVNSymplectic.lean`: `stone_von_neumann`, `isIrreducible_iff_finrank_vnRange`,
`stone_von_neumann_symplectic`, `stone_von_neumann_symplectic_of_equiv`, `SympCCRRep.isIrreducible_iff_finrank_vnRange`
and the linear Darboux theorem `exists_linearEquiv_symp`.

## Conventions

* Dereziński's `X` is a finite-dimensional real vector space. Here `X` carries an inner product; it is used only to
  fix the Lebesgue measure of `L²(X)` and the coordinates below. Every finite-dimensional real space carries one, and
  the operators `W(η, q)` do not depend on it. A different choice multiplies the Haar measure by a constant `c > 0`,
  and `ψ ↦ c^{-1/2} ψ` is a unitary between the two `L²` spaces commuting with every `W(η, q)`. The `_of_equiv` forms cover an arbitrary symplectic space.
* Dereziński's `L²(X) ⊗ K` (with `K` the multiplicity space) is written as a Hilbert sum `⨁ᵢ M i` of closed invariant
  subspaces, each unitarily equivalent to `L²(X)`: an orthonormal basis of the multiplicity space gives
  `L²(X) ⊗ K ≅ ⨁ᵢ L²(X)`, which is the form of `stone_von_neumann_symplectic_of_equiv`.
* `isIrreducible_iff_schrodinger` assumes `Nontrivial K`: on `K = 0` the zero representation is irreducible (it has
  no nonzero proper closed subspace) but is not equivalent to the Schrödinger representation, since `L²(X) ≠ 0`.

## Proof

With an orthonormal basis `b` of `X`, `T(η, q) = (⟪b_k, q⟫ - iη(b_k))_k` is a symplectic isomorphism
`(X^# ⊕ X, ω) ≃ (ℂ^d, Im⟪·,·⟫)` (`tEquiv`, `omega_eq_symp`). The Gaussian `Ω(x) = π^{-d/4} e^{-‖x‖²/2}` satisfies
`⟪Ω, W(η, q) Ω⟫ = e^{-(‖η‖² + ‖q‖²)/4} = e^{-‖T(η, q)‖²/4}` (`inner_gauss_schW`) and is cyclic (`gauss_cyclic`, by
the injectivity of the Fourier transform on integrable functions, `ae_eq_zero_of_fourier_eq_zero`). So the
Schrödinger representation in the coordinates `T` is a Fock representation (`schFock`): its commutant is the scalars,
so it is irreducible, and the unitary `L²(X) ≃ F(ℂ^d)` of `fockUnitary` transports the Fock form of the
Stone-von Neumann theorem (`stone_von_neumann_symplectic_of_equiv`) to the Schrödinger form.

## References

* J. Dereziński, *Introduction to representations of the canonical commutation and anticommutation relations*,
  Lecture Notes in Physics 695 (2006), Theorem 3, p. 11, and Theorem 4, p. 12.
-/

open MeasureTheory
open scoped InnerProductSpace Real ContDiff

universe u uK uV

set_option linter.unusedSectionVars false

namespace Lightlike.OperatorAlgebras.Schrodinger

variable (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

/-- `L²(X)` for the Lebesgue measure of the inner product space `X`. -/
noncomputable abbrev L2 := Lp ℂ 2 (volume : Measure X)

/-- **The symplectic form** `ω((η₁, q₁), (η₂, q₂)) = η₁ q₂ - η₂ q₁` on `X^# ⊕ X` (Dereziński, eq. (16)). -/
noncomputable def omega : LinearMap.BilinForm ℝ (Module.Dual ℝ X × X) :=
  LinearMap.mk₂ ℝ (fun a b => a.1 b.2 - b.1 a.2)
    (fun a a' b => by simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add]; ring)
    (fun c a b => by simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, map_smul, smul_eq_mul]; ring)
    (fun a b b' => by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun c a b => by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)

/-- The phase `e^{i(η x + η q / 2)}` of the Schrödinger Weyl operator `W(η, q)` at `x`. -/
noncomputable def phase (y : Module.Dual ℝ X × X) (x : X) : ℂ :=
  Complex.exp (Complex.I * ((y.1 x + y.1 y.2 / 2 : ℝ) : ℂ))

section Phase

variable {X}

theorem norm_phase (y : Module.Dual ℝ X × X) (x : X) : ‖phase X y x‖ = 1 := by
  rw [phase, Complex.norm_exp]
  simp

theorem continuous_phase (y : Module.Dual ℝ X × X) : Continuous (phase X y) := by
  have : Continuous fun x => y.1 x := y.1.continuous_of_finiteDimensional
  unfold phase
  fun_prop

theorem phase_zero (x : X) : phase X 0 x = 1 := by
  simp [phase]

theorem omega_apply (y₁ y₂ : Module.Dual ℝ X × X) : omega X y₁ y₂ = y₁.1 y₂.2 - y₂.1 y₁.2 := rfl

/-- The phases compose as the Weyl relation requires. -/
theorem phase_mul (y₁ y₂ : Module.Dual ℝ X × X) (x : X) :
    phase X y₁ x * phase X y₂ (x + y₁.2) =
      Complex.exp (-(Complex.I * ((omega X y₁ y₂ / 2 : ℝ) : ℂ))) * phase X (y₁ + y₂) x := by
  simp only [phase, omega_apply, ← Complex.exp_add, Prod.fst_add, Prod.snd_add, map_add,
    LinearMap.add_apply]
  congr 1
  push_cast
  ring

theorem omega_neg_self (y : Module.Dual ℝ X × X) : omega X (-y) y = 0 := by
  simp only [omega_apply, LinearMap.neg_apply, map_neg]
  ring

theorem omega_self_neg (y : Module.Dual ℝ X × X) : omega X y (-y) = 0 := by
  simp only [omega_apply, map_neg]
  ring

theorem ae_comp_add (q : X) {f g : X → ℂ} (h : f =ᵐ[volume] g) :
    (fun x => f (x + q)) =ᵐ[volume] fun x => g (x + q) :=
  (measurePreserving_add_right volume q).quasiMeasurePreserving.ae_eq_comp h

end Phase

theorem memLp_weyl (y : Module.Dual ℝ X × X) (ψ : L2 X) :
    MemLp (fun x => phase X y x * (ψ : X → ℂ) (x + y.2)) 2 (volume : Measure X) := by
  have h1 : MemLp (fun x => (ψ : X → ℂ) (x + y.2)) 2 volume :=
    (Lp.memLp ψ).comp_measurePreserving (measurePreserving_add_right volume y.2)
  exact h1.congr_norm ((continuous_phase y).aestronglyMeasurable.mul h1.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => by simp [norm_phase])

/-- The function `x ↦ e^{i(η x + η q / 2)} ψ(x + q)` as an element of `L²(X)`. -/
noncomputable def weylFun (y : Module.Dual ℝ X × X) (ψ : L2 X) : L2 X :=
  (memLp_weyl X y ψ).toLp _

section WeylFun

variable {X}

theorem weylFun_ae (y : Module.Dual ℝ X × X) (ψ : L2 X) :
    (weylFun X y ψ : X → ℂ) =ᵐ[volume] fun x => phase X y x * (ψ : X → ℂ) (x + y.2) :=
  (memLp_weyl X y ψ).coeFn_toLp

theorem weylFun_add (y : Module.Dual ℝ X × X) (ψ φ : L2 X) :
    weylFun X y (ψ + φ) = weylFun X y ψ + weylFun X y φ := by
  refine Lp.ext ?_
  filter_upwards [weylFun_ae y (ψ + φ), weylFun_ae y ψ, weylFun_ae y φ,
    Lp.coeFn_add (weylFun X y ψ) (weylFun X y φ), ae_comp_add y.2 (Lp.coeFn_add ψ φ)]
    with x h1 h2 h3 h4 h5
  rw [h4, Pi.add_apply, h1, h2, h3, h5, Pi.add_apply]
  ring

theorem weylFun_smul (y : Module.Dual ℝ X × X) (c : ℂ) (ψ : L2 X) :
    weylFun X y (c • ψ) = c • weylFun X y ψ := by
  refine Lp.ext ?_
  filter_upwards [weylFun_ae y (c • ψ), weylFun_ae y ψ, Lp.coeFn_smul c (weylFun X y ψ),
    ae_comp_add y.2 (Lp.coeFn_smul c ψ)] with x h1 h2 h3 h4
  rw [h3, Pi.smul_apply, h1, h2, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

theorem weylFun_zero (ψ : L2 X) : weylFun X 0 ψ = ψ := by
  refine Lp.ext ?_
  filter_upwards [weylFun_ae 0 ψ] with x h
  rw [h, phase_zero, one_mul, Prod.snd_zero, add_zero]

/-- **The Weyl relation** for the Schrödinger Weyl operators. -/
theorem weylFun_weylFun (y₁ y₂ : Module.Dual ℝ X × X) (ψ : L2 X) :
    weylFun X y₁ (weylFun X y₂ ψ) =
      Complex.exp (-(Complex.I * ((omega X y₁ y₂ / 2 : ℝ) : ℂ))) • weylFun X (y₁ + y₂) ψ := by
  refine Lp.ext ?_
  filter_upwards [weylFun_ae y₁ (weylFun X y₂ ψ), ae_comp_add y₁.2 (weylFun_ae y₂ ψ),
    Lp.coeFn_smul (Complex.exp (-(Complex.I * ((omega X y₁ y₂ / 2 : ℝ) : ℂ))))
      (weylFun X (y₁ + y₂) ψ), weylFun_ae (y₁ + y₂) ψ] with x h1 h2 h3 h4
  rw [h1, h3, Pi.smul_apply, h4, h2, smul_eq_mul, ← mul_assoc, phase_mul, Prod.snd_add, add_assoc,
    mul_assoc]

theorem norm_weylFun (y : Module.Dual ℝ X × X) (ψ : L2 X) : ‖weylFun X y ψ‖ = ‖ψ‖ := by
  rw [weylFun, Lp.norm_toLp, Lp.norm_def]
  congr 1
  have h0 : MemLp (fun x => (ψ : X → ℂ) (x + y.2)) 2 volume :=
    (Lp.memLp ψ).comp_measurePreserving (measurePreserving_add_right volume y.2)
  have h1 : eLpNorm (fun x => phase X y x * (ψ : X → ℂ) (x + y.2)) 2 volume =
      eLpNorm (fun x => (ψ : X → ℂ) (x + y.2)) 2 volume :=
    eLpNorm_congr_norm_ae (memLp_weyl X y ψ).aestronglyMeasurable h0.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simp [norm_phase])
  rw [h1]
  exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable ψ)
    (measurePreserving_add_right volume y.2)

end WeylFun

/-- **The Schrödinger Weyl operator** `W(η, q) = e^{i(ηx + qD)}` on `L²(X)`:
`(W(η, q) ψ)(x) = e^{i(η x + η q / 2)} ψ(x + q)`, with inverse `W(-η, -q)`. -/
noncomputable def schW (y : Module.Dual ℝ X × X) : L2 X ≃ₗᵢ[ℂ] L2 X where
  toFun := weylFun X y
  invFun := weylFun X (-y)
  map_add' := weylFun_add y
  map_smul' := weylFun_smul y
  left_inv ψ := by
    rw [weylFun_weylFun, neg_add_cancel, omega_neg_self, weylFun_zero]
    simp
  right_inv ψ := by
    rw [weylFun_weylFun, add_neg_cancel, omega_self_neg, weylFun_zero]
    simp
  norm_map' := norm_weylFun y

theorem schW_apply (y : Module.Dual ℝ X × X) (ψ : L2 X) :
    (schW X y ψ : X → ℂ) =ᵐ[volume] fun x => phase X y x * (ψ : X → ℂ) (x + y.2) :=
  (memLp_weyl X y ψ).coeFn_toLp

section Continuity

variable {X}

theorem continuous_dual (η : Module.Dual ℝ X) : Continuous fun x => η x :=
  η.continuous_of_finiteDimensional

/-- For a continuous compactly supported `g`, `s ↦ ⟪g, W(s v) g⟫` is continuous. -/
theorem continuous_inner_weyl_cc (v : Module.Dual ℝ X × X) {g : X → ℂ} (hgc : HasCompactSupport g)
    (hg : Continuous g) (hgm : MemLp g 2 (volume : Measure X)) :
    Continuous fun s : ℝ => ⟪hgm.toLp g, schW X (s • v) (hgm.toLp g)⟫_ℂ := by
  have hrw : ∀ s : ℝ, ⟪hgm.toLp g, schW X (s • v) (hgm.toLp g)⟫_ℂ =
      ∫ x, (starRingEnd ℂ) (g x) * (phase X (s • v) x * g (x + s • v.2)) := by
    intro s
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hgm.coeFn_toLp, weylFun_ae (s • v) (hgm.toLp g),
      ae_comp_add (s • v).2 hgm.coeFn_toLp] with x h1 h2 h3
    show ⟪(hgm.toLp g : X → ℂ) x, (weylFun X (s • v) (hgm.toLp g) : X → ℂ) x⟫_ℂ = _
    rw [h2, h1, h3, Prod.smul_snd]
    simp only [RCLike.inner_apply]
    ring
  simp only [hrw]
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgc
  have hη : Continuous fun x => v.1 x := continuous_dual v.1
  refine continuous_of_dominated (bound := fun x => C * ‖g x‖) (fun s => ?_) (fun s => ?_) ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    have : Continuous (phase X (s • v)) := continuous_phase _
    fun_prop
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [norm_mul, norm_mul, norm_phase, one_mul, Complex.norm_conj, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  · exact ((hg.integrable_of_hasCompactSupport hgc).norm).const_mul C
  · refine Filter.Eventually.of_forall fun x => ?_
    simp only [phase, Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, map_smul, smul_eq_mul]
    fun_prop

theorem tendsto_weyl_cc (v : Module.Dual ℝ X × X) {g : X → ℂ} (hgc : HasCompactSupport g)
    (hg : Continuous g) (hgm : MemLp g 2 (volume : Measure X)) :
    Filter.Tendsto (fun s : ℝ => schW X (s • v) (hgm.toLp g)) (nhds 0) (nhds (hgm.toLp g)) := by
  set φ := hgm.toLp g
  have hc := (continuous_inner_weyl_cc v hgc hg hgm).tendsto 0
  have h0 : schW X ((0 : ℝ) • v) φ = φ := by rw [zero_smul]; exact weylFun_zero φ
  rw [h0] at hc
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : ∀ s : ℝ, ‖schW X (s • v) φ - φ‖ =
      √(2 * ‖φ‖ ^ 2 - 2 * (⟪φ, schW X (s • v) φ⟫_ℂ).re) := by
    intro s
    rw [← Real.sqrt_sq (norm_nonneg (schW X (s • v) φ - φ)), norm_sub_sq (𝕜 := ℂ),
      LinearIsometryEquiv.norm_map, ← inner_conj_symm]
    simp only [RCLike.conj_re, RCLike.re_to_complex]
    congr 1
    ring
  simp only [hsq]
  have hlim : 2 * ‖φ‖ ^ 2 - 2 * (⟪φ, φ⟫_ℂ).re = 0 := by
    have h := inner_self_eq_norm_sq (𝕜 := ℂ) φ
    rw [RCLike.re_to_complex] at h
    rw [h]
    ring
  have hre : Filter.Tendsto (fun s : ℝ => (⟪φ, schW X (s • v) φ⟫_ℂ).re) (nhds 0)
      (nhds (⟪φ, φ⟫_ℂ).re) := (Complex.continuous_re.tendsto _).comp hc
  have := ((tendsto_const_nhds (x := 2 * ‖φ‖ ^ 2)).sub (hre.const_mul 2)).sqrt
  rwa [hlim, Real.sqrt_zero] at this

/-- **Strong continuity at `0`**, by density of the continuous compactly supported functions. -/
theorem tendsto_weyl_zero (v : Module.Dual ℝ X × X) (ψ : L2 X) :
    Filter.Tendsto (fun s : ℝ => schW X (s • v) ψ) (nhds 0) (nhds ψ) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε3 : (0 : ℝ) < ε / 3 := by positivity
  have hψ : MemLp (ψ : X → ℂ) 2 volume := Lp.memLp ψ
  obtain ⟨g, hgc, hgle, hgcont, hgm⟩ := hψ.exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num) (ε := ENNReal.ofReal (ε / 3)) (by simpa using hε3)
  set φ := hgm.toLp g
  have hd : dist ψ φ ≤ ε / 3 := by
    rw [dist_eq_norm, Lp.norm_def]
    have he : eLpNorm (⇑(ψ - φ)) 2 volume = eLpNorm (⇑ψ - g) 2 volume := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ψ φ, hgm.coeFn_toLp] with x h1 h2
      rw [h1, Pi.sub_apply, h2, Pi.sub_apply]
    rw [he]
    exact ENNReal.toReal_le_of_le_ofReal hε3.le hgle
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_weyl_cc v hgc hgcont hgm) (ε / 3) hε3] with s hs
  calc dist (schW X (s • v) ψ) ψ
      ≤ dist (schW X (s • v) ψ) (schW X (s • v) φ) + dist (schW X (s • v) φ) φ + dist φ ψ :=
        dist_triangle4 _ _ _ _
    _ < ε := by
      rw [LinearIsometryEquiv.dist_map, dist_comm φ ψ]
      linarith

theorem omega_smul_smul (a b : ℝ) (v : Module.Dual ℝ X × X) : omega X (a • v) (b • v) = 0 := by
  rw [omega_apply]
  simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, map_smul, smul_eq_mul]
  ring

/-- **Regularity**: `t ↦ W(t v) ψ` is continuous. -/
theorem continuous_weyl_line (v : Module.Dual ℝ X × X) (ψ : L2 X) :
    Continuous fun t : ℝ => schW X (t • v) ψ := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have key : (fun t : ℝ => schW X (t • v) ψ) =
      fun t => schW X (t₀ • v) (schW X ((t - t₀) • v) ψ) := by
    funext t
    show weylFun X (t • v) ψ = weylFun X (t₀ • v) (weylFun X ((t - t₀) • v) ψ)
    rw [weylFun_weylFun, omega_smul_smul, ← add_smul, add_sub_cancel]
    simp
  have h1 : Filter.Tendsto (fun t : ℝ => t - t₀) (nhds t₀) (nhds 0) :=
    tendsto_sub_nhds_zero_iff.2 Filter.tendsto_id
  have h2 := ((schW X (t₀ • v)).continuous.tendsto ψ).comp ((tendsto_weyl_zero v ψ).comp h1)
  rw [ContinuousAt, key]
  exact h2

end Continuity

/-- `ω` is symplectic. -/
theorem isSymplecticForm_omega : IsSymplecticForm (omega X) where
  antisymm a b := by rw [omega_apply, omega_apply]; ring
  nondeg a ha := by
    have h1 : a.1 = 0 := LinearMap.ext fun q => by simpa [omega_apply] using ha (0, q)
    have h2 : a.2 = 0 := (Module.forall_dual_apply_eq_zero_iff ℝ a.2).1 fun η => by
      simpa [omega_apply] using ha (η, 0)
    exact Prod.ext h1 h2

/-- **The Schrödinger representation** `(η, q) ↦ e^{i(ηx + qD)}` is a regular representation of the Weyl relations
of `(X^# ⊕ X, ω)` on `L²(X)` (Dereziński, eq. (17)). -/
noncomputable def schrodingerRep : SympCCRRep (omega X) (L2 X) where
  W := schW X
  W_zero := LinearIsometryEquiv.ext fun ψ => weylFun_zero ψ
  weyl v w ψ := weylFun_weylFun v w ψ
  continuous_line v ψ := continuous_weyl_line v ψ

/-! ## The symplectic isomorphism with `ℂ^d` -/

section Darboux

open Module

/-- `(η, q) ↦ (⟪b_k, q⟫ - i η(b_k))_k` for the standard orthonormal basis `b` of `X`. -/
noncomputable def tLin : (Module.Dual ℝ X × X) →ₗ[ℝ] (Fin (finrank ℝ X) → ℂ) where
  toFun y k := ((⟪stdOrthonormalBasis ℝ X k, y.2⟫_ℝ : ℝ) : ℂ) - Complex.I * ((y.1 (stdOrthonormalBasis ℝ X k) : ℝ) : ℂ)
  map_add' y y' := by
    funext k
    simp only [Prod.fst_add, Prod.snd_add, inner_add_right, LinearMap.add_apply, Pi.add_apply]
    push_cast
    ring
  map_smul' c y := by
    funext k
    simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, LinearMap.smul_apply, smul_eq_mul,
      RingHom.id_apply, Pi.smul_apply, Complex.real_smul]
    push_cast
    ring

/-- The inverse of `tLin`. -/
noncomputable def tInv : (Fin (finrank ℝ X) → ℂ) →ₗ[ℝ] (Module.Dual ℝ X × X) where
  toFun z := (∑ k, (-(z k).im) • innerₛₗ ℝ (stdOrthonormalBasis ℝ X k),
    ∑ k, (z k).re • stdOrthonormalBasis ℝ X k)
  map_add' z z' := by
    simp only [Pi.add_apply, Complex.add_im, Complex.add_re, neg_add, add_smul,
      Finset.sum_add_distrib, Prod.mk_add_mk]
  map_smul' c z := by
    simp only [Pi.smul_apply, Complex.smul_im, Complex.smul_re, smul_eq_mul, RingHom.id_apply,
      Prod.smul_mk, Finset.smul_sum, mul_smul, smul_neg, neg_smul]

theorem tLin_tInv (z : Fin (finrank ℝ X) → ℂ) : tLin X (tInv X z) = z := by
  funext k
  simp only [tLin, tInv, LinearMap.coe_mk, AddHom.coe_mk, inner_sum, inner_smul_right,
    LinearMap.sum_apply, LinearMap.smul_apply, innerₛₗ_apply_apply, smul_eq_mul,
    OrthonormalBasis.inner_eq_ite, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  apply Complex.ext <;> simp

theorem tInv_tLin (y : Module.Dual ℝ X × X) : tInv X (tLin X y) = y := by
  obtain ⟨η, q⟩ := y
  simp only [tLin, tInv, LinearMap.coe_mk, AddHom.coe_mk, Complex.sub_im, Complex.ofReal_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.sub_re,
    Complex.mul_re, zero_mul, one_mul, zero_sub, sub_zero, neg_neg, zero_add, mul_zero, sub_self]
  refine Prod.ext ?_ ?_
  · refine LinearMap.ext fun x => ?_
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, innerₛₗ_apply_apply,
      smul_eq_mul]
    conv_rhs => rw [← (stdOrthonormalBasis ℝ X).sum_repr' x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  · exact (stdOrthonormalBasis ℝ X).sum_repr' q

/-- **The symplectic isomorphism** `T : (X^# ⊕ X, ω) ≃ (ℂ^d, Im⟪·,·⟫)`,
`T(η, q) = (⟪b_k, q⟫ - i η(b_k))_k`. -/
noncomputable def tEquiv : (Module.Dual ℝ X × X) ≃ₗ[ℝ] EuclideanSpace ℂ (Fin (finrank ℝ X)) :=
  LinearEquiv.ofLinearMap (tLin X) (tInv X) (LinearMap.ext fun z => tLin_tInv X z)
    (LinearMap.ext fun y => tInv_tLin X y) ≪≫ₗ (WithLp.linearEquiv 2 ℝ (Fin (finrank ℝ X) → ℂ)).symm

theorem tEquiv_apply (y : Module.Dual ℝ X × X) (k : Fin (finrank ℝ X)) :
    tEquiv X y k = ((⟪stdOrthonormalBasis ℝ X k, y.2⟫_ℝ : ℝ) : ℂ) -
      Complex.I * ((y.1 (stdOrthonormalBasis ℝ X k) : ℝ) : ℂ) := rfl

theorem omega_eq_symp (y y' : Module.Dual ℝ X × X) :
    omega X y y' = symp _ (tEquiv X y) (tEquiv X y') := by
  rw [symp, PiLp.inner_apply]
  simp only [tEquiv_apply, RCLike.inner_apply, Complex.im_sum, omega_apply]
  have h1 : y.1 y'.2 = ∑ k, y.1 (stdOrthonormalBasis ℝ X k) * ⟪stdOrthonormalBasis ℝ X k, y'.2⟫_ℝ := by
    conv_lhs => rw [← (stdOrthonormalBasis ℝ X).sum_repr' y'.2]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have h2 : y'.1 y.2 = ∑ k, y'.1 (stdOrthonormalBasis ℝ X k) * ⟪stdOrthonormalBasis ℝ X k, y.2⟫_ℝ := by
    conv_lhs => rw [← (stdOrthonormalBasis ℝ X).sum_repr' y.2]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, mul_comm]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.mul_im, Complex.sub_im,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.neg_re, Complex.neg_im]
  ring

theorem norm_tEquiv_sq (y : Module.Dual ℝ X × X) :
    ‖tEquiv X y‖ ^ 2 = ∑ k, (y.1 (stdOrthonormalBasis ℝ X k)) ^ 2 + ‖y.2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hq : ‖y.2‖ ^ 2 = ∑ k, ⟪stdOrthonormalBasis ℝ X k, y.2⟫_ℝ ^ 2 := by
    rw [← (stdOrthonormalBasis ℝ X).repr.norm_map, EuclideanSpace.norm_sq_eq]
    simp [OrthonormalBasis.repr_apply_apply]
  rw [hq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tEquiv_apply, Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

end Darboux

/-! ## Fourier uniqueness -/

section FourierUnique

open scoped FourierTransform SchwartzMap

omit [FiniteDimensional ℝ X] in
/-- An integrable function whose Fourier transform vanishes identically is zero almost everywhere. -/
theorem ae_eq_zero_of_fourier_eq_zero [FiniteDimensional ℝ X] {f : X → ℂ} (hf : Integrable f)
    (h0 : ∀ w, 𝓕 f w = 0) : ∀ᵐ x ∂(volume : Measure X), f x = 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable
  intro g g_smooth g_cpt
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := g_cpt.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  set G : 𝓢(X, ℂ) := hg₁.toSchwartzMap hg₂
  set H : 𝓢(X, ℂ) := 𝓕⁻ G
  have hH : 𝓕 (H : X → ℂ) = (G : X → ℂ) := by
    rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
  have key : ∫ ξ, 𝓕 f ξ • H ξ = ∫ x, f x • 𝓕 (H : X → ℂ) x := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ X)
      Real.continuous_fourierChar continuous_inner hf H.integrable
  simp only [h0, zero_smul, integral_zero, hH] at key
  rw [key]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [G, Complex.real_smul, mul_comm]

end FourierUnique

/-! ## The Gaussian vacuum -/

section Gaussian

open Module

/-- `a_η = ∑_k η(b_k) b_k`, the vector representing `η` through the inner product. -/
noncomputable def dualVec (η : Module.Dual ℝ X) : X :=
  ∑ k, η (stdOrthonormalBasis ℝ X k) • stdOrthonormalBasis ℝ X k

theorem dual_apply_eq_inner (η : Module.Dual ℝ X) (x : X) : η x = ⟪dualVec X η, x⟫_ℝ := by
  conv_lhs => rw [← (stdOrthonormalBasis ℝ X).sum_repr' x]
  simp only [dualVec, map_sum, map_smul, smul_eq_mul, sum_inner, real_inner_smul_left]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem norm_dualVec_sq (η : Module.Dual ℝ X) :
    ‖dualVec X η‖ ^ 2 = ∑ k, (η (stdOrthonormalBasis ℝ X k)) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← dual_apply_eq_inner]
  simp only [dualVec, map_sum, map_smul, smul_eq_mul, sq]

/-- The normalisation `π^{-d/4}`, `d = dim X`. -/
noncomputable def gaussC : ℝ := π ^ (-(finrank ℝ X : ℝ) / 4)

theorem gaussC_pos : 0 < gaussC X := Real.rpow_pos_of_pos Real.pi_pos _

/-- The Gaussian `x ↦ π^{-d/4} e^{-‖x‖²/2}`. -/
noncomputable def gaussFun (x : X) : ℂ := ((gaussC X * Real.exp (-‖x‖ ^ 2 / 2) : ℝ) : ℂ)

theorem continuous_gaussFun : Continuous (gaussFun X) := by
  unfold gaussFun; fun_prop

theorem gaussFun_ne_zero (x : X) : gaussFun X x ≠ 0 := by
  unfold gaussFun
  exact_mod_cast (mul_pos (gaussC_pos X) (Real.exp_pos _)).ne'

theorem memLp_gauss : MemLp (gaussFun X) 2 (volume : Measure X) := by
  rw [memLp_two_iff_integrable_sq_norm (continuous_gaussFun X).aestronglyMeasurable]
  have hi := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := X) (b := 1) (by simp) 0 0).norm.const_mul
    (gaussC X ^ 2)
  refine hi.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [gaussFun, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, zero_mul, add_zero,
    neg_mul, one_mul, Complex.neg_re]
  rw [abs_of_pos (mul_pos (gaussC_pos X) (Real.exp_pos _)), mul_pow, sq (Real.exp _),
    ← Real.exp_add]
  congr 2
  norm_cast
  ring

/-- **The Gaussian vacuum** in `L²(X)`. -/
noncomputable def gauss : L2 X := (memLp_gauss X).toLp _

theorem gauss_ae : (gauss X : X → ℂ) =ᵐ[volume] gaussFun X := (memLp_gauss X).coeFn_toLp

theorem norm_sub_half_sq (u q : X) :
    ‖u + (-(1 / 2) : ℝ) • q‖ ^ 2 = ‖u‖ ^ 2 - ⟪u, q⟫_ℝ + ‖q‖ ^ 2 / 4 := by
  rw [norm_add_sq_real, norm_smul, inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

theorem norm_add_half_sq (u q : X) :
    ‖u + (-(1 / 2) : ℝ) • q + q‖ ^ 2 = ‖u‖ ^ 2 + ⟪u, q⟫_ℝ + ‖q‖ ^ 2 / 4 := by
  have : u + (-(1 / 2) : ℝ) • q + q = u + (1 / 2 : ℝ) • q := by module
  rw [this, norm_add_sq_real, norm_smul, inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- The integrand of `⟪Ω, W y Ω⟫` after the shift `x = u - q/2`. -/
theorem gauss_weyl_integrand (y : Module.Dual ℝ X × X) (u : X) :
    gaussFun X (u + (-(1 / 2) : ℝ) • y.2) *
        (phase X y (u + (-(1 / 2) : ℝ) • y.2) * gaussFun X (u + (-(1 / 2) : ℝ) • y.2 + y.2)) =
      ((gaussC X ^ 2 * Real.exp (-‖y.2‖ ^ 2 / 4) : ℝ) : ℂ) *
        Complex.exp (-1 * (‖u‖ : ℂ) ^ 2 + Complex.I * ⟪dualVec X y.1, u⟫_ℝ) := by
  have hθ : y.1 (u + (-(1 / 2) : ℝ) • y.2) + y.1 y.2 / 2 = ⟪dualVec X y.1, u⟫_ℝ := by
    rw [map_add, map_smul, smul_eq_mul, ← dual_apply_eq_inner]; ring
  have hE : -‖u + (-(1 / 2) : ℝ) • y.2‖ ^ 2 / 2 + -‖u + (-(1 / 2) : ℝ) • y.2 + y.2‖ ^ 2 / 2 =
      -‖y.2‖ ^ 2 / 4 + -‖u‖ ^ 2 := by
    rw [norm_sub_half_sq, norm_add_half_sq]; ring
  simp only [gaussFun, phase, hθ]
  push_cast [Complex.ofReal_exp]
  calc _ = (gaussC X : ℂ) ^ 2 * (Complex.exp (-(‖u + (-(1 / 2) : ℝ) • y.2‖ : ℂ) ^ 2 / 2 +
        -(‖u + (-(1 / 2) : ℝ) • y.2 + y.2‖ : ℂ) ^ 2 / 2) *
        Complex.exp (Complex.I * ⟪dualVec X y.1, u⟫_ℝ)) := by
          rw [Complex.exp_add]; ring
    _ = _ := by
      have hE' : -(‖u + (-(1 / 2) : ℝ) • y.2‖ : ℂ) ^ 2 / 2 + -(‖u + (-(1 / 2) : ℝ) • y.2 + y.2‖ : ℂ) ^ 2 / 2 =
          -(‖y.2‖ : ℂ) ^ 2 / 4 + -(‖u‖ : ℂ) ^ 2 := by exact_mod_cast hE
      rw [hE', Complex.exp_add, neg_mul, one_mul, Complex.exp_add]
      ring

theorem gaussC_sq_mul : (gaussC X : ℂ) ^ 2 * (π / 1 : ℂ) ^ ((finrank ℝ X : ℂ) / 2) = 1 := by
  rw [div_one]
  have h1 : (π : ℂ) ^ ((finrank ℝ X : ℂ) / 2) = ((π ^ ((finrank ℝ X : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow Real.pi_pos.le]; push_cast; ring_nf
  have h2 : gaussC X ^ 2 * π ^ ((finrank ℝ X : ℝ) / 2) = 1 := by
    rw [gaussC, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le, ← Real.rpow_add Real.pi_pos]
    rw [show -(finrank ℝ X : ℝ) / 4 * ((2 : ℕ) : ℝ) + (finrank ℝ X : ℝ) / 2 = 0 by push_cast; ring,
      Real.rpow_zero]
  rw [h1]
  exact_mod_cast h2

/-- **The vacuum expectation of the Schrödinger Weyl operators**:
`⟪Ω, W(η, q) Ω⟫ = e^{-(‖η‖² + ‖q‖²)/4}`. -/
theorem inner_gauss_schW (y : Module.Dual ℝ X × X) :
    ⟪gauss X, schW X y (gauss X)⟫_ℂ = Complex.exp (-((‖dualVec X y.1‖ ^ 2 + ‖y.2‖ ^ 2) / 4 : ℝ)) := by
  rw [L2.inner_def]
  have h1 : ∫ x, ⟪(gauss X : X → ℂ) x, (schW X y (gauss X) : X → ℂ) x⟫_ℂ =
      ∫ x, gaussFun X x * (phase X y x * gaussFun X (x + y.2)) := by
    refine integral_congr_ae ?_
    filter_upwards [gauss_ae X, schW_apply X y (gauss X), ae_comp_add y.2 (gauss_ae X)] with x h1 h2 h3
    rw [h2, h1, h3, RCLike.inner_apply]
    simp only [gaussFun, Complex.conj_ofReal]
    ring
  rw [h1, ← integral_add_right_eq_self _ ((-(1 / 2) : ℝ) • y.2)]
  simp only [gauss_weyl_integrand]
  rw [integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sq_norm_add (by simp) Complex.I (dualVec X y.1)]
  calc ((gaussC X ^ 2 * Real.exp (-‖y.2‖ ^ 2 / 4) : ℝ) : ℂ) *
        ((π / 1 : ℂ) ^ ((finrank ℝ X : ℂ) / 2) *
          Complex.exp (Complex.I ^ 2 * (‖dualVec X y.1‖ : ℂ) ^ 2 / (4 * 1)))
      = ((gaussC X : ℂ) ^ 2 * (π / 1 : ℂ) ^ ((finrank ℝ X : ℂ) / 2)) *
          (Complex.exp (-(‖y.2‖ : ℂ) ^ 2 / 4) *
            Complex.exp (Complex.I ^ 2 * (‖dualVec X y.1‖ : ℂ) ^ 2 / (4 * 1))) := by
        push_cast [Complex.ofReal_exp]; ring
    _ = _ := by
      rw [gaussC_sq_mul, one_mul, ← Complex.exp_add, Complex.I_sq]
      congr 1
      push_cast
      ring

theorem norm_gauss : ‖gauss X‖ = 1 := by
  have h := inner_gauss_schW X 0
  have h0 : schW X 0 (gauss X) = gauss X := weylFun_zero _
  have hd : dualVec X (0 : Module.Dual ℝ X × X).1 = 0 := by simp [dualVec]
  rw [h0, hd, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖gauss X‖ ^ 2 = 1 := by
    have : ((‖gauss X‖ ^ 2 : ℝ) : ℂ) = 1 := by simpa using h
    exact_mod_cast this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

end Gaussian

/-! ## Cyclicity of the vacuum -/

section Cyclic

open scoped FourierTransform

/-- **The Gaussian is cyclic**: the span of the vectors `W(η, q) Ω` is dense in `L²(X)`. Already the vectors
`W(η, 0) Ω = e^{iηx} Ω` span a dense subspace: a vector `φ` orthogonal to them makes the Fourier transform of the
integrable function `Ω φ` vanish, so `Ω φ = 0` almost everywhere, and `Ω > 0`. -/
theorem gauss_cyclic :
    (Submodule.span ℂ (Set.range fun y : Module.Dual ℝ X × X => schW X y (gauss X))).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro φ hφ
  rw [Submodule.mem_orthogonal] at hφ
  set f : X → ℂ := fun x => gaussFun X x * (φ : X → ℂ) x
  have hf : Integrable f := by
    refine (L2.integrable_inner (𝕜 := ℂ) (gauss X) φ).congr ?_
    filter_upwards [gauss_ae X] with x hx
    rw [hx, RCLike.inner_apply, gaussFun, Complex.conj_ofReal]
    simp only [f, gaussFun]
    ring
  have hF : ∀ w, 𝓕 f w = 0 := by
    intro w
    set η : Module.Dual ℝ X := (2 * π) • innerₛₗ ℝ w
    have h0 := hφ _ (Submodule.subset_span ⟨(η, 0), rfl⟩)
    rw [L2.inner_def] at h0
    rw [Real.fourier_eq', ← h0]
    refine integral_congr_ae ?_
    filter_upwards [gauss_ae X, schW_apply X (η, 0) (gauss X)] with x h1 h2
    rw [h2, RCLike.inner_apply]
    simp only [add_zero, f, phase, h1, gaussFun, map_mul, Complex.conj_ofReal, η, LinearMap.smul_apply,
      innerₛₗ_apply_apply, smul_eq_mul, map_zero, zero_div, ← Complex.exp_conj, Complex.conj_I, smul_eq_mul]
    rw [real_inner_comm]
    push_cast
    ring_nf
  have hz := ae_eq_zero_of_fourier_eq_zero X hf hF
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [hz] with x hx
  exact (mul_eq_zero.1 hx).resolve_left (gaussFun_ne_zero X x)

end Cyclic

/-! ## Irreducibility -/

/-- **A CCR representation whose commutant is the scalars is irreducible**: the orthogonal projection onto a closed
invariant subspace commutes with every `W f`. -/
theorem isIrreducible_of_commutant {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (R : CCRRep h K)
    (hC : ∀ C : K →L[ℂ] K, (∀ f ψ, C (R.W f ψ) = R.W f (C ψ)) → ∃ c : ℂ, ∀ ψ, C ψ = c • ψ) :
    R.IsIrreducible := by
  intro M hMc hM
  have : CompleteSpace M := hMc.completeSpace_coe
  have hP : ∀ f ψ, M.starProjection (R.W f ψ) = R.W f (M.starProjection ψ) := by
    intro f ψ
    have h1 : ψ - M.starProjection ψ ∈ Mᗮ := Submodule.sub_starProjection_mem_orthogonal ψ
    have h2 : R.W f (ψ - M.starProjection ψ) ∈ Mᗮ := by
      rw [Submodule.mem_orthogonal] at h1 ⊢
      intro u hu
      rw [← LinearIsometryEquiv.inner_map_map (R.W (-f)), R.W_neg_W]
      exact h1 _ (hM (-f) u hu)
    have h3 : R.W f (M.starProjection ψ) ∈ M := hM f _ (Submodule.starProjection_apply_mem M ψ)
    have hsplit : R.W f ψ = R.W f (M.starProjection ψ) + R.W f (ψ - M.starProjection ψ) := by
      rw [← map_add, add_sub_cancel]
    have h4 : M.starProjection (R.W f (ψ - M.starProjection ψ)) = 0 := by
      rw [Submodule.starProjection_apply, Submodule.orthogonalProjectionOnto_eq_zero_iff.2 h2]
      rfl
    rw [hsplit, map_add, Submodule.starProjection_eq_self_iff.2 h3, h4, add_zero]
  obtain ⟨c, hc⟩ := hC _ hP
  by_cases hb : M = ⊥
  · exact Or.inl hb
  · right
    obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    have hc1 : c = 1 := by
      have h := hc m
      rw [Submodule.starProjection_eq_self_iff.2 hm] at h
      have h' : (1 - c) • m = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
      rcases smul_eq_zero.1 h' with h'' | h''
      · exact (sub_eq_zero.1 h'').symm
      · exact absurd h'' hm0
    rw [eq_top_iff]
    intro ψ _
    have h := hc ψ
    rw [hc1, one_smul] at h
    rw [← h]
    exact Submodule.starProjection_apply_mem M ψ

/-- **The Schrödinger representation is a Fock representation** in the coordinates `T`, with the Gaussian vacuum. -/
noncomputable def schFock : FockRep (EuclideanSpace ℂ (Fin (Module.finrank ℝ X))) (L2 X) :=
  { (schrodingerRep X).toCCRRep (tEquiv X) (omega_eq_symp X) with
    Ω := gauss X
    norm_Ω := norm_gauss X
    cyclic := by
      have hr : (Set.range fun f => ((schrodingerRep X).toCCRRep (tEquiv X) (omega_eq_symp X)).W f (gauss X)) =
          Set.range fun y : Module.Dual ℝ X × X => schW X y (gauss X) := by
        ext ψ
        constructor
        · rintro ⟨f, rfl⟩
          exact ⟨(tEquiv X).symm f, rfl⟩
        · rintro ⟨y, rfl⟩
          refine ⟨tEquiv X y, ?_⟩
          show ((schrodingerRep X).toCCRRep (tEquiv X) (omega_eq_symp X)).W (tEquiv X y) (gauss X) = _
          rw [SympCCRRep.toCCRRep_W]
          rfl
      exact hr ▸ gauss_cyclic X
    vacuum_expectation := fun f => by
      show ⟪gauss X, schW X ((tEquiv X).symm f) (gauss X)⟫_ℂ = _
      rw [inner_gauss_schW]
      congr 3
      rw [norm_dualVec_sq, ← norm_tEquiv_sq, LinearEquiv.apply_symm_apply] }

theorem schFock_W (v : Module.Dual ℝ X × X) : (schFock X).W (tEquiv X v) = schW X v :=
  (schrodingerRep X).toCCRRep_W (tEquiv X) (omega_eq_symp X) v

/-- **The Schrödinger representation is irreducible** (Dereziński, Theorem 3, p. 11). -/
theorem schrodingerRep_isIrreducible : (schrodingerRep X).IsIrreducible := by
  rw [← (schrodingerRep X).isIrreducible_toCCRRep_iff (tEquiv X) (omega_eq_symp X)]
  exact isIrreducible_of_commutant _ fun C hC => commutant_scalar (schFock X) C hC

/-- The unitary `L²(X) ≃ F(ℂ^d)` carrying the Gaussian to the Fock vacuum. -/
noncomputable def schFockUnitary : L2 X ≃ₗᵢ[ℂ] FockSpace (EuclideanSpace ℂ (Fin (Module.finrank ℝ X))) :=
  fockUnitary (schFock X) (fockRepOf _)

theorem schFockUnitary_symm_fockW (v : Module.Dual ℝ X × X) (φ : FockSpace (EuclideanSpace ℂ (Fin (Module.finrank ℝ X)))) :
    (schFockUnitary X).symm (fockW (tEquiv X v) φ) = schW X v ((schFockUnitary X).symm φ) := by
  rw [LinearIsometryEquiv.symm_apply_eq]
  have := (fockUnitary_spec (schFock X) (fockRepOf _)).2 (tEquiv X v) ((schFockUnitary X).symm φ)
  rw [schFock_W] at this
  exact (this.trans (congrArg _ ((schFockUnitary X).apply_symm_apply φ))).symm

/-! ## Trust checks -/

section Trust

variable {X}

/-- `W(η, 0)` is the multiplication by `e^{iηx}`. -/
theorem schW_momentum (η : Module.Dual ℝ X) (ψ : L2 X) :
    (schW X (η, 0) ψ : X → ℂ) =ᵐ[volume] fun x => Complex.exp (Complex.I * η x) * (ψ : X → ℂ) x := by
  filter_upwards [schW_apply X (η, 0) ψ] with x hx
  rw [hx]
  simp [phase]

/-- `W(0, q)` is the translation by `q`. -/
theorem schW_position (q : X) (ψ : L2 X) :
    (schW X (0, q) ψ : X → ℂ) =ᵐ[volume] fun x => (ψ : X → ℂ) (x + q) := by
  filter_upwards [schW_apply X (0, q) ψ] with x hx
  rw [hx]
  simp [phase]

end Trust

/-- **Control**: without the factor `e^{iηq/2}` the phases `e^{iηx}` fail the Weyl relation. On `X = ℝ`, for
`y₁ = (0, π)`, `y₂ = (id, 0)` and `x = 0` the left side is `-1` and the right side is `i`. -/
theorem naive_phase_not_weyl :
    ¬ ∀ (y₁ y₂ : Module.Dual ℝ ℝ × ℝ) (x : ℝ),
      Complex.exp (Complex.I * y₁.1 x) * Complex.exp (Complex.I * y₂.1 (x + y₁.2)) =
        Complex.exp (-(Complex.I * ((omega ℝ y₁ y₂ / 2 : ℝ) : ℂ))) * Complex.exp (Complex.I * (y₁ + y₂).1 x) := by
  intro h
  have h1 := h (0, π) (LinearMap.id, 0) 0
  have e1 : Complex.exp (Complex.I * π) = -1 := by rw [mul_comm, Complex.exp_pi_mul_I]
  have e2 : Complex.exp (-(Complex.I * ((omega ℝ ((0 : Module.Dual ℝ ℝ), π) (LinearMap.id, 0) / 2 : ℝ) : ℂ))) =
      Complex.I := by
    have : -(Complex.I * ((omega ℝ ((0 : Module.Dual ℝ ℝ), π) (LinearMap.id, 0) / 2 : ℝ) : ℂ)) =
        ((π / 2 : ℝ) : ℂ) * Complex.I := by
      rw [omega_apply]; simp; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    simp
  rw [e2] at h1
  simp only [LinearMap.zero_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, zero_add,
    LinearMap.id_apply, e1, Prod.fst_add, mul_one] at h1
  have := congrArg Complex.re h1
  norm_num at this

variable {X}
variable {K : Type uK} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {V : Type uV} [AddCommGroup V] [Module ℝ V] {ωV : LinearMap.BilinForm ℝ V}

theorem schFockUnitary_schW (y : Module.Dual ℝ X × X) (φ : L2 X) :
    schFockUnitary X (schW X y φ) = fockW (tEquiv X y) (schFockUnitary X φ) := by
  apply (schFockUnitary X).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply, schFockUnitary_symm_fockW, LinearIsometryEquiv.symm_apply_apply]

/-- **The Stone-von Neumann theorem in Schrödinger form, for a fixed identification** (Dereziński, Theorem 4,
p. 12): for a regular representation `W` of the Weyl relations of a real symplectic space `(V, ωV)` on a Hilbert space
`K` and a symplectic isomorphism `S : (V, ωV) ≃ (X^# ⊕ X, ω_X)`, `K` is a Hilbert sum of closed invariant subspaces
`M i`, on each of which `W v` is unitarily equivalent to the Schrödinger operator `W(S v)` on `L²(X)`. -/
theorem stone_von_neumann_schrodinger_of_equiv (R : SympCCRRep ωV K) (S : V ≃ₗ[ℝ] Module.Dual ℝ X × X)
    (hS : ∀ x y, ωV x y = omega X (S x) (S y)) :
    ∃ (ι : Type uK) (M : ι → Submodule ℂ K),
      (∀ i, IsClosed (M i : Set K) ∧ ∀ v, ∀ w ∈ M i, R.W v w ∈ M i) ∧
      IsHilbertSum ℂ (fun i => M i) (fun i => (M i).subtypeₗᵢ) ∧
      ∀ i, ∃ U : M i ≃ₗᵢ[ℂ] L2 X, ∀ v φ, ((U.symm (schW X (S v) φ) : M i) : K) = R.W v (U.symm φ) := by
  have : FiniteDimensional ℝ V := S.symm.finiteDimensional
  obtain ⟨ι, M, hM, hsum, hU⟩ := stone_von_neumann_symplectic_of_equiv R (S.trans (tEquiv X))
    (fun x y => by rw [hS, omega_eq_symp]; rfl)
  refine ⟨ι, M, hM, hsum, fun i => ?_⟩
  obtain ⟨U, hU⟩ := hU i
  refine ⟨U.trans (schFockUnitary X).symm, fun v φ => ?_⟩
  have h1 : (U.trans (schFockUnitary X).symm).symm (schW X (S v) φ) =
      U.symm (schFockUnitary X (schW X (S v) φ)) := rfl
  have h2 : (U.trans (schFockUnitary X).symm).symm φ = U.symm (schFockUnitary X φ) := rfl
  rw [h1, h2, schFockUnitary_schW]
  exact hU v _

/-- **The Stone-von Neumann theorem in Schrödinger form** (Dereziński, Theorem 4, p. 12): a regular representation of
the Weyl relations of `(X^# ⊕ X, ωV)` on a Hilbert space `K` is a Hilbert sum of closed invariant subspaces `M i`, on
each of which it is unitarily equivalent to the Schrödinger representation `e^{i(ηx + qD)}` on `L²(X)`. -/
theorem stone_von_neumann_schrodinger (R : SympCCRRep (omega X) K) :
    ∃ (ι : Type uK) (M : ι → Submodule ℂ K),
      (∀ i, IsClosed (M i : Set K) ∧ ∀ v, ∀ w ∈ M i, R.W v w ∈ M i) ∧
      IsHilbertSum ℂ (fun i => M i) (fun i => (M i).subtypeₗᵢ) ∧
      ∀ i, ∃ U : M i ≃ₗᵢ[ℂ] L2 X, ∀ v φ, ((U.symm (schW X v φ) : M i) : K) = R.W v (U.symm φ) :=
  stone_von_neumann_schrodinger_of_equiv R (LinearEquiv.refl ℝ _) (fun _ _ => rfl)

/-- **Irreducibility in Schrödinger form, for a fixed identification** (Dereziński, Theorem 4, p. 12): for a symplectic
isomorphism `S : (V, ωV) ≃ (X^# ⊕ X, ω_X)`, a regular representation `W` of the Weyl relations of `(V, ωV)` on a nonzero
Hilbert space is irreducible iff it is unitarily equivalent to `v ↦ W(S v)` on `L²(X)`. -/
theorem isIrreducible_iff_schrodinger_of_equiv [Nontrivial K] (R : SympCCRRep ωV K)
    (S : V ≃ₗ[ℝ] Module.Dual ℝ X × X) (hS : ∀ x y, ωV x y = omega X (S x) (S y)) :
    R.IsIrreducible ↔ ∃ U : K ≃ₗᵢ[ℂ] L2 X, ∀ v ψ, U (R.W v ψ) = schW X (S v) (U ψ) := by
  have hT : ∀ x y, ωV x y = symp _ ((S.trans (tEquiv X)) x) ((S.trans (tEquiv X)) y) := fun x y => by
    rw [hS, omega_eq_symp]; rfl
  constructor
  · intro hR
    obtain ⟨U, hU⟩ := stone_von_neumann_irreducible_symplectic_of_equiv R hR (S.trans (tEquiv X)) hT
    refine ⟨U.trans (schFockUnitary X).symm, fun v ψ => ?_⟩
    rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, hU, LinearEquiv.trans_apply,
      schFockUnitary_symm_fockW]
  · rintro ⟨U, hU⟩
    rw [← R.isIrreducible_toCCRRep_iff (S.trans (tEquiv X)) hT]
    refine isIrreducible_of_commutant _ fun C hC => ?_
    have hRW : ∀ v ψ, C (R.W v ψ) = R.W v (C ψ) := fun v ψ => by
      have := hC ((S.trans (tEquiv X)) v) ψ
      rwa [SympCCRRep.toCCRRep_W] at this
    have hU' : ∀ v φ, U.symm (schW X (S v) φ) = R.W v (U.symm φ) := fun v φ => by
      rw [LinearIsometryEquiv.symm_apply_eq, hU, LinearIsometryEquiv.apply_symm_apply]
    set C' : L2 X →L[ℂ] L2 X := (U.toContinuousLinearEquiv : K →L[ℂ] L2 X).comp
      (C.comp (U.symm.toContinuousLinearEquiv : L2 X →L[ℂ] K))
    have hC'apply : ∀ φ, C' φ = U (C (U.symm φ)) := fun _ => rfl
    have hC' : ∀ f φ, C' ((schFock X).W f φ) = (schFock X).W f (C' φ) := by
      intro f φ
      obtain ⟨y, rfl⟩ := (tEquiv X).surjective f
      obtain ⟨v, rfl⟩ := S.surjective y
      rw [schFock_W, hC'apply, hC'apply, hU', hRW, hU]
    obtain ⟨c, hc⟩ := commutant_scalar (schFock X) C' hC'
    refine ⟨c, fun ψ => ?_⟩
    have h := hc (U ψ)
    rw [hC'apply, LinearIsometryEquiv.symm_apply_apply] at h
    apply U.injective
    rw [h, map_smul]

/-- **Irreducibility in Schrödinger form** (Dereziński, Theorem 4, p. 12, "irreducible iff `K = ℂ`"): a regular
representation of the Weyl relations of `(X^# ⊕ X, ωV)` on a nonzero Hilbert space is irreducible iff it is unitarily
equivalent to the Schrödinger representation. -/
theorem isIrreducible_iff_schrodinger [Nontrivial K] (R : SympCCRRep (omega X) K) :
    R.IsIrreducible ↔ ∃ U : K ≃ₗᵢ[ℂ] L2 X, ∀ v ψ, U (R.W v ψ) = schW X v (U ψ) :=
  isIrreducible_iff_schrodinger_of_equiv R (LinearEquiv.refl ℝ _) (fun _ _ => rfl)

end Lightlike.OperatorAlgebras.Schrodinger
