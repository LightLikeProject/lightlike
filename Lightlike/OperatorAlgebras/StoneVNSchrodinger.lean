import Lightlike.OperatorAlgebras.StoneVNSymplectic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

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

STATEMENT FIRST: the proofs are `sorry`.

## References

* J. Dereziński, *Introduction to representations of the canonical commutation and anticommutation relations*,
  Lecture Notes in Physics 695 (2006), Theorem 3, p. 11, and Theorem 4, p. 12.
-/

open MeasureTheory
open scoped InnerProductSpace

universe u uK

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
  simp only [omega_apply, Prod.fst_neg, Prod.snd_neg, LinearMap.neg_apply, map_neg]
  ring

theorem omega_self_neg (y : Module.Dual ℝ X × X) : omega X y (-y) = 0 := by
  simp only [omega_apply, Prod.fst_neg, Prod.snd_neg, LinearMap.neg_apply, map_neg]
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

/-- **The Schrödinger representation is irreducible** (Dereziński, Theorem 3, p. 11). -/
theorem schrodingerRep_isIrreducible : (schrodingerRep X).IsIrreducible := by
  sorry

variable {X}
variable {K : Type uK} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- **The Stone-von Neumann theorem in Schrödinger form** (Dereziński, Theorem 4, p. 12): a regular representation of
the Weyl relations of `(X^# ⊕ X, ω)` on a Hilbert space `K` is a Hilbert sum of closed invariant subspaces `M i`, on
each of which it is unitarily equivalent to the Schrödinger representation `e^{i(ηx + qD)}` on `L²(X)`. -/
theorem stone_von_neumann_schrodinger (R : SympCCRRep (omega X) K) :
    ∃ (ι : Type uK) (M : ι → Submodule ℂ K),
      (∀ i, IsClosed (M i : Set K) ∧ ∀ v, ∀ w ∈ M i, R.W v w ∈ M i) ∧
      IsHilbertSum ℂ (fun i => M i) (fun i => (M i).subtypeₗᵢ) ∧
      ∀ i, ∃ U : M i ≃ₗᵢ[ℂ] L2 X, ∀ v φ, ((U.symm (schW X v φ) : M i) : K) = R.W v (U.symm φ) := by
  sorry

/-- **Irreducibility in Schrödinger form** (Dereziński, Theorem 4, p. 12, "irreducible iff `K = ℂ`"): a regular
representation of the Weyl relations of `(X^# ⊕ X, ω)` on a nonzero Hilbert space is irreducible iff it is unitarily
equivalent to the Schrödinger representation. -/
theorem isIrreducible_iff_schrodinger [Nontrivial K] (R : SympCCRRep (omega X) K) :
    R.IsIrreducible ↔ ∃ U : K ≃ₗᵢ[ℂ] L2 X, ∀ v ψ, U (R.W v ψ) = schW X v (U ψ) := by
  sorry

end Lightlike.OperatorAlgebras.Schrodinger
