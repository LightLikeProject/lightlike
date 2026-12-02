import Lightlike.Gauge.ChernSimons.Density

/-!
# The Chern–Simons action under a large gauge transformation

Integrating Dunne's (58) (`csDensity_gaugeTr`) over `ℝ³`: for a smooth gauge field `A` of compact support and a smooth
gauge transformation `g` (with smooth inverse `h`) that is `1` outside a compact set, the total-derivative term
integrates to zero, so the Chern–Simons action changes by `−8π²κ N` with `N = ∫ w(g)` the winding number
(`chernSimons_gaugeTr`, Dunne (60)); with `k = 4πκ` the change is `−2πkN` (`chernSimons_gaugeTr_k`).

**Convention: compact support, stricter than Dunne, who states none.** Dunne says only that the total-derivative term
"vanishes in the action with suitable boundary conditions" (p. 16). Here `A` is compactly supported and `g = 1` outside
a compact set. This is stricter than his own example (Exercise 2.6.3, eq. (62)), whose `g` tends to the constant
`(−1)^N` at infinity, not to `1`. That the winding number `N = ∫ w(g)` is an integer is a separate statement (the
degree of the induced map `S³ → SU(2)`); it is not used here.
-/

open Matrix MeasureTheory Filter Topology
open scoped ContDiff Real

noncomputable section

namespace Lightlike.Gauge.ChernSimons

variable {k : ℕ}

/-- **A derivative integrates to zero** over `ℝ³` for a complex `C¹` function of compact support. -/
lemma integral_dC_eq_zero (F : (Fin 3 → ℝ) → ℂ) (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) (μ : Fin 3) :
    ∫ y, dC μ F y = 0 := by
  have hcF : Continuous F := hF.continuous
  have hd : Continuous (fun x => fderiv ℝ F x (Pi.single μ (1 : ℝ) : Fin 3 → ℝ)) :=
    (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (𝕜 := ℂ)
    (f := fun _ : Fin 3 → ℝ => (1 : ℂ)) (g := F) (v := (Pi.single μ (1 : ℝ) : Fin 3 → ℝ))
    (by simp) (by simpa using hd.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ _))
    (by simpa using hcF.integrable_of_hasCompactSupport hc)
    (fun x _ => differentiableAt_const _) (fun x _ => (hF.differentiable (by simp)) x)
  simpa [dC] using h1

lemma MatSmooth.contDiff_trace {M : (Fin 3 → ℝ) → Matrix (Fin k) (Fin k) ℂ} (hM : MatSmooth M) :
    ContDiff ℝ ∞ (fun y => trace (M y)) := by
  simp only [Matrix.trace, Matrix.diag]; exact ContDiff.sum fun i _ => hM i i

lemma contDiff_epsSum {f : (Fin 3 → ℝ) → Fin 3 → Fin 3 → Fin 3 → ℂ} (hf : ∀ μ ν ρ, ContDiff ℝ ∞ (fun x => f x μ ν ρ)) :
    ContDiff ℝ ∞ (fun x => epsSum (f x)) := by
  unfold epsSum
  exact ContDiff.sum fun μ _ => ContDiff.sum fun ν _ => ContDiff.sum fun ρ _ => contDiff_const.mul (hf μ ν ρ)

/-- The Chern–Simons density of a smooth field is smooth. -/
lemma contDiff_csDensity {A : (Fin 3 → ℝ) → Fin 3 → Matrix (Fin k) (Fin k) ℂ} (hA : ∀ μ, MatSmooth fun y => A y μ) :
    ContDiff ℝ ∞ (csDensity A) := by
  unfold csDensity csForm cubic
  exact (contDiff_epsSum fun μ ν ρ => ((hA μ).mul ((hA ρ).dM ν)).contDiff_trace).add
    (contDiff_const.mul (contDiff_epsSum fun μ ν ρ => (((hA μ).mul (hA ν)).mul (hA ρ)).contDiff_trace))

/-- The derivative of a function that vanishes near a point vanishes there. -/
lemma dM_eq_zero_of_eventually {M : (Fin 3 → ℝ) → Matrix (Fin k) (Fin k) ℂ} {x : Fin 3 → ℝ}
    (h : ∀ᶠ y in 𝓝 x, M y = 0) (μ : Fin 3) : dM μ M x = 0 := by
  ext i j
  have : (fun y => M y i j) =ᶠ[𝓝 x] fun _ => (0 : ℂ) := h.mono fun y hy => by simp [hy]
  simp [dM, dC, this.fderiv_eq]

/-- The Chern–Simons density vanishes where the field vanishes nearby. -/
lemma csDensity_eq_zero_of_eventually {A : (Fin 3 → ℝ) → Fin 3 → Matrix (Fin k) (Fin k) ℂ} {x : Fin 3 → ℝ}
    (h : ∀ᶠ y in 𝓝 x, ∀ μ, A y μ = 0) : csDensity A x = 0 := by
  have h0 : ∀ μ, A x μ = 0 := h.self_of_nhds
  have hd : ∀ ν ρ, dM ν (fun y => A y ρ) x = 0 := fun ν ρ =>
    dM_eq_zero_of_eventually (h.mono fun y hy => hy ρ) ν
  simp [csDensity, csForm, cubic, epsSum, h0, hd]

/-- The derivative of a function that is `1` near a point vanishes there. -/
lemma dM_eq_zero_of_eventually_one {M : (Fin 3 → ℝ) → Matrix (Fin k) (Fin k) ℂ} {x : Fin 3 → ℝ}
    (h : ∀ᶠ y in 𝓝 x, M y = 1) (μ : Fin 3) : dM μ M x = 0 := by
  ext i j
  have : (fun y => M y i j) =ᶠ[𝓝 x] fun _ => (1 : Matrix (Fin k) (Fin k) ℂ) i j := h.mono fun y hy => by simp [hy]
  simp [dM, dC, this.fderiv_eq]

section Integrated

variable {A : (Fin 3 → ℝ) → Fin 3 → Matrix (Fin k) (Fin k) ℂ} {g h : (Fin 3 → ℝ) → Matrix (Fin k) (Fin k) ℂ}
  (hA : ∀ μ, MatSmooth fun y => A y μ) (hAc : ∀ μ i j, HasCompactSupport fun y => A y μ i j)
  (hg : MatSmooth g) (hh : MatSmooth h) (hl : ∀ y, h y * g y = 1) (hr : ∀ y, g y * h y = 1)
  {K : Set (Fin 3 → ℝ)} (hK : IsCompact K) (hgK : ∀ x ∉ K, g x = 1)

/-- The compact set carrying the gauge field. -/
def fieldSupport (A : (Fin 3 → ℝ) → Fin 3 → Matrix (Fin k) (Fin k) ℂ) : Set (Fin 3 → ℝ) :=
  ⋃ μ, ⋃ i, ⋃ j, tsupport fun y => A y μ i j

include hAc in
lemma isCompact_fieldSupport : IsCompact (fieldSupport A) :=
  isCompact_iUnion fun μ => isCompact_iUnion fun i => isCompact_iUnion fun j => hAc μ i j

lemma eventually_field_zero {x : Fin 3 → ℝ} (hx : x ∉ fieldSupport A) : ∀ᶠ y in 𝓝 x, ∀ μ, A y μ = 0 := by
  have hx' : ∀ μ i j, x ∉ tsupport fun y => A y μ i j := fun μ i j h0 =>
    hx (Set.mem_iUnion.2 ⟨μ, Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, h0⟩⟩⟩)
  have he : ∀ μ i j, ∀ᶠ y in 𝓝 x, A y μ i j = 0 := fun μ i j => by
    have := notMem_tsupport_iff_eventuallyEq.1 (hx' μ i j)
    exact this.mono fun y hy => by simpa using hy
  filter_upwards [eventually_all.2 fun μ => eventually_all.2 fun i => eventually_all.2 (he μ i)] with y hy μ
  ext i j; exact hy μ i j

include hK hgK in
lemma eventually_gauge_one {x : Fin 3 → ℝ} (hx : x ∉ K) : ∀ᶠ y in 𝓝 x, g y = 1 :=
  Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) fun y hy => hgK y hy

include hl hK hgK in
lemma eventually_inv_one {x : Fin 3 → ℝ} (hx : x ∉ K) : ∀ᶠ y in 𝓝 x, h y = 1 :=
  (eventually_gauge_one hK hgK hx).mono fun y hy => by simpa [hy] using hl y

include hAc hK hgK in
/-- The transformed density is supported in the compact set `K ∪ supp A`. -/
lemma csDensity_gaugeTr_eq_zero {x : Fin 3 → ℝ} (hx : x ∉ K ∪ fieldSupport A) :
    csDensity (gaugeTr A g h) x = 0 := by
  have hxK : x ∉ K := fun h0 => hx (Or.inl h0)
  have hxA : x ∉ fieldSupport A := fun h0 => hx (Or.inr h0)
  refine csDensity_eq_zero_of_eventually ?_
  have hU : IsOpen (K ∪ fieldSupport A)ᶜ :=
    (hK.union (isCompact_fieldSupport hAc)).isClosed.isOpen_compl
  filter_upwards [hU.mem_nhds hx] with y hy μ
  have hyK : y ∉ K := fun h0 => hy (Or.inl h0)
  have hyA : y ∉ fieldSupport A := fun h0 => hy (Or.inr h0)
  rw [gaugeTr, (eventually_field_zero hyA).self_of_nhds μ, dM_eq_zero_of_eventually_one
    (eventually_gauge_one hK hgK hyK) μ]
  simp

include hK hgK in
/-- The winding density is supported in `K`. -/
lemma windingDensity_eq_zero {x : Fin 3 → ℝ} (hx : x ∉ K) : windingDensity g h x = 0 := by
  have hd : ∀ μ, dM μ g x = 0 := fun μ => dM_eq_zero_of_eventually_one (eventually_gauge_one hK hgK hx) μ
  simp [windingDensity, cubic, epsSum, hd]

include hA hAc hg hh hl hr hK hgK in
/-- **The Chern–Simons action under a large gauge transformation** (Dunne (60)): for a smooth gauge field `A` of
compact support and a smooth gauge transformation `g` with smooth inverse that is `1` outside a compact set, the
action changes by `−8π²κ N`, `N = ∫ w(g)` the winding number. Convention: compact support (of `A`, and `g = 1`
outside a compact set), stricter than Dunne, who states none; under it the total-derivative term of (58) integrates
to zero. -/
theorem chernSimons_gaugeTr (κ : ℝ) :
    chernSimons κ (gaugeTr A g h) = chernSimons κ A - 8 * (π : ℂ) ^ 2 * κ * ∫ x, windingDensity g h x := by
  have hAg : ∀ μ, MatSmooth fun y => gaugeTr A g h y μ := fun μ =>
    ((hh.mul (hA μ)).mul hg).add (hh.mul (hg.dM μ))
  have hKA := isCompact_fieldSupport hAc
  -- integrability of every term
  have i1 : Integrable (csDensity (gaugeTr A g h)) :=
    (contDiff_csDensity hAg).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hK.union hKA) fun x hx => csDensity_gaugeTr_eq_zero hAc hK hgK hx)
  have i2 : Integrable (csDensity A) :=
    (contDiff_csDensity hA).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.intro hKA fun x hx => csDensity_eq_zero_of_eventually (eventually_field_zero hx))
  have hF : ∀ ν ρ, ContDiff ℝ ∞ (fun y => trace (dM ν g y * h y * A y ρ)) := fun ν ρ =>
    (((hg.dM ν).mul hh).mul (hA ρ)).contDiff_trace
  have hFc : ∀ ν ρ, HasCompactSupport (fun y => trace (dM ν g y * h y * A y ρ)) := fun ν ρ =>
    HasCompactSupport.intro hKA fun x hx => by
      simp [(eventually_field_zero hx).self_of_nhds ρ]
  have hdF : ∀ μ ν ρ, Integrable (fun x => dC μ (fun y => trace (dM ν g y * h y * A y ρ)) x) := fun μ ν ρ =>
    (contDiff_dC (hF ν ρ) μ).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.intro hKA fun x hx => by
        have : (fun y => trace (dM ν g y * h y * A y ρ)) =ᶠ[𝓝 x] fun _ => 0 :=
          (eventually_field_zero hx).mono fun y hy => by simp [hy ρ]
        simp [dC, this.fderiv_eq])
  have iT : Integrable (fun x => epsSum (fun μ ν ρ => dC μ (fun y => trace (dM ν g y * h y * A y ρ)) x)) := by
    unfold epsSum
    exact integrable_finsetSum _ fun μ _ => integrable_finsetSum _ fun ν _ => integrable_finsetSum _ fun ρ _ =>
      (hdF μ ν ρ).const_mul _
  have i3 : Integrable (windingDensity g h) := by
    have hc : ContDiff ℝ ∞ (windingDensity g h) := by
      unfold windingDensity cubic
      exact contDiff_const.mul (contDiff_epsSum fun μ ν ρ =>
        (((hh.mul (hg.dM μ)).mul (hh.mul (hg.dM ν))).mul (hh.mul (hg.dM ρ))).contDiff_trace)
    exact hc.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun x hx => windingDensity_eq_zero hK hgK hx)
  -- the total-derivative term integrates to zero
  have hT : ∫ x, epsSum (fun μ ν ρ => dC μ (fun y => trace (dM ν g y * h y * A y ρ)) x) = 0 := by
    unfold epsSum
    rw [integral_finsetSum _ fun μ _ => integrable_finsetSum _ fun ν _ => integrable_finsetSum _ fun ρ _ =>
      (hdF μ ν ρ).const_mul _]
    refine Finset.sum_eq_zero fun μ _ => ?_
    rw [integral_finsetSum _ fun ν _ => integrable_finsetSum _ fun ρ _ => (hdF μ ν ρ).const_mul _]
    refine Finset.sum_eq_zero fun ν _ => ?_
    rw [integral_finsetSum _ fun ρ _ => (hdF μ ν ρ).const_mul _]
    refine Finset.sum_eq_zero fun ρ _ => ?_
    rw [integral_const_mul, integral_dC_eq_zero _ ((hF ν ρ).of_le (by simp)) (hFc ν ρ) μ, mul_zero]
  unfold chernSimons
  have hpt : csDensity (gaugeTr A g h) = fun x => csDensity A x -
      epsSum (fun μ ν ρ => dC μ (fun y => trace (dM ν g y * h y * A y ρ)) x) -
        8 * (π : ℂ) ^ 2 * windingDensity g h x := funext fun x => csDensity_gaugeTr hA hg hh hl hr x
  rw [hpt]
  beta_reduce
  rw [integral_sub (f := fun x => csDensity A x -
      epsSum (fun μ ν ρ => dC μ (fun y => trace (dM ν g y * h y * A y ρ)) x))
      (g := fun x => 8 * (π : ℂ) ^ 2 * windingDensity g h x) (by exact i2.sub iT) (i3.const_mul _),
    integral_sub (f := csDensity A)
      (g := fun x => epsSum (fun μ ν ρ => dC μ (fun y => trace (dM ν g y * h y * A y ρ)) x)) i2 iT,
    hT, integral_const_mul]
  ring

include hA hAc hg hh hl hr hK hgK in
/-- **The change of the action in terms of the level** `k = 4πκ`: `−2πkN`. -/
theorem chernSimons_gaugeTr_k (κ : ℝ) :
    chernSimons κ (gaugeTr A g h) =
      chernSimons κ A - 2 * π * (4 * π * κ : ℝ) * ∫ x, windingDensity g h x := by
  rw [chernSimons_gaugeTr hA hAc hg hh hl hr hK hgK κ]
  push_cast
  ring

end Integrated

end Lightlike.Gauge.ChernSimons
