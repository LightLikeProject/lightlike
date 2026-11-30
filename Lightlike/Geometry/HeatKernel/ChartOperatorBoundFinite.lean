import Mathlib
import Lightlike.Geometry.HeatKernel.ChartOperatorBound

/-!
# The chart operator bound for finitely differentiable functions

The `C^ℓ` bound of the chart parametrix operator `T_t F(w) = ∫ H(t, p, w) F(p) dp` needs only `F ∈ C^ℓ`
(`Lightlike.IsChartParametrix.exists_operator_bound_of_le`; the smooth case is
`Lightlike.IsChartParametrix.exists_operator_bound`). This is what the Levi construction needs, since its Volterra series
is only finitely differentiable (Liu Bo, *Note on Global Analysis on Manifolds*, Thm 3.2.13(1), pp. 124–125, read).
The finite-order versions of the Leibniz bound (`Lightlike.norm_iteratedFDeriv_mul_le_of_bounds_of_le`) and of
differentiation under a compactly supported parametric integral (`Lightlike.iteratedFDeriv_integral_eq_of_le`) are
proved here.
-/

open Set Filter Metric Real Nat MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace Lightlike

section Leibniz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The Leibniz bound for `C^ℓ` functions**: derivatives of order `≤ ℓ` of `f h` are `≤ 2^ℓ A B`. -/
theorem norm_iteratedFDeriv_mul_le_of_bounds_of_le {f h : E → ℝ} {ℓ : ℕ} (hf : ContDiff ℝ ℓ f)
    (hh : ContDiff ℝ ℓ h) (x : E) {A B : ℝ} (hA : ∀ m ≤ ℓ, ‖iteratedFDeriv ℝ m f x‖ ≤ A)
    (hB : ∀ m ≤ ℓ, ‖iteratedFDeriv ℝ m h x‖ ≤ B) :
    ∀ m ≤ ℓ, ‖iteratedFDeriv ℝ m (fun y => f y * h y) x‖ ≤ 2 ^ ℓ * A * B := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le _))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _))
  intro m hm
  refine (norm_iteratedFDeriv_mul_le (N := ℓ) hf hh x (by exact_mod_cast hm)).trans ?_
  calc ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (m - i) h x‖
      ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * A * B := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        gcongr
        · exact hA i (hi'.trans hm)
        · exact hB (m - i) ((Nat.sub_le m i).trans hm)
    _ = 2 ^ m * A * B := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        congr 2
        exact_mod_cast Nat.sum_range_choose m
    _ ≤ 2 ^ ℓ * A * B := by
        gcongr
        · norm_num

end Leibniz

section ParamIntegral

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] in
/-- The partial iterated derivative of a `C^k` function in the second variable, of order `m ≤ k`. -/
theorem iteratedFDeriv_partial_eq_of_le {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {Φ : P → E → G}
    {k : ℕ} (hΦ : ContDiff ℝ k (Function.uncurry Φ)) {m : ℕ} (hm : m ≤ k) (q : P) (x : E) :
    iteratedFDeriv ℝ m (Φ q) x =
      (iteratedFDeriv ℝ m (Function.uncurry Φ) (q, x)).compContinuousLinearMap
        fun _ => ContinuousLinearMap.inr ℝ P E := by
  have hfun : Φ q = (fun z => Function.uncurry Φ (z + (q, 0))) ∘ (ContinuousLinearMap.inr ℝ P E) := by
    funext x; simp
  have hs : ContDiff ℝ k (fun z : P × E => Function.uncurry Φ (z + (q, 0))) :=
    hΦ.comp (contDiff_id.add contDiff_const)
  rw [hfun, ContinuousLinearMap.iteratedFDeriv_comp_right (f := fun z : P × E => Function.uncurry Φ (z + (q, 0)))
    _ hs x (by exact_mod_cast hm), iteratedFDeriv_comp_add_right]
  congr 2
  simp

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] in
/-- The partial iterated derivative of order `m ≤ k` of a `C^k` function is `C^{k − m}`. -/
theorem contDiff_iteratedFDeriv_partial_of_le {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Φ : P → E → G} {k : ℕ} (hΦ : ContDiff ℝ k (Function.uncurry Φ)) {m : ℕ} (hm : m ≤ k) :
    ContDiff ℝ (k - m : ℕ) (Function.uncurry fun q x => iteratedFDeriv ℝ m (Φ q) x) := by
  have hfun : (Function.uncurry fun q x => iteratedFDeriv ℝ m (Φ q) x) = fun z =>
      (ContinuousMultilinearMap.compContinuousLinearMapL (F := G)
        fun _ : Fin m => ContinuousLinearMap.inr ℝ P E) (iteratedFDeriv ℝ m (Function.uncurry Φ) z) := by
    funext z; exact iteratedFDeriv_partial_eq_of_le hΦ hm z.1 z.2
  rw [hfun]
  exact (ContinuousLinearMap.contDiff _).comp (hΦ.iteratedFDeriv_right (m := (k - m : ℕ)) (i := m)
    (by exact_mod_cast (show k - m + m ≤ k by omega)))

variable [MeasureSpace P] [BorelSpace P] [IsFiniteMeasureOnCompacts (volume : Measure P)]

/-- **Iterated derivatives of order `m ≤ k` commute with a compactly supported parametric integral of a `C^k`
integrand.** -/
theorem iteratedFDeriv_integral_eq_of_le (k : ℕ) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {Φ : P → E → G} (hΦ : ContDiff ℝ k (Function.uncurry Φ)) {R : ℝ}
    (h0 : ∀ q, R < ‖q‖ → ∀ x, Φ q x = 0) (m : ℕ) (hm : m ≤ k) :
    iteratedFDeriv ℝ m (fun x => ∫ q, Φ q x) = fun x => ∫ q, iteratedFDeriv ℝ m (Φ q) x := by
  induction m generalizing G with
  | zero =>
    funext x
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    have := LinearIsometry.integral_comp_comm (μ := (volume : Measure P))
      (continuousMultilinearCurryFin0 ℝ E G).symm.toLinearIsometry (fun q => Φ q x)
    simpa using this.symm
  | succ m ih =>
    funext x
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih hΦ h0 (by omega)]
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    have hΨ := contDiff_iteratedFDeriv_partial_of_le hΦ (m := m) (by omega)
    have hΨ0 : ∀ᵐ q ∂(volume : Measure P), q ∉ closedBall (0 : P) R → ∀ x,
        iteratedFDeriv ℝ m (Φ q) x = 0 := Eventually.of_forall fun q hq x => by
      have hR : R < ‖q‖ := by rw [mem_closedBall, _root_.dist_zero_right, not_le] at hq; exact hq
      have : Φ q = fun _ => 0 := funext fun x => h0 q hR x
      rw [this, iteratedFDeriv_fun_zero]; rfl
    have hd := Lightlike.Lorentz.hasFDerivAt_parametric_integral (μ := (volume : Measure P))
      (Φ := fun q x => iteratedFDeriv ℝ m (Φ q) x) (hΨ.of_le (by exact_mod_cast (show 1 ≤ k - m by omega)))
      aestronglyMeasurable_id measurableSet_closedBall measure_closedBall_lt_top.ne
      (Eventually.of_forall fun q hq => by rwa [mem_closedBall, _root_.dist_zero_right] at hq) hΨ0 x
    simp only [id] at hd
    rw [hd.fderiv]
    let L : (E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin m => E) G) ≃L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => E) G :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) G).symm.toContinuousLinearEquiv
    have := ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ) (μ := (volume : Measure P)) L
      (fun q => fderiv ℝ (iteratedFDeriv ℝ m (Φ q)) x)
    exact this.symm

end ParamIntegral

variable {n : ℕ} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U : Set (Fin n → ℝ)}

/-- **The chart operator bound for `C^ℓ` functions**: for `F ∈ C^ℓ` supported in the ball of radius `ρ`, the function
`w ↦ ∫ H(t, p, w) F(p) dp` is `C^ℓ` and `‖D^ℓ‖ ≤ C M` for `t ∈ (0, 1]` when the derivatives of `F` of order `≤ ℓ` are
bounded by `M`. -/
theorem IsChartParametrix.exists_operator_bound_of_le {x : Fin n → ℝ} {N : ℕ} {r : ℝ}
    {u : ℕ → (Fin n → ℝ) × (Fin n → ℝ) → ℝ} {H : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {Ω : Set ((Fin n → ℝ) × (Fin n → ℝ))} {θ : (Fin n → ℝ) → ℝ} {σ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ}
    {V : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ)} (h : IsChartParametrix g U x N r u H Ω θ σ V)
    (hg : IsCoordMetric g U) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < r ∧ ∀ ℓ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ F : (Fin n → ℝ) → ℝ,
      ContDiff ℝ ℓ F → (∀ p, ρ ≤ ‖p - x‖ → F p = 0) → ∀ M : ℝ,
        (∀ i ≤ ℓ, ∀ p, ‖iteratedFDeriv ℝ i F p‖ ≤ M) →
        ContDiff ℝ ℓ (fun w => ∫ p, H t p w * F p) ∧
          ∀ w, ‖iteratedFDeriv ℝ ℓ (fun w => ∫ p, H t p w * F p) w‖ ≤ C * M := by
  obtain ⟨ρ, hρ0, hρr, Gx, hGs, hGsupp, hGag, c, hc, hGb⟩ := h.exists_shifted hg
  refine ⟨ρ, hρ0, hρr, fun ℓ => ?_⟩
  have hGb' := fun m => hGb m
  choose CG hCG0 hCG using hGb'
  set CG' := ∑ m ∈ Finset.range (ℓ + 1), CG m with hCG'
  have hCG'0 : 0 ≤ CG' := Finset.sum_nonneg fun m _ => hCG0 m
  obtain ⟨J, hJi, hJ⟩ := exists_integral_poly_gauss_le (n := n) ℓ hc
  have hJ0 : 0 ≤ J := le_trans (integral_nonneg fun v => by positivity) hJ
  refine ⟨2 ^ ℓ * CG' * J, by positivity, fun t ht F hF hF0 M hM => ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Nat.zero_le _) 0)
  have hr := h.r_pos
  set s := √t with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 ht.1
  have hs1 : s ≤ 1 := Real.sqrt_le_one.2 ht.2
  have hst : s ^ 2 = t := Real.sq_sqrt ht.1.le
  -- the integrand after the substitution
  set Φ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun v w => Gx s w v * F (w - s • v) with hΦ
  have hΦs : ContDiff ℝ ℓ (Function.uncurry Φ) := by
    have h1 : ContDiff ℝ ℓ (fun z : (Fin n → ℝ) × (Fin n → ℝ) => Gx s z.2 z.1) :=
      ((hGs s hs0.ne').comp (contDiff_snd.prodMk contDiff_fst)).of_le (by exact_mod_cast le_top)
    have h2 : ContDiff ℝ ℓ (fun z : (Fin n → ℝ) × (Fin n → ℝ) => F (z.2 - s • z.1)) :=
      hF.comp (contDiff_snd.sub (contDiff_fst.const_smul s))
    exact h1.mul h2
  have hΦ0 : ∀ v, r / s < ‖v‖ → ∀ w, Φ v w = 0 := by
    intro v hv w
    have hsv : s • v ∉ tsupport θ := fun hmem => by
      have := h.θ_tsupport hmem
      rw [mem_ball, _root_.dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hs0] at this
      rw [div_lt_iff₀ hs0] at hv
      linarith
    simp only [hΦ, hGsupp s v w hsv, zero_mul]
  -- the representation
  have hrep : (fun w => ∫ p, H t p w * F p) = fun w => ∫ v, Φ v w := by
    funext w
    have hcv : ∫ v : Fin n → ℝ, (fun p => H t p w * F p) (w - s • v) =
        (s ^ n)⁻¹ * ∫ p, H t p w * F p := by
      have h1 := Measure.integral_comp_smul (μ := (volume : Measure (Fin n → ℝ)))
        (fun u => (fun p => H t p w * F p) (w - u)) s
      rw [Module.finrank_fin_fun, abs_of_pos (by positivity), smul_eq_mul] at h1
      rw [h1, integral_sub_left_eq_self (fun p => H t p w * F p) volume w]
    have hpt : ∀ v, s ^ n * ((fun p => H t p w * F p) (w - s • v)) = Φ v w := by
      intro v
      simp only [hΦ]
      by_cases hFv : F (w - s • v) = 0
      · simp [hFv]
      · have hvw : ‖w - s • v - x‖ ≤ ρ := by
          by_contra hc'; exact hFv (hF0 _ (le_of_lt (not_le.1 hc')))
        rw [← hGag s ⟨hs0, hs1⟩ v w hvw, hst]; ring
    rw [show (fun v => Φ v w) = fun v => s ^ n * ((fun p => H t p w * F p) (w - s • v)) from
      funext fun v => (hpt v).symm, integral_const_mul, hcv]
    field_simp
  rw [hrep]
  refine ⟨Lightlike.Lorentz.contDiff_parametric_integral (μ := (volume : Measure (Fin n → ℝ))) ℓ
    hΦs aestronglyMeasurable_id measurableSet_closedBall measure_closedBall_lt_top.ne
    (Eventually.of_forall fun v hv => by rwa [mem_closedBall, _root_.dist_zero_right] at hv)
    (Eventually.of_forall fun v hv w => hΦ0 v (by
      rw [mem_closedBall, _root_.dist_zero_right, not_le] at hv; exact hv) w), fun w => ?_⟩
  rw [iteratedFDeriv_integral_eq_of_le ℓ hΦs (R := r / s) hΦ0 ℓ le_rfl]
  -- the pointwise bound of the integrand
  have hpt : ∀ v, ‖iteratedFDeriv ℝ ℓ (Φ v) w‖ ≤
      2 ^ ℓ * CG' * M * ((1 + ‖v‖ ^ 2) ^ ℓ * Real.exp (-(c * ‖v‖ ^ 2))) := by
    intro v
    have hGv : ContDiff ℝ ℓ (fun w' => Gx s w' v) :=
      ((hGs s hs0.ne').comp (contDiff_id.prodMk contDiff_const)).of_le (by exact_mod_cast le_top)
    have hFv : ContDiff ℝ ℓ (fun w' => F (w' - s • v)) := hF.comp (contDiff_id.sub contDiff_const)
    by_cases hvw : ‖w - s • v - x‖ ≤ ρ
    · have hA : ∀ m ≤ ℓ, ‖iteratedFDeriv ℝ m (fun w' => Gx s w' v) w‖ ≤
          CG' * ((1 + ‖v‖ ^ 2) ^ ℓ * Real.exp (-(c * ‖v‖ ^ 2))) := by
        intro m hm
        refine (hCG m s ⟨hs0, hs1⟩ v w hvw).trans ?_
        have h1 : CG m ≤ CG' := Finset.single_le_sum (f := CG) (fun m _ => hCG0 m)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
        have h2 : (1 + ‖v‖ ^ 2) ^ m ≤ (1 + ‖v‖ ^ 2) ^ ℓ :=
          pow_le_pow_right₀ (by nlinarith [sq_nonneg ‖v‖]) hm
        have h3 := Real.exp_pos (-(c * ‖v‖ ^ 2))
        calc CG m * (1 + ‖v‖ ^ 2) ^ m * Real.exp (-(c * ‖v‖ ^ 2))
            ≤ CG' * (1 + ‖v‖ ^ 2) ^ ℓ * Real.exp (-(c * ‖v‖ ^ 2)) := by gcongr
          _ = _ := by ring
      have hB : ∀ m ≤ ℓ, ‖iteratedFDeriv ℝ m (fun w' => F (w' - s • v)) w‖ ≤ M := fun m hm => by
        rw [iteratedFDeriv_comp_sub]; exact hM m hm _
      have := norm_iteratedFDeriv_mul_le_of_bounds_of_le hGv hFv w hA hB ℓ le_rfl
      calc _ ≤ _ := this
        _ = _ := by ring
    · push Not at hvw
      have hO : IsOpen {w' : Fin n → ℝ | ρ < ‖w' - s • v - x‖} :=
        isOpen_lt continuous_const ((continuous_id.sub continuous_const).sub continuous_const).norm
      have hev : Φ v =ᶠ[𝓝 w] fun _ => 0 :=
        Filter.eventually_of_mem (hO.mem_nhds hvw) fun w' hw' => by
          simp only [hΦ, hF0 _ (le_of_lt hw'), mul_zero]
      rw [(hev.iteratedFDeriv (𝕜 := ℝ) ℓ).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
      positivity
  calc ‖∫ v, iteratedFDeriv ℝ ℓ (Φ v) w‖ ≤ ∫ v, ‖iteratedFDeriv ℝ ℓ (Φ v) w‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v, 2 ^ ℓ * CG' * M * ((1 + ‖v‖ ^ 2) ^ ℓ * Real.exp (-(c * ‖v‖ ^ 2))) :=
        integral_mono_of_nonneg (Eventually.of_forall fun v => norm_nonneg _) (hJi.const_mul _)
          (Eventually.of_forall hpt)
    _ = 2 ^ ℓ * CG' * M * ∫ v : Fin n → ℝ, (1 + ‖v‖ ^ 2) ^ ℓ * Real.exp (-(c * ‖v‖ ^ 2)) := integral_const_mul _ _
    _ ≤ 2 ^ ℓ * CG' * M * J := by gcongr
    _ = 2 ^ ℓ * CG' * J * M := by ring


end Lightlike
