import Mathlib
import Lightlike.Lorentz.SL2RPlancherel.PhiCutoff

/-!
# Polynomial weights for the weighted Fourier transform `Φ`, and cutoffs in every `Hᵏ`

`Φ g (ρ) = √(ρ tanh πρ)/(2π) · ĝ(ρ/2π)` (`phi`) turns derivatives into powers of `ρ`:
`Φ (g⁽ʲ⁾) (ρ) = (iρ)ʲ Φ g (ρ)` (`phi_dS`).  With the `H¹` bound `integral_norm_sq_phi_le` this gives the polynomially
weighted bound `∫_0^∞ (1 + ρ²)ᴺ |Φ g|² ≤ ∑_{j ≤ N} (N choose j) (‖g⁽ʲ⁾‖² + ‖g⁽ʲ⁺¹⁾‖²)` (`integral_weight_phi_le`).
And an even Schwartz function `h` is approximated by the even compactly supported cutoffs `χ(t/R) h(t)` in every `Hᵏ`:
`∑_{j ≤ M} ‖(h - g)⁽ʲ⁾‖² ≤ δ` (`exists_cutoff_approx_iter`, the `Hᵏ` version of `exists_cutoff_approx`), from the Leibniz
bound for the derivatives of `(1 - χ(t/R)) h(t)`.  These are the analytic inputs for the surjectivity of the
`K`-type blocks of the Plancherel transform of `SL(2,ℝ)`, whose spectral weights grow polynomially in `ρ`.
-/

open MeasureTheory Set Real Filter Topology
open scoped FourierTransform ContDiff

noncomputable section

namespace Lightlike.Lorentz.SL2RPlancherel

/-- **The `j`-th derivative of a Schwartz function**, as a Schwartz function. -/
def dS (j : ℕ) (f : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ := (SchwartzMap.derivCLM ℂ ℂ)^[j] f

lemma dS_succ (j : ℕ) (f : SchwartzMap ℝ ℂ) : dS (j + 1) f = SchwartzMap.derivCLM ℂ ℂ (dS j f) :=
  Function.iterate_succ_apply' _ _ _

lemma coe_dS (j : ℕ) (f : SchwartzMap ℝ ℂ) : ⇑(dS j f) = iteratedDeriv j f := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext x
    rw [dS_succ, SchwartzMap.derivCLM_apply, ih, iteratedDeriv_succ]

/-- `Φ (g') (ρ) = iρ Φ g (ρ)`. -/
lemma phi_derivCLM (g : SchwartzMap ℝ ℂ) (ρ : ℝ) :
    phi (SchwartzMap.derivCLM ℂ ℂ g) ρ = ((ρ : ℂ) * Complex.I) * phi g ρ := by
  have hπ : 0 < Real.pi := Real.pi_pos
  set dg : SchwartzMap ℝ ℂ := SchwartzMap.derivCLM ℂ ℂ g with hdg
  have hdgf : (dg : ℝ → ℂ) = deriv g := funext fun x => SchwartzMap.derivCLM_apply ℂ g x
  have h := congrFun (Real.fourier_deriv (E := ℂ) g.integrable g.differentiable
    (by rw [← hdgf]; exact dg.integrable)) (ρ / (2 * Real.pi))
  rw [← hdgf] at h
  unfold phi
  have e1 : (SchwartzMap.fourierTransformCLM ℂ dg) (ρ / (2 * Real.pi)) = 𝓕 (⇑dg) (ρ / (2 * Real.pi)) := rfl
  have e2 : (SchwartzMap.fourierTransformCLM ℂ g) (ρ / (2 * Real.pi)) = 𝓕 (⇑g) (ρ / (2 * Real.pi)) := rfl
  rw [e1, e2, h, smul_eq_mul]
  have : (2 * (Real.pi : ℂ) * Complex.I * ((ρ / (2 * Real.pi) : ℝ) : ℂ)) = (ρ : ℂ) * Complex.I := by
    push_cast
    field_simp
  rw [this]
  ring

/-- `Φ (g⁽ʲ⁾) (ρ) = (iρ)ʲ Φ g (ρ)`. -/
lemma phi_dS (j : ℕ) (g : SchwartzMap ℝ ℂ) (ρ : ℝ) :
    phi (dS j g) ρ = ((ρ : ℂ) * Complex.I) ^ j * phi g ρ := by
  induction j with
  | zero => simp [dS]
  | succ j ih => rw [dS_succ, phi_derivCLM, ih, pow_succ]; ring

lemma norm_sq_phi_dS (j : ℕ) (g : SchwartzMap ℝ ℂ) (ρ : ℝ) :
    ‖phi (dS j g) ρ‖ ^ 2 = (ρ ^ 2) ^ j * ‖phi g ρ‖ ^ 2 := by
  rw [phi_dS, norm_mul, norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    ← pow_mul, ← pow_mul, mul_comm j 2, pow_mul, sq_abs, ← pow_mul]

/-- **The polynomially weighted bound**:
`∫_0^∞ (1 + ρ²)ᴺ |Φ g|² ≤ ∑_{j ≤ N} (N choose j) (‖g⁽ʲ⁾‖² + ‖g⁽ʲ⁺¹⁾‖²)`. -/
theorem integral_weight_phi_le (N : ℕ) (g : SchwartzMap ℝ ℂ) :
    ∫ ρ in Ioi (0 : ℝ), (1 + ρ ^ 2) ^ N * ‖phi g ρ‖ ^ 2 ≤
      ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * ((∫ x, ‖dS j g x‖ ^ 2) + ∫ x, ‖dS (j + 1) g x‖ ^ 2) := by
  have hexp : ∀ ρ : ℝ, (1 + ρ ^ 2) ^ N * ‖phi g ρ‖ ^ 2 =
      ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * ‖phi (dS j g) ρ‖ ^ 2 := by
    intro ρ
    rw [add_comm, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_sq_phi_dS]
    ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun j _ => ((integrable_norm_sq_phi (dS j g)).const_mul _).integrableOn]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h := integral_norm_sq_phi_le (dS j g)
  have hd : ∀ x, deriv (dS j g) x = dS (j + 1) g x := fun x => by
    rw [dS_succ, SchwartzMap.derivCLM_apply]
  simp_rw [hd] at h
  exact h

/-! ### Cutoffs in `Hᵏ` -/

/-- The complement of the cutoff, `a_R(t) = 1 - χ(t/R)`. -/
def cutCompl (R : ℝ) (t : ℝ) : ℝ := 1 - chi (R⁻¹ * t)

lemma contDiff_cutCompl (R : ℝ) : ContDiff ℝ ∞ (cutCompl R) :=
  contDiff_const.sub (chi.contDiff.comp (contDiff_const.mul contDiff_id))

lemma cutCompl_eq_zero {R t : ℝ} (hR : 0 < R) (ht : |t| ≤ R) : cutCompl R t = 0 := by
  simp [cutCompl, chi_eq_one hR ht]

/-- The derivatives of `χ` are bounded, uniformly in the order up to `j`. -/
lemma exists_bound_iteratedDeriv_chi (j : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ i ≤ j, ∀ x : ℝ, ‖iteratedDeriv i (fun y => chi y) x‖ ≤ B := by
  have hb : ∀ i : ℕ, ∃ B : ℝ, ∀ x : ℝ, ‖iteratedDeriv i (fun y => chi y) x‖ ≤ B := by
    intro i
    obtain ⟨B, hB⟩ := ((chi.contDiff (n := (i : ℕ∞))).continuous_iteratedFDeriv (m := i) (by simp)).bounded_above_of_compact_support
      (chi.hasCompactSupport.iteratedFDeriv i)
    exact ⟨B, fun x => by rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hB x⟩
  choose B hB using hb
  refine ⟨1 + ∑ i ∈ Finset.range (j + 1), |B i|, ?_, fun i hi x => ?_⟩
  · have : 0 ≤ ∑ i ∈ Finset.range (j + 1), |B i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  · calc ‖iteratedDeriv i (fun y => chi y) x‖ ≤ |B i| := (hB i x).trans (le_abs_self _)
      _ ≤ ∑ i ∈ Finset.range (j + 1), |B i| :=
          Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
      _ ≤ _ := by linarith

/-- The derivatives of `a_R` are bounded by `B` for `R ≥ 1`. -/
lemma norm_iteratedDeriv_cutCompl_le {j : ℕ} {B : ℝ} (hB1 : 1 ≤ B)
    (hB : ∀ i ≤ j, ∀ x : ℝ, ‖iteratedDeriv i (fun y => chi y) x‖ ≤ B) {R : ℝ} (hR : 1 ≤ R) :
    ∀ i ≤ j, ∀ t : ℝ, ‖iteratedDeriv i (cutCompl R) t‖ ≤ B := by
  intro i hi t
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0
    simp only [iteratedDeriv_zero, cutCompl, Real.norm_eq_abs]
    have h1 := chi.nonneg (x := R⁻¹ * t)
    have h2 := chi.le_one (x := R⁻¹ * t)
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have e : iteratedDeriv i (cutCompl R) t = -((R⁻¹) ^ i * iteratedDeriv i (fun y => chi y) (R⁻¹ * t)) := by
      have h1 : iteratedDeriv i (cutCompl R) t = iteratedDeriv i (-(fun y => chi (R⁻¹ * y))) t :=
        iteratedDeriv_const_sub hpos 1
      rw [h1, iteratedDeriv_neg, iteratedDeriv_comp_const_mul chi.contDiff R⁻¹]
    rw [e, norm_neg, norm_mul, norm_pow, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith : (0 : ℝ) < R)]
    have hRi : (R⁻¹) ^ i ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hR)
    calc (R⁻¹) ^ i * ‖iteratedDeriv i (fun y => chi y) (R⁻¹ * t)‖ ≤ 1 * B :=
          mul_le_mul hRi (hB i hi _) (norm_nonneg _) zero_le_one
      _ = B := one_mul B

/-- `h - χ(·/R) h = a_R • h`. -/
lemma sub_cutFun_eq (h : SchwartzMap ℝ ℂ) (R : ℝ) :
    (fun t => h t - cutFun h R t) = fun t => cutCompl R t • h t := by
  funext t
  simp only [cutFun, cutCompl, Complex.real_smul]
  push_cast
  ring

/-- **The pointwise Leibniz bound** for `(a_R • h)⁽ʲ⁾`, `R ≥ 1`: zero for `|t| < R`, and at most
`2ʲ B ∑_{i ≤ j} |h⁽ⁱ⁾(t)|` otherwise. -/
lemma norm_iteratedDeriv_cut_le (h : SchwartzMap ℝ ℂ) {j : ℕ} {B : ℝ} (hB1 : 1 ≤ B)
    (hB : ∀ i ≤ j, ∀ x : ℝ, ‖iteratedDeriv i (fun y => chi y) x‖ ≤ B) {R : ℝ} (hR : 1 ≤ R) (t : ℝ) :
    ‖iteratedDeriv j (fun t => cutCompl R t • h t) t‖ ≤
      {t : ℝ | R ≤ |t|}.indicator (fun t => 2 ^ j * B * ∑ i ∈ Finset.range (j + 1), ‖iteratedDeriv i h t‖) t := by
  by_cases ht : R ≤ |t|
  · rw [Set.indicator_of_mem (show t ∈ {t : ℝ | R ≤ |t|} from ht), ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    refine (norm_iteratedFDeriv_smul_le (contDiff_cutCompl R) (h.smooth ⊤) t (by simp)).trans ?_
    set S := ∑ i ∈ Finset.range (j + 1), ‖iteratedDeriv i h t‖ with hS
    have hterm : ∀ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (cutCompl R) t‖ *
        ‖iteratedFDeriv ℝ (j - i) h t‖ ≤ (j.choose i : ℝ) * (B * S) := by
      intro i hi
      have hi' : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      refine mul_le_mul (norm_iteratedDeriv_cutCompl_le hB1 hB hR i hi' t) ?_ (norm_nonneg _) (by linarith)
      exact Finset.single_le_sum (f := fun i => ‖iteratedDeriv i h t‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_range.2 (by omega))
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
    push_cast
    ring
  · rw [Set.indicator_of_notMem (show t ∉ {t : ℝ | R ≤ |t|} from ht)]
    have hR0 : (0 : ℝ) < R := by linarith
    have hev : (fun t => cutCompl R t • h t) =ᶠ[𝓝 t] fun _ => (0 : ℂ) := by
      have hopen : IsOpen {s : ℝ | |s| < R} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen.mem_nhds (show |t| < R by simpa using ht)] with s hs
      rw [cutCompl_eq_zero hR0 (le_of_lt hs), zero_smul]
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, (hev.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds,
      iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]

/-- **Cutoff approximation in every `Hᵏ`**: an even Schwartz function `h` is approximated by even compactly supported
Schwartz functions `g` with `∑_{j ≤ M} ‖(h - g)⁽ʲ⁾‖² ≤ δ`. -/
theorem exists_cutoff_approx_iter (h : SchwartzMap ℝ ℂ) (he : ∀ t, h (-t) = h t) (M : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : SchwartzMap ℝ ℂ, (∀ t, g (-t) = g t) ∧ HasCompactSupport g ∧
      ∑ j ∈ Finset.range (M + 1), ∫ x, ‖dS j (h - g) x‖ ^ 2 ≤ δ := by
  obtain ⟨B, hB1, hB⟩ := exists_bound_iteratedDeriv_chi M
  set w : ℝ → ℝ := fun t => ∑ i ∈ Finset.range (M + 1), ‖iteratedDeriv i h t‖ ^ 2 with hwdef
  have hw : Integrable w := integrable_finsetSum _ fun i _ => by
    have := integrable_norm_sq_schwartz (dS i h)
    rwa [coe_dS] at this
  set K : ℝ := ∑ j ∈ Finset.range (M + 1), (2 ^ j * B) ^ 2 * ((j : ℝ) + 1) with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun j _ => by positivity
  have key := (tendsto_order.1 (tendsto_tail_integral w hw)).2 (δ / (1 + K)) (by positivity)
  obtain ⟨R, hR1, hRI⟩ := ((eventually_ge_atTop (1 : ℝ)).and key).exists
  have hR : 0 < R := by linarith
  have hmeas : MeasurableSet {t : ℝ | R ≤ |t|} := measurableSet_le measurable_const measurable_id.abs
  set I : ℝ := ∫ t, {t : ℝ | R ≤ |t|}.indicator w t with hI
  have hI0 : 0 ≤ I := integral_nonneg fun t => Set.indicator_nonneg (fun s _ => Finset.sum_nonneg fun _ _ =>
    by positivity) t
  set g : SchwartzMap ℝ ℂ := (hasCompactSupport_cutFun h hR).toSchwartzMap (contDiff_cutFun h R) with hg
  have hgt : ∀ t, g t = cutFun h R t := fun t => rfl
  refine ⟨g, fun t => by rw [hgt, hgt]; exact cutFun_even h he R t, hasCompactSupport_cutFun h hR, ?_⟩
  have hfun : ⇑(h - g) = fun t => cutCompl R t • h t := by
    rw [← sub_cutFun_eq]
    funext t
    rw [sub_apply, hgt]
  have hj : ∀ j ∈ Finset.range (M + 1), ∫ x, ‖dS j (h - g) x‖ ^ 2 ≤ (2 ^ j * B) ^ 2 * ((j : ℝ) + 1) * I := by
    intro j hjM
    have hjM' : j ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hjM)
    rw [hI, ← integral_const_mul]
    refine integral_mono (integrable_norm_sq_schwartz _) ((hw.indicator hmeas).const_mul _) fun t => ?_
    have hpt := norm_iteratedDeriv_cut_le h hB1 (fun i hi => hB i (hi.trans hjM')) hR1 t
    rw [coe_dS, hfun]
    by_cases ht : R ≤ |t|
    · rw [Set.indicator_of_mem (show t ∈ {t : ℝ | R ≤ |t|} from ht)] at hpt ⊢
      have hS := sq_sum_le_card_mul_sum_sq (s := Finset.range (j + 1)) (f := fun i => ‖iteratedDeriv i h t‖)
      rw [Finset.card_range] at hS
      have hsub : ∑ i ∈ Finset.range (j + 1), ‖iteratedDeriv i h t‖ ^ 2 ≤ w t :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega)) fun _ _ _ => by positivity
      calc ‖iteratedDeriv j (fun t => cutCompl R t • h t) t‖ ^ 2
          ≤ (2 ^ j * B * ∑ i ∈ Finset.range (j + 1), ‖iteratedDeriv i h t‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hpt 2
        _ = (2 ^ j * B) ^ 2 * (∑ i ∈ Finset.range (j + 1), ‖iteratedDeriv i h t‖) ^ 2 := by ring
        _ ≤ (2 ^ j * B) ^ 2 * (((j + 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range (j + 1), ‖iteratedDeriv i h t‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hS (by positivity)
        _ ≤ (2 ^ j * B) ^ 2 * ((j : ℝ) + 1) * w t := by
            push_cast
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub (by positivity)) (by positivity)
    · rw [Set.indicator_of_notMem (show t ∉ {t : ℝ | R ≤ |t|} from ht)] at hpt ⊢
      have : ‖iteratedDeriv j (fun t => cutCompl R t • h t) t‖ = 0 := le_antisymm hpt (norm_nonneg _)
      rw [this]
      simp
  calc ∑ j ∈ Finset.range (M + 1), ∫ x, ‖dS j (h - g) x‖ ^ 2
      ≤ ∑ j ∈ Finset.range (M + 1), (2 ^ j * B) ^ 2 * ((j : ℝ) + 1) * I := Finset.sum_le_sum hj
    _ = K * I := by rw [hK, Finset.sum_mul]
    _ ≤ K * (δ / (1 + K)) := mul_le_mul_of_nonneg_left hRI.le hK0
    _ ≤ δ := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

end Lightlike.Lorentz.SL2RPlancherel
