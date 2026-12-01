import Mathlib
import Lightlike.Lorentz.SL2RPlancherel.PhiSobolev
import Lightlike.Lorentz.SL2RPlancherel.KTypeBlockL2
import Lightlike.Lorentz.SL2RPlancherel.HalfAbelInverse
import Lightlike.Lorentz.SL2RPlancherel.PhiRangeAux
import Lightlike.Lorentz.SL2RPlancherel.WeightIntegrable
import Lightlike.Lorentz.SL2RPlancherel.SphericalSurjective
import Lightlike.Lorentz.SL2RPlancherel.KKL2
import Lightlike.Lorentz.SL2RPlancherel.KTypeOppositeIso

/-!
# Surjectivity of the Plancherel isometry of a same-sign `K`-type block

The block isometry `blockL2 r l` of the even `K`-types `(2l, -2r)` sends the ladder image of a radial test function `G` to
`√(ρ tanh(πρ) W(ρ))/2 · Ĝ(ρ)`, `W = w_l w_r` (`blockTgt`), which is `π √W Φ(𝒜G)` with `Φ` the weighted Fourier
transform of the Abel transform `𝒜G` (`blockTgt_eq_phi`).  The weight `W` is a positive even polynomial in `ρ` of degree
`2(l + r)` (`blockW_le`).  An element orthogonal to the range is orthogonal to `√W Φ h` for every even Schwartz `h`
whose Fourier transform is a test function of `(0, ∞)` divided by `√W`.  Such `√W Φ h` lie in the range: approximate
`h` in `H^{l+r+1}` by even compactly supported cutoffs (`exists_cutoff_approx_iter`) and these by Abel transforms
`√2 P ∘ cosh` (the `C^k` approximation `CoshApproxIter`, taken here as a hypothesis), and use the weighted bound
`integral_weight_phi_le`.  Then the fundamental lemma gives `blockL2_surjective`.  The isometry `blockL2N s l` of the continuous part of an
opposite-sign block sends the ladder images to the same targets `blockF s l G`, which are therefore dense, so it is onto
as well (`blockL2N_surjective`).
-/

open MeasureTheory Set Real Filter Topology
open scoped ContDiff FourierTransform InnerProductSpace

noncomputable section

namespace Lightlike.Lorentz.SL2RPlancherel

/-- **The `C^k` approximation of an even smooth compactly supported function by functions of `cosh t`**: the
statement of the cosh cutoff approximation in every `C^k` (`exists_cosh_cutoff_approx` is the case `k = 1`). -/
def CoshApproxIter : Prop :=
  ∀ (h : ℝ → ℝ), ContDiff ℝ ∞ h → (∀ t, h (-t) = h t) → ∀ (T0 : ℝ), (∀ t, T0 < |t| → h t = 0) → ∀ k : ℕ,
    ∃ T C : ℝ, 0 ≤ T ∧ 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∃ P : ℝ → ℝ, ContDiff ℝ ∞ P ∧ HasCompactSupport P ∧
      ∀ t : ℝ, (T < |t| → h t - P (Real.cosh t) = 0) ∧
        ∀ j ≤ k, |iteratedDeriv j h t - iteratedDeriv j (fun s => P (Real.cosh s)) t| ≤ C * ε

/-- The spectral weight `W = w_l w_r` of the block. -/
def blockW (r l : ℕ) (ρ : ℝ) : ℝ := wl l ρ * wl r ρ

lemma wl_pos (l : ℕ) (ρ : ℝ) : 0 < wl l ρ := Finset.prod_pos fun k _ => by positivity

lemma blockW_pos (r l : ℕ) (ρ : ℝ) : 0 < blockW r l ρ := mul_pos (wl_pos l ρ) (wl_pos r ρ)

lemma wl_neg (l : ℕ) (ρ : ℝ) : wl l (-ρ) = wl l ρ := by simp [wl]

lemma blockW_neg (r l : ℕ) (ρ : ℝ) : blockW r l (-ρ) = blockW r l ρ := by simp [blockW, wl_neg]

lemma contDiff_wl (l : ℕ) : ContDiff ℝ ∞ (wl l) := by
  unfold wl
  exact contDiff_prod fun k _ => by fun_prop

lemma contDiff_blockW (r l : ℕ) : ContDiff ℝ ∞ (blockW r l) := (contDiff_wl l).mul (contDiff_wl r)

lemma wl_le (l : ℕ) (ρ : ℝ) : wl l ρ ≤ (∏ k ∈ Finset.range l, (1 + (k * (k + 1) : ℝ))) * (1 + ρ ^ 2) ^ l := by
  unfold wl
  calc ∏ k ∈ Finset.range l, ((1 / 4 : ℝ) + ρ ^ 2 + (k * (k + 1) : ℝ))
      ≤ ∏ k ∈ Finset.range l, ((1 + (k * (k + 1) : ℝ)) * (1 + ρ ^ 2)) := by
        refine Finset.prod_le_prod₀ (fun k _ => by positivity) fun k _ => ?_
        have h1 : (0 : ℝ) ≤ k * (k + 1) := by positivity
        nlinarith [sq_nonneg ρ]
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

/-- **`W` grows like a polynomial of degree `2(l + r)`.** -/
lemma blockW_le (r l : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ, blockW r l ρ ≤ C * (1 + ρ ^ 2) ^ (l + r) := by
  set A := ∏ k ∈ Finset.range l, (1 + (k * (k + 1) : ℝ))
  set B := ∏ k ∈ Finset.range r, (1 + (k * (k + 1) : ℝ))
  have hA : 0 ≤ A := Finset.prod_nonneg fun k _ => by positivity
  have hB : 0 ≤ B := Finset.prod_nonneg fun k _ => by positivity
  refine ⟨A * B, mul_nonneg hA hB, fun ρ => ?_⟩
  calc blockW r l ρ ≤ (A * (1 + ρ ^ 2) ^ l) * (B * (1 + ρ ^ 2) ^ r) :=
        mul_le_mul (wl_le l ρ) (wl_le r ρ) (wl_pos r ρ).le (by positivity)
    _ = A * B * (1 + ρ ^ 2) ^ (l + r) := by rw [pow_add]; ring

/-- **The block target is `π √W Φ(𝒜G)`.** -/
lemma blockTgt_eq_phi (r l : ℕ) (F : ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) (ρ : ℝ) :
    blockTgt r l F ρ = ((Real.pi * Real.sqrt (blockW r l ρ) : ℝ) : ℂ) * phi (abelSchwartz F hF hc) ρ := by
  have ht : 0 ≤ ρ * Real.tanh (Real.pi * ρ) := by
    rw [Real.tanh_eq_sinh_div_cosh, ← mul_div_assoc]
    refine div_nonneg ?_ (Real.cosh_pos _).le
    rcases le_total 0 ρ with h | h
    · exact mul_nonneg h (Real.sinh_nonneg_iff.2 (by positivity))
    · refine mul_nonneg_of_nonpos_of_nonpos h ?_
      have := Real.sinh_nonneg_iff.2 (show 0 ≤ Real.pi * -ρ by nlinarith [Real.pi_pos])
      rw [mul_neg, Real.sinh_neg] at this; linarith
  unfold blockTgt phi phiW
  rw [sphTransformH_eq_schwartz F hF hc,
    show ρ * Real.tanh (Real.pi * ρ) * wl l ρ * wl r ρ = (ρ * Real.tanh (Real.pi * ρ)) * blockW r l ρ by
      unfold blockW; ring,
    Real.sqrt_mul ht]
  push_cast
  field_simp

/-! ### The weighted vectors `√W Φ h` -/

lemma integrable_weight_phi (N : ℕ) (g : SchwartzMap ℝ ℂ) :
    Integrable (fun ρ => (1 + ρ ^ 2) ^ N * ‖phi g ρ‖ ^ 2) := by
  have hexp : (fun ρ : ℝ => (1 + ρ ^ 2) ^ N * ‖phi g ρ‖ ^ 2) =
      fun ρ => ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * ‖phi (dS j g) ρ‖ ^ 2 := by
    funext ρ
    rw [add_comm, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_sq_phi_dS]
    ring
  rw [hexp]
  exact integrable_finsetSum _ fun j _ => (integrable_norm_sq_phi (dS j g)).const_mul _

lemma continuous_sqrt_blockW (r l : ℕ) : Continuous fun ρ => ((Real.sqrt (blockW r l ρ) : ℝ) : ℂ) :=
  Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (contDiff_blockW r l).continuous)

lemma memLp_wPhi (r l : ℕ) (h : SchwartzMap ℝ ℂ) :
    MemLp (fun ρ => ((Real.sqrt (blockW r l ρ) : ℝ) : ℂ) * phi h ρ) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  obtain ⟨C, hC0, hC⟩ := blockW_le r l
  have hc : Continuous fun ρ => ((Real.sqrt (blockW r l ρ) : ℝ) : ℂ) * phi h ρ :=
    (continuous_sqrt_blockW r l).mul (continuous_phi h)
  refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2 ?_
  refine (((integrable_weight_phi (l + r) h).const_mul C).mono' (hc.norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun ρ => ?_)).integrableOn
  show ‖‖((Real.sqrt (blockW r l ρ) : ℝ) : ℂ) * phi h ρ‖ ^ 2‖ ≤ _
  rw [Real.norm_of_nonneg (by positivity), norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (blockW_pos r l ρ).le, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC ρ) (by positivity)

/-- **The weighted vector** `√W Φ h ∈ L²(0, ∞)`. -/
def wPhi (r l : ℕ) (h : SchwartzMap ℝ ℂ) : L2Ioi := (memLp_wPhi r l h).toLp _

lemma wPhi_sub (r l : ℕ) (h g : SchwartzMap ℝ ℂ) : wPhi r l (h - g) = wPhi r l h - wPhi r l g := by
  unfold wPhi
  rw [← MemLp.toLp_sub]
  refine MemLp.toLp_congr _ _ (Eventually.of_forall fun ρ => ?_)
  simp [phi_sub, mul_sub]

/-- **The weighted bound for `√W Φ h`.** -/
lemma norm_sq_wPhi_le (r l : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ h : SchwartzMap ℝ ℂ,
    ‖wPhi r l h‖ ^ 2 ≤ C * ∑ j ∈ Finset.range (l + r + 2), ∫ x, ‖dS j h x‖ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := blockW_le r l
  refine ⟨C * (((l + r + 1 : ℕ) : ℝ) * (2 ^ (l + r) * 2)), by positivity, fun h => ?_⟩
  set N := l + r
  have hn : ‖wPhi r l h‖ ^ 2 = ∫ ρ in Ioi (0 : ℝ), blockW r l ρ * ‖phi h ρ‖ ^ 2 := by
    unfold wPhi
    rw [norm_toLp_sq]
    refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
    simp only
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (blockW_pos r l ρ).le]
  have hI : ∀ j, 0 ≤ ∫ x, ‖dS j h x‖ ^ 2 := fun j => integral_nonneg fun _ => by positivity
  rw [hn]
  calc ∫ ρ in Ioi (0 : ℝ), blockW r l ρ * ‖phi h ρ‖ ^ 2
      ≤ ∫ ρ in Ioi (0 : ℝ), C * ((1 + ρ ^ 2) ^ N * ‖phi h ρ‖ ^ 2) := by
        refine setIntegral_mono_on ?_ ((integrable_weight_phi N h).const_mul C).integrableOn measurableSet_Ioi
          fun ρ _ => ?_
        · exact (((integrable_weight_phi N h).const_mul C).mono'
            (((contDiff_blockW r l).continuous.mul ((continuous_phi h).norm.pow 2)).aestronglyMeasurable)
            (Eventually.of_forall fun ρ => by
              show ‖blockW r l ρ * ‖phi h ρ‖ ^ 2‖ ≤ _
              rw [Real.norm_of_nonneg (mul_nonneg (blockW_pos r l ρ).le (by positivity)), ← mul_assoc]
              exact mul_le_mul_of_nonneg_right (hC ρ) (by positivity))).integrableOn
        · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hC ρ) (by positivity)
    _ = C * ∫ ρ in Ioi (0 : ℝ), (1 + ρ ^ 2) ^ N * ‖phi h ρ‖ ^ 2 := integral_const_mul _ _
    _ ≤ C * ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * ((∫ x, ‖dS j h x‖ ^ 2) + ∫ x, ‖dS (j + 1) h x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (integral_weight_phi_le N h) hC0
    _ ≤ C * ∑ j ∈ Finset.range (N + 1), (2 ^ N * (2 * ∑ i ∈ Finset.range (N + 2), ∫ x, ‖dS i h x‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) hC0
        have hj' : j < N + 1 := Finset.mem_range.1 hj
        have hch : (N.choose j : ℝ) ≤ 2 ^ N := by exact_mod_cast Nat.choose_le_two_pow N j
        have h1 := Finset.single_le_sum (f := fun i => ∫ x, ‖dS i h x‖ ^ 2) (fun i _ => hI i)
          (Finset.mem_range.2 (show j < N + 2 by omega))
        have h2 := Finset.single_le_sum (f := fun i => ∫ x, ‖dS i h x‖ ^ 2) (fun i _ => hI i)
          (Finset.mem_range.2 (show j + 1 < N + 2 by omega))
        have hS : (∫ x, ‖dS j h x‖ ^ 2) + ∫ x, ‖dS (j + 1) h x‖ ^ 2 ≤
            2 * ∑ i ∈ Finset.range (N + 2), ∫ x, ‖dS i h x‖ ^ 2 := by linarith
        exact mul_le_mul hch hS (add_nonneg (hI j) (hI (j + 1))) (by positivity)
    _ = C * (((l + r + 1 : ℕ) : ℝ) * (2 ^ (l + r) * 2)) * ∑ j ∈ Finset.range (l + r + 2), ∫ x, ‖dS j h x‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- **The weighted vector of an Abel transform is in the range of the block isometry.** -/
lemma wPhi_abel_mem_range (r l : ℕ) (F : ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    wPhi r l (abelSchwartz F hF hc) ∈ Set.range (blockL2 r l) := by
  set G : smoothCS := ⟨F, hF, hc⟩
  refine ⟨((Real.pi⁻¹ : ℝ) : ℂ) • blockE r l G, ?_⟩
  rw [map_smul, blockL2_apply]
  show ((Real.pi⁻¹ : ℝ) : ℂ) • (memLp_blockTgt r l hF hc).toLp (blockTgt r l F) = _
  rw [← MemLp.toLp_const_smul]
  refine MemLp.toLp_congr _ _ (Eventually.of_forall fun ρ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [blockTgt_eq_phi r l F hF hc ρ]
  push_cast
  field_simp

/-- **Closure step**: if `h` is approximated in `H^{l+r+1}` by Abel transforms, then `√W Φ h` is in the range. -/
theorem wPhi_mem_range_of_approx (r l : ℕ) (h : SchwartzMap ℝ ℂ)
    (H : ∀ δ : ℝ, 0 < δ → ∃ (F : ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F),
      ∑ j ∈ Finset.range (l + r + 2), ∫ x, ‖dS j (h - abelSchwartz F hF hc) x‖ ^ 2 ≤ δ) :
    wPhi r l h ∈ Set.range (blockL2 r l) := by
  have hcl : IsClosed (Set.range (blockL2 r l)) := (blockL2 r l).isometry.isClosedEmbedding.isClosed_range
  rw [← hcl.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := norm_sq_wPhi_le r l
  obtain ⟨F, hF, hc, hFδ⟩ := H (ε ^ 2 / (2 * (C + 1))) (by positivity)
  refine ⟨wPhi r l (abelSchwartz F hF hc), wPhi_abel_mem_range r l F hF hc, ?_⟩
  rw [dist_eq_norm, ← wPhi_sub]
  have h1 := hC (h - abelSchwartz F hF hc)
  have h2 : C * (ε ^ 2 / (2 * (C + 1))) < ε ^ 2 := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [sq_pos_of_pos hε]
  have h3 : ‖wPhi r l (h - abelSchwartz F hF hc)‖ ^ 2 < ε ^ 2 :=
    lt_of_le_of_lt (h1.trans (mul_le_mul_of_nonneg_left hFδ hC0)) h2
  exact lt_of_pow_lt_pow_left₀ 2 hε.le h3

/-! ### Approximation by Abel transforms in `Hᵏ` -/

lemma dS_sub (j : ℕ) (a b : SchwartzMap ℝ ℂ) : dS j (a - b) = dS j a - dS j b := by
  induction j with
  | zero => rfl
  | succ j ih => rw [dS_succ, dS_succ, dS_succ, ih, map_sub]

lemma norm_iteratedDeriv_ofReal (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (j : ℕ) (t : ℝ) :
    ‖iteratedDeriv j (fun s => (f s : ℂ)) t‖ = ‖iteratedDeriv j f t‖ := by
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact Complex.ofRealLI.norm_iteratedFDeriv_comp_left (f := f) hf.contDiffAt (by simp)

/-- **Approximation of an even Schwartz function by Abel transforms in `H^M`**, given the `C^k` cosh approximation. -/
theorem exists_abel_approx (hb : CoshApproxIter) (h : SchwartzMap ℝ ℂ) (he : ∀ t, h (-t) = h t) (M : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (F : ℝ → ℂ) (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F),
      ∑ j ∈ Finset.range (M + 1), ∫ x, ‖dS j (h - abelSchwartz F hF hc) x‖ ^ 2 ≤ δ := by
  obtain ⟨g₁, hg₁e, hg₁c, hg₁⟩ := exists_cutoff_approx_iter h he M (show 0 < δ / 4 by positivity)
  obtain ⟨T0, hT0⟩ := hg₁c.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hsup : ∀ t : ℝ, T0 < |t| → g₁ t = 0 := by
    intro t ht
    by_contra hne
    have := hT0 (subset_tsupport _ (show t ∈ Function.support g₁ from hne))
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
    linarith
  set u : ℝ → ℝ := fun t => (g₁ t).re with hu
  set v : ℝ → ℝ := fun t => (g₁ t).im with hv
  have hus : ContDiff ℝ ∞ u := Complex.reCLM.contDiff.comp (g₁.smooth ⊤)
  have hvs : ContDiff ℝ ∞ v := Complex.imCLM.contDiff.comp (g₁.smooth ⊤)
  obtain ⟨Tu, Cu, hTu, hCu, hU⟩ := hb u hus (fun t => by simp [hu, hg₁e t]) T0 (fun t ht => by simp [hu, hsup t ht]) M
  obtain ⟨Tv, Cv, hTv, hCv, hV⟩ := hb v hvs (fun t => by simp [hv, hg₁e t]) T0 (fun t ht => by simp [hv, hsup t ht]) M
  set T' : ℝ := max Tu Tv with hT'
  have hT'0 : 0 ≤ T' := le_max_of_le_left hTu
  set Cs : ℝ := Cu + Cv with hCs
  set K : ℝ := 8 * ((M : ℝ) + 1) * (T' + 1) * (Cs ^ 2 + 1) with hK
  have hK0 : 0 < K := by positivity
  set ε : ℝ := min 1 (δ / K) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεK : ε ≤ δ / K := min_le_right _ _
  obtain ⟨Pu, hPu, hPuc, hPU⟩ := hU ε hε0
  obtain ⟨Pv, hPv, hPvc, hPV⟩ := hV ε hε0
  set P : ℝ → ℂ := fun x => (((Pu x : ℝ) : ℂ) + Complex.I * ((Pv x : ℝ) : ℂ)) / (√2 : ℂ) with hP
  have hPs : ContDiff ℝ ∞ P := by
    have h1 : ContDiff ℝ ∞ fun x => ((Pu x : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp hPu
    have h2 : ContDiff ℝ ∞ fun x => ((Pv x : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp hPv
    exact (h1.add (contDiff_const.mul h2)).div_const _
  have hPc : HasCompactSupport P := by
    have hA : HasCompactSupport fun x => ((Pu x : ℝ) : ℂ) + Complex.I * ((Pv x : ℝ) : ℂ) :=
      (hPuc.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)).add
        ((hPvc.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)).mul_left (f := fun _ => Complex.I))
    have e : P = fun x => (√2 : ℂ)⁻¹ * (((Pu x : ℝ) : ℂ) + Complex.I * ((Pv x : ℝ) : ℂ)) := by
      funext x; rw [hP]; ring
    rw [e]
    exact hA.mul_left
  obtain ⟨F, hF, hFc, hFP⟩ := exists_abelTransform_eq P hPs hPc
  refine ⟨F, hF, hFc, ?_⟩
  set g : SchwartzMap ℝ ℂ := abelSchwartz F hF hFc with hg
  set eu : ℝ → ℝ := fun t => u t - Pu (Real.cosh t) with heu
  set ev : ℝ → ℝ := fun t => v t - Pv (Real.cosh t) with hev
  have heus : ContDiff ℝ ∞ eu := hus.sub (hPu.comp Real.contDiff_cosh)
  have hevs : ContDiff ℝ ∞ ev := hvs.sub (hPv.comp Real.contDiff_cosh)
  have hd : ⇑(g₁ - g) = fun t => ((eu t : ℝ) : ℂ) + Complex.I * ((ev t : ℝ) : ℂ) := by
    funext t
    have hgt : g t = abelTransform F t := rfl
    rw [sub_apply, hgt, hFP t, hP]
    have hs2 : (√2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
    have hre : g₁ t = ((u t : ℝ) : ℂ) + Complex.I * ((v t : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hu, hv]
    rw [hre]
    simp only [heu, hev]
    push_cast
    field_simp
    ring
  -- pointwise bound on the derivatives of `g₁ - g`
  have hbd : ∀ j ≤ M, ∀ t, ‖iteratedDeriv j ⇑(g₁ - g) t‖ ≤ Cs * ε := by
    intro j hj t
    have h1 : ContDiff ℝ ∞ fun s => ((eu s : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp heus
    have h2 : ContDiff ℝ ∞ fun s => ((ev s : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp hevs
    rw [hd, show (fun t => ((eu t : ℝ) : ℂ) + Complex.I * ((ev t : ℝ) : ℂ)) =
        (fun s => ((eu s : ℝ) : ℂ)) + fun s => Complex.I * ((ev s : ℝ) : ℂ) from rfl,
      iteratedDeriv_add (h1.contDiffAt.of_le (by simp)) ((contDiff_const.mul h2).contDiffAt.of_le (by simp)),
      iteratedDeriv_const_mul _ (h2.contDiffAt.of_le (by simp))]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, norm_iteratedDeriv_ofReal eu heus, norm_iteratedDeriv_ofReal ev hevs,
      Real.norm_eq_abs, Real.norm_eq_abs, heu, hev,
      show (fun t => u t - Pu (Real.cosh t)) = u - Pu ∘ Real.cosh from rfl,
      show (fun t => v t - Pv (Real.cosh t)) = v - Pv ∘ Real.cosh from rfl,
      iteratedDeriv_sub (n := j) (hus.contDiffAt.of_le (by simp)) ((hPu.comp Real.contDiff_cosh).contDiffAt.of_le (by simp)),
      iteratedDeriv_sub (n := j) (hvs.contDiffAt.of_le (by simp)) ((hPv.comp Real.contDiff_cosh).contDiffAt.of_le (by simp))]
    have a1 := (hPU t).2 j hj
    have a2 := (hPV t).2 j hj
    rw [hCs, add_mul]
    exact add_le_add a1 a2
  have hzero : ∀ j, ∀ t, T' < |t| → iteratedDeriv j ⇑(g₁ - g) t = 0 := by
    intro j t ht
    have hopen : IsOpen {s : ℝ | T' < |s|} := isOpen_lt continuous_const continuous_abs
    have hev0 : ⇑(g₁ - g) =ᶠ[𝓝 t] fun _ => (0 : ℂ) := by
      filter_upwards [hopen.mem_nhds ht] with s hs
      have e1 := (hPU s).1 (lt_of_le_of_lt (le_max_left _ _) hs)
      have e2 := (hPV s).1 (lt_of_le_of_lt (le_max_right _ _) hs)
      rw [hd]
      simp only [heu, hev, e1, e2]
      simp
    rw [← norm_eq_zero, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, (hev0.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds,
      iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
  have hj2 : ∀ j ∈ Finset.range (M + 1), ∫ x, ‖dS j (g₁ - g) x‖ ^ 2 ≤ 2 * T' * (Cs * ε) ^ 2 := by
    intro j hj
    have hj' : j ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [coe_dS]
    exact integral_norm_sq_le_of_support _ T' (Cs * ε) hT'0 (hzero j) (hbd j hj')
  have hsplit : ∀ j ∈ Finset.range (M + 1), ∫ x, ‖dS j (h - g) x‖ ^ 2 ≤
      2 * (∫ x, ‖dS j (h - g₁) x‖ ^ 2) + 2 * (∫ x, ‖dS j (g₁ - g) x‖ ^ 2) := by
    intro j _
    have hsum : dS j (h - g) = dS j (h - g₁) + dS j (g₁ - g) := by
      rw [show h - g = (h - g₁) + (g₁ - g) by abel, show (h - g₁) + (g₁ - g) = h - (g₁ - (g₁ - g)) by abel,
        dS_sub, dS_sub, dS_sub, dS_sub]
      abel
    calc ∫ x, ‖dS j (h - g) x‖ ^ 2 ≤ ∫ x, (2 * ‖dS j (h - g₁) x‖ ^ 2 + 2 * ‖dS j (g₁ - g) x‖ ^ 2) := by
          refine integral_mono (integrable_norm_sq_schwartz _)
            (((integrable_norm_sq_schwartz _).const_mul _).add ((integrable_norm_sq_schwartz _).const_mul _))
            fun x => ?_
          simp only
          rw [hsum, add_apply]
          have := norm_add_le (dS j (h - g₁) x) (dS j (g₁ - g) x)
          nlinarith [norm_nonneg (dS j (h - g₁) x), norm_nonneg (dS j (g₁ - g) x),
            norm_nonneg (dS j (h - g₁) x + dS j (g₁ - g) x),
            sq_nonneg (‖dS j (h - g₁) x‖ - ‖dS j (g₁ - g) x‖)]
      _ = 2 * (∫ x, ‖dS j (h - g₁) x‖ ^ 2) + 2 * (∫ x, ‖dS j (g₁ - g) x‖ ^ 2) := by
          rw [integral_add ((integrable_norm_sq_schwartz _).const_mul _) ((integrable_norm_sq_schwartz _).const_mul _),
            integral_const_mul, integral_const_mul]
  calc ∑ j ∈ Finset.range (M + 1), ∫ x, ‖dS j (h - g) x‖ ^ 2
      ≤ ∑ j ∈ Finset.range (M + 1), (2 * (∫ x, ‖dS j (h - g₁) x‖ ^ 2) + 2 * (2 * T' * (Cs * ε) ^ 2)) :=
        Finset.sum_le_sum fun j hj => (hsplit j hj).trans (by linarith [hj2 j hj])
    _ = 2 * (∑ j ∈ Finset.range (M + 1), ∫ x, ‖dS j (h - g₁) x‖ ^ 2) + ((M : ℝ) + 1) * (4 * T' * (Cs * ε) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring
    _ ≤ 2 * (δ / 4) + δ / 2 := by
        refine add_le_add (by linarith) ?_
        have hε2 : ε ^ 2 ≤ δ / K := (pow_le_of_le_one hε0.le hε1 two_ne_zero).trans hεK
        have hb1 : ((M : ℝ) + 1) * (4 * T' * (Cs * ε) ^ 2) ≤ ((M : ℝ) + 1) * 4 * (T' + 1) * (Cs ^ 2 + 1) * ε ^ 2 := by
          have : (Cs * ε) ^ 2 = Cs ^ 2 * ε ^ 2 := by ring
          rw [this]
          have hM : (0 : ℝ) ≤ (M : ℝ) + 1 := by positivity
          have : T' * (Cs ^ 2 * ε ^ 2) ≤ (T' + 1) * ((Cs ^ 2 + 1) * ε ^ 2) :=
            mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
              (by positivity)
          nlinarith
        calc ((M : ℝ) + 1) * (4 * T' * (Cs * ε) ^ 2) ≤ ((M : ℝ) + 1) * 4 * (T' + 1) * (Cs ^ 2 + 1) * ε ^ 2 := hb1
          _ ≤ ((M : ℝ) + 1) * 4 * (T' + 1) * (Cs ^ 2 + 1) * (δ / K) :=
              mul_le_mul_of_nonneg_left hε2 (by positivity)
          _ = δ / 2 := by rw [hK]; field_simp; ring
    _ = δ := by ring

/-! ### Surjectivity -/

/-- **The Plancherel isometry of the same-sign block `(r, l)` is onto**, given the `C^k` cosh approximation. -/
theorem blockL2_surjective (hb : CoshApproxIter) (r l : ℕ) : Function.Surjective (blockL2 r l) := by
  set S : Submodule ℂ (Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) := LinearMap.range (blockL2 r l).toLinearMap with hS
  have hSc : IsClosed (S : Set (Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))))) := by
    convert (blockL2 r l).isometry.isClosedEmbedding.isClosed_range using 1
    ext x; simp [hS]
  have hbot : Sᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    have hloc : LocallyIntegrable (fun x => ((phiW x : ℝ) : ℂ) * u x) (volume.restrict (Ioi (0 : ℝ))) :=
      ((Lp.memLp u).locallyIntegrable (by norm_num)).continuous_mul
        (Complex.continuous_ofReal.comp continuous_phiW)
    have hzero := (isOpen_Ioi (a := (0 : ℝ))).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (f := fun x => ((phiW x : ℝ) : ℂ) * u x) (μ := volume.restrict (Ioi (0 : ℝ))) (hloc.locallyIntegrableOn _) ?_
    · rw [Lp.eq_zero_iff_ae_eq_zero]
      filter_upwards [hzero, ae_restrict_mem measurableSet_Ioi] with x hx hx0
      rcases mul_eq_zero.1 (hx hx0) with h | h
      · exact absurd (by exact_mod_cast h) (phiW_pos hx0).ne'
      · simpa using h
    · intro g hg hgc hgs
      have hWs : ContDiff ℝ ∞ fun x => Real.sqrt (blockW r l x) :=
        (contDiff_blockW r l).sqrt fun x => (blockW_pos r l x).ne'
      set Ψ : ℝ → ℝ := fun x => (g x + g (-x)) / Real.sqrt (blockW r l x) with hΨ
      have hΨs : ContDiff ℝ ∞ Ψ :=
        (hg.add (hg.comp contDiff_neg)).div hWs fun x => (Real.sqrt_pos.2 (blockW_pos r l x)).ne'
      have hΨc : HasCompactSupport Ψ := by
        have h1 : HasCompactSupport fun x => g x + g (-x) := hgc.add (hgc.comp_homeomorph (Homeomorph.neg ℝ))
        have e : Ψ = fun x => (Real.sqrt (blockW r l x))⁻¹ * (g x + g (-x)) := by
          funext x; rw [hΨ]; ring
        rw [e]; exact h1.mul_left
      have hΨe : ∀ x, Ψ (-x) = Ψ x := fun x => by simp [hΨ, blockW_neg, add_comm]
      obtain ⟨h, hhe, hF⟩ := exists_even_schwartz_fourier Ψ hΨs hΨc hΨe
      have hmem : wPhi r l h ∈ S := by
        obtain ⟨y, hy⟩ := wPhi_mem_range_of_approx r l h fun δ hδ => exists_abel_approx hb h hhe (l + r + 1) hδ
        exact ⟨y, hy⟩
      have h0 := Submodule.inner_right_of_mem_orthogonal hmem hu
      rw [MeasureTheory.L2.inner_def] at h0
      rw [← h0]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_wPhi r l h).coeFn_toLp, ae_restrict_mem measurableSet_Ioi] with x hx hx0
      have hx' : (wPhi r l h : ℝ → ℂ) x = ((Real.sqrt (blockW r l x) : ℝ) : ℂ) * phi h x := hx
      have hgx : g (-x) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hm
        have := hgs hm
        simp only [mem_Ioi] at this hx0
        linarith
      have hW0 : Real.sqrt (blockW r l x) ≠ 0 := (Real.sqrt_pos.2 (blockW_pos r l x)).ne'
      have hphi : phi h x = ((phiW x : ℝ) : ℂ) * (((g x / Real.sqrt (blockW r l x)) : ℝ) : ℂ) := by
        unfold phi
        rw [hF, show 2 * Real.pi * (x / (2 * Real.pi)) = x by field_simp, hΨ]
        simp [hgx]
      rw [hx', hphi]
      have hW0' : ((Real.sqrt (blockW r l x) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hW0
      simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal, Complex.real_smul]
      push_cast
      field_simp
  have htop : S.topologicalClosure = ⊤ := Submodule.topologicalClosure_eq_top_iff.2 hbot
  rw [hSc.submodule_topologicalClosure_eq] at htop
  intro u
  have : u ∈ S := by rw [htop]; trivial
  obtain ⟨f, hf⟩ := this
  exact ⟨f, hf⟩

/-- The block targets of the radial test functions are dense in `L²(0, ∞)`. -/
theorem denseRange_blockF (hb : CoshApproxIter) (r l : ℕ) : DenseRange (blockF r l) := by
  have h := (blockL2_surjective hb r l).denseRange.comp (denseRange_blockE r l) (blockL2 r l).continuous
  have e : ⇑(blockL2 r l) ∘ ⇑(blockE r l) = ⇑(blockF r l) := funext fun G => blockL2_apply r l G
  rwa [e] at h

/-- **The Plancherel isometry of the continuous part of an opposite-sign block is onto**, given the `C^k` cosh
approximation. -/
theorem blockL2N_surjective (hb : CoshApproxIter) (s l : ℕ) : Function.Surjective (blockL2N s l) := by
  have hcl : IsClosed (Set.range (blockL2N s l)) := (blockL2N s l).isometry.isClosedEmbedding.isClosed_range
  have hsub : Set.range (blockF s l) ⊆ Set.range (blockL2N s l) := by
    rintro _ ⟨G, rfl⟩
    exact ⟨blockENc s l G, blockL2N_apply s l G⟩
  have huniv : Set.range (blockL2N s l) = Set.univ := by
    refine Set.eq_univ_of_univ_subset ?_
    rw [← (denseRange_blockF hb s l).closure_range]
    exact hcl.closure_subset_iff.2 hsub
  intro u
  have : u ∈ Set.range (blockL2N s l) := by rw [huniv]; trivial
  exact this

end Lightlike.Lorentz.SL2RPlancherel
