import Lightlike.TemperleyLieb.MarkovTrace
import Lightlike.TuraevViro.QSixJGenericKL
import Lightlike.TemperleyLieb.Rank

/-!
# Continuity in the angle of the Temperley–Lieb model at `q = e^{iθ}`

`EntryCont n m F θ₀`: the operators `F θ` send the window `n` to the window `m` and their entries on the window `n`
are continuous at `θ₀`. The class is closed under sums, products and continuous scalars, and contains the generators
`e_j`, the cups and caps, and the Jones–Wenzl projectors `p_m` at `θ₀` with `Δ_j(θ₀) ≠ 0` for `j < m`
(`entryCont_jwAt`, by the Jones–Wenzl recursion). A closed diagram of such operators has a continuous value
(`EntryCont.continuousAt_closedVal`). This is the tool for passing from generic `θ` to the root of unity.
-/

open Complex Finsupp Lightlike.TemperleyLieb

namespace Lightlike.TV

/-- An operator that keeps the window on its basis vectors keeps the window. -/
lemma preserves_of_single {n m : ℕ} {F : Module.End ℂ (ModelSpace ℂ)}
    (h : ∀ σ ∈ tailZero n, F (single σ 1) ∈ Win ℂ m) : ∀ v ∈ Win ℂ n, F v ∈ Win ℂ m := by
  intro v hv
  rw [Win, Finsupp.supported_eq_span_single] at hv
  induction hv using Submodule.span_induction with
  | mem x hx => obtain ⟨σ, hσ, rfl⟩ := hx; exact h σ hσ
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- An operator family whose entries on the window `n` are continuous at `θ₀`, and which preserves the window. -/
structure EntryCont (n m : ℕ) (F : ℝ → Module.End ℂ (ModelSpace ℂ)) (θ₀ : ℝ) : Prop where
  win : ∀ θ, ∀ σ ∈ tailZero n, F θ (single σ 1) ∈ Win ℂ m
  cont : ∀ σ ∈ tailZero n, ∀ τ, ContinuousAt (fun θ => F θ (single σ 1) τ) θ₀

lemma EntryCont.add {n m : ℕ} {F G : ℝ → Module.End ℂ (ModelSpace ℂ)} {θ₀ : ℝ} (hF : EntryCont n m F θ₀)
    (hG : EntryCont n m G θ₀) : EntryCont n m (fun θ => F θ + G θ) θ₀ where
  win θ σ hσ := Submodule.add_mem _ (hF.win θ σ hσ) (hG.win θ σ hσ)
  cont σ hσ τ := by
    simp only [LinearMap.add_apply, Finsupp.add_apply]
    exact (hF.cont σ hσ τ).add (hG.cont σ hσ τ)

lemma EntryCont.smul {n m : ℕ} {F : ℝ → Module.End ℂ (ModelSpace ℂ)} {c : ℝ → ℂ} {θ₀ : ℝ} (hc : ContinuousAt c θ₀)
    (hF : EntryCont n m F θ₀) : EntryCont n m (fun θ => c θ • F θ) θ₀ where
  win θ σ hσ := Submodule.smul_mem _ _ (hF.win θ σ hσ)
  cont σ hσ τ := by
    simp only [LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul]
    exact hc.mul (hF.cont σ hσ τ)

lemma EntryCont.mul {n m p : ℕ} {F G : ℝ → Module.End ℂ (ModelSpace ℂ)} {θ₀ : ℝ} (hF : EntryCont m p F θ₀)
    (hG : EntryCont n m G θ₀) : EntryCont n p (fun θ => F θ * G θ) θ₀ where
  win θ σ hσ := by
    rw [Module.End.mul_apply]
    exact preserves_of_single (hF.win θ) _ (hG.win θ σ hσ)
  cont σ hσ τ := by
    have e : (fun θ => (F θ * G θ) (single σ 1) τ) =
        fun θ => ∑ ρ ∈ winSet m, G θ (single σ 1) ρ * F θ (single ρ 1) τ := by
      funext θ
      rw [Module.End.mul_apply, apply_eq_sum_winSet (hG.win θ σ hσ)]
    rw [e]
    exact tendsto_finset_sum _ fun ρ hρ => (hG.cont σ hσ ρ).mul (hF.cont ρ (mem_winSet.mp hρ) τ)

lemma EntryCont.one (n : ℕ) (θ₀ : ℝ) : EntryCont n n (fun _ => (1 : Module.End ℂ (ModelSpace ℂ))) θ₀ where
  win θ σ hσ := single_mem_Win hσ 1
  cont σ _ τ := continuousAt_const

lemma continuous_coe_qE : Continuous (fun θ : ℝ => ((qE θ : ℂˣ) : ℂ)) := by
  simp only [coe_qE]; fun_prop

lemma continuous_coe_qE_inv : Continuous (fun θ : ℝ => (((qE θ)⁻¹ : ℂˣ) : ℂ)) := by
  simp only [Units.val_inv_eq_inv_val, coe_qE, ← Complex.exp_neg]; fun_prop

lemma continuous_loopVal_qE : Continuous (fun θ : ℝ => loopVal (qE θ)) := by
  unfold loopVal; exact continuous_coe_qE.neg.sub continuous_coe_qE_inv

lemma continuous_chebD_qE (m : ℕ) : Continuous (fun θ : ℝ => chebD (loopVal (qE θ)) m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m, ih with
    | 0, _ => simp [chebD]; exact continuous_const
    | 1, _ => simpa [chebD] using continuous_loopVal_qE
    | m + 2, ih =>
      simp only [chebD_succ_succ]
      exact (continuous_loopVal_qE.mul (ih (m + 1) (by omega))).sub (ih m (by omega))

/-- The generators at `q = e^{iθ}` have continuous entries and keep the windows they fit in. -/
lemma entryCont_modelE {n j : ℕ} (hj : j + 2 ≤ n) (θ₀ : ℝ) :
    EntryCont n n (fun θ => (modelE (qE θ) j : Module.End ℂ (ModelSpace ℂ))) θ₀ where
  win θ σ hσ := modelE_preserves (qE θ) hj _ (single_mem_Win hσ 1)
  cont σ _ τ := by
    simp only [modelE_single, one_smul, eBasis_apply]
    split_ifs <;> first
      | exact continuousAt_const
      | exact (continuousAt_const.sub (continuous_coe_qE.continuousAt.mul continuousAt_const))
      | exact (continuousAt_const.sub (continuous_coe_qE_inv.continuousAt.mul continuousAt_const))
      | (simp only [mul_zero, mul_one, sub_zero, zero_sub]
         first
           | exact continuousAt_const
           | exact continuous_coe_qE.continuousAt.neg
           | exact continuous_coe_qE_inv.continuousAt.neg
           | exact continuous_coe_qE.continuousAt
           | exact continuous_coe_qE_inv.continuousAt)

/-- **The Jones–Wenzl projectors at `q = e^{iθ}` have continuous entries** at `θ₀` when `Δ_j(θ₀) ≠ 0`, `j < m`. -/
lemma entryCont_jwAt {n s : ℕ} (θ₀ : ℝ) : ∀ m, s + m ≤ n → (∀ j, j < m → chebD (loopVal (qE θ₀)) j ≠ 0) →
    EntryCont n n (fun θ => (jwAt (qE θ) s m : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hd
    match m, ih, hm, hd with
    | 0, _, _, _ => simpa [jwAt, jw_zero] using EntryCont.one n θ₀
    | 1, _, _, _ => simpa [jwAt, jw_one] using EntryCont.one n θ₀
    | m + 2, ih, hm, hd =>
      have h1 := ih (m + 1) (by omega) (by omega) (fun j hj => hd j (by omega))
      have he := entryCont_modelE (n := n) (j := m + s) (by omega) θ₀
      have hc : ContinuousAt (fun θ => chebD (loopVal (qE θ)) m / chebD (loopVal (qE θ)) (m + 1)) θ₀ :=
        (continuous_chebD_qE m).continuousAt.div (continuous_chebD_qE (m + 1)).continuousAt (hd (m + 1) (by omega))
      have e : (fun θ => (jwAt (qE θ) s (m + 2) : Module.End ℂ (ModelSpace ℂ))) = fun θ =>
          jwAt (qE θ) s (m + 1) + (-(chebD (loopVal (qE θ)) m / chebD (loopVal (qE θ)) (m + 1))) •
            (jwAt (qE θ) s (m + 1) * modelE (qE θ) (m + s) * jwAt (qE θ) s (m + 1)) := by
        funext θ; simp only [jwAt, jw]; rw [sub_eq_add_neg, ← neg_smul]
      rw [e]
      exact h1.add (EntryCont.smul hc.neg ((h1.mul he).mul h1))

/-- The cups at `q = e^{iθ}`: from the window `n` to the window `n + 2`. -/
lemma entryCont_cupOp {n i : ℕ} (hi : i ≤ n) (θ₀ : ℝ) :
    EntryCont n (n + 2) (fun θ => (cupOp (qE θ) i : Module.End ℂ (ModelSpace ℂ))) θ₀ where
  win θ σ hσ := by
    rw [cupOp_single, one_smul, cupBasis]
    exact Submodule.sub_mem _
      (single_mem_Win (insertTwo_mem_tailZero hi hσ _ _ (Or.inr (by omega)) (Or.inr (by omega))) 1)
      (Submodule.smul_mem _ _
        (single_mem_Win (insertTwo_mem_tailZero hi hσ _ _ (Or.inr (by omega)) (Or.inr (by omega))) 1))
  cont σ _ τ := by
    simp only [cupOp_single, one_smul, cupBasis, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    exact continuousAt_const.sub (continuous_coe_qE.continuousAt.mul continuousAt_const)

/-- The caps at `q = e^{iθ}`: from the window `n + 2` to the window `n`. -/
lemma entryCont_capOp {n i : ℕ} (hi : i ≤ n) (θ₀ : ℝ) :
    EntryCont (n + 2) n (fun θ => (capOp (qE θ) i : Module.End ℂ (ModelSpace ℂ))) θ₀ where
  win θ σ hσ := by
    rw [capOp_single, one_smul, capBasis]
    simpa using single_mem_Win (removeTwo_mem_tailZero (n := n + 2) (by omega) hσ) (capWeight (qE θ) (σ i) (σ (i + 1)))
  cont σ _ τ := by
    simp only [capOp_single, one_smul, capBasis]
    by_cases h : removeTwo σ i = τ
    · subst h
      simp only [Finsupp.single_eq_same]
      unfold capWeight
      split <;> first | exact continuousAt_const | exact continuous_coe_qE_inv.continuousAt.neg
    · simp only [Finsupp.single_eq_of_ne (Ne.symm h)]
      exact continuousAt_const

/-- **The value of a closed diagram is continuous** for a family with continuous entries on the empty window. -/
lemma EntryCont.continuousAt_closedVal {F : ℝ → Module.End ℂ (ModelSpace ℂ)} {θ₀ : ℝ} (hF : EntryCont 0 0 F θ₀) :
    ContinuousAt (fun θ => closedVal (F θ)) θ₀ :=
  hF.cont vacSeq (fun _ _ => rfl) vacSeq

end Lightlike.TV
