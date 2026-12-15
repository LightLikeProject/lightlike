import Lightlike.GR.MHVMax

/-!
# A chart of the momentum-conserving spinor kinematics

For angle spinors with `⟨01⟩ ≠ 0`, momentum conservation `Σ_t |t]⟨t| = 0` of `m + 3` gluons determines the square
spinors `|0]` and `|1]` from the others (`solveL`): contracting with `⟨1|` and `⟨0|` gives
`|0] = −Σ_{s ≥ 2} (⟨s1⟩/⟨01⟩) |s]` and `|1] = −Σ_{s ≥ 2} (⟨s0⟩/⟨10⟩) |s]`.

* `momRange_solveL`: the solved kinematics conserve momentum, for any free data;
* `solveL_eq_of_cons`: every momentum-conserving kinematics with `⟨01⟩ ≠ 0` is the solved kinematics of its own
  free data, so the momentum-conserving kinematics with `⟨01⟩ ≠ 0` are the image of the open set `⟨01⟩ ≠ 0` of the
  free data;
* `redL_solveL`: the reduction of the channel `[1, 2]` (`redL`, `redLt`) of the BCFW induction is, in these
  coordinates, the projection forgetting `⟨1|` and `|2]`;
* `rotLabels_solveL`: the cyclic relabelling of the induction maps the chart to itself.
-/

open Matrix Finset

noncomputable section

namespace Lightlike.SpinorHelicity

/-- **The square spinors of a momentum-conserving kinematics of `m + 3` gluons solved for `|0]` and `|1]`.** -/
def solveL (m : ℕ) (l lt : ℕ → Fin 2 → ℂ) : ℕ → Fin 2 → ℂ := fun t =>
  if t = 0 then -∑ s ∈ Ico 2 (m + 3), (angleBr (lt s) (lt 1) / angleBr (lt 0) (lt 1)) • l s
  else if t = 1 then -∑ s ∈ Ico 2 (m + 3), (angleBr (lt s) (lt 0) / angleBr (lt 1) (lt 0)) • l s
  else l t

lemma solveL_of_two_le {m t : ℕ} (l lt : ℕ → Fin 2 → ℂ) (ht : 2 ≤ t) : solveL m l lt t = l t := by
  simp [solveL, show t ≠ 0 by omega, show t ≠ 1 by omega]

lemma angleBr_swap (a b : Fin 2 → ℂ) : angleBr a b = -angleBr b a := by simp only [angleBr_eq]; ring

/-- The Schouten identity in the form used by the chart. -/
lemma schouten_chart (a b c : Fin 2 → ℂ) (h : angleBr a b ≠ 0) (i : Fin 2) :
    c i - angleBr c b / angleBr a b * a i - angleBr c a / angleBr b a * b i = 0 := by
  have hba : angleBr b a = -angleBr a b := by simp only [angleBr_eq]; ring
  rw [hba, div_neg, neg_mul, sub_neg_eq_add]
  field_simp
  simp only [angleBr_eq]
  fin_cases i <;> simp <;> ring

lemma momOf_sum' (s : Finset ℕ) (M : ℕ → Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ t ∈ s, momOf (M t) = momOf (∑ t ∈ s, M t) := by
  classical
  induction s using Finset.induction_on with
  | empty => funext μ; fin_cases μ <;> simp [momOf]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ih, momOf_add']

/-- **The solved kinematics conserve momentum.** -/
theorem momRange_solveL (m : ℕ) (l lt : ℕ → Fin 2 → ℂ) (h01 : angleBr (lt 0) (lt 1) ≠ 0) :
    momRange (fun t => nullMom (solveL m l lt t) (lt t)) 0 (m + 2) = 0 := by
  have hM : ∑ t ∈ Ico 0 (m + 2 + 1), vecMulVec (solveL m l lt t) (lt t) = 0 := by
    have hsplit : Ico 0 (m + 2 + 1) = insert 0 (insert 1 (Ico 2 (m + 3))) := by
      ext t; simp; omega
    rw [hsplit, sum_insert (by simp), sum_insert (by simp)]
    have hrest : ∑ t ∈ Ico 2 (m + 3), vecMulVec (solveL m l lt t) (lt t) =
        ∑ t ∈ Ico 2 (m + 3), vecMulVec (l t) (lt t) :=
      sum_congr rfl fun t ht => by rw [solveL_of_two_le l lt (mem_Ico.1 ht).1]
    rw [hrest]
    ext a b
    simp only [solveL, one_ne_zero, ite_false, ite_true, Matrix.add_apply, vecMulVec_apply,
      Matrix.sum_apply, Matrix.zero_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      neg_mul, Finset.sum_mul]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun s _ => ?_
    have := schouten_chart (lt 0) (lt 1) (lt s) h01 b
    linear_combination (l s a) * this
  unfold momRange
  rw [show (fun t => nullMom (solveL m l lt t) (lt t)) = fun t => momOf (-vecMulVec (solveL m l lt t) (lt t))
    from rfl, momOf_sum', Finset.sum_neg_distrib, hM, neg_zero]
  funext μ; fin_cases μ <;> simp [momOf]

/-- The entries of the momentum-conservation matrix `Σ_t |t]⟨t|` vanish. -/
lemma sum_vecMulVec_eq_zero_of_cons {m : ℕ} {L lt : ℕ → Fin 2 → ℂ}
    (hcons : momRange (fun t => nullMom (L t) (lt t)) 0 (m + 2) = 0) (a b : Fin 2) :
    ∑ t ∈ Ico 0 (m + 3), L t a * lt t b = 0 := by
  have h := congrArg momBispinor hcons
  unfold momRange at h
  rw [show (fun t => nullMom (L t) (lt t)) = fun t => momOf (-vecMulVec (L t) (lt t)) from rfl,
    momOf_sum', momBispinor_momOf] at h
  have h0 : momBispinor (0 : Fin 4 → ℂ) = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [momBispinor]
  rw [h0] at h
  have := congrFun (congrFun h a) b
  simp only [Finset.sum_neg_distrib, Matrix.neg_apply, Matrix.sum_apply, vecMulVec_apply,
    Matrix.zero_apply, neg_eq_zero] at this
  simpa using this

/-- **Uniqueness of the solved spinors**: a momentum-conserving kinematics with `⟨01⟩ ≠ 0` is the solved
kinematics of its own free data. -/
theorem solveL_eq_of_cons {m : ℕ} {L lt : ℕ → Fin 2 → ℂ} (h01 : angleBr (lt 0) (lt 1) ≠ 0)
    (hcons : momRange (fun t => nullMom (L t) (lt t)) 0 (m + 2) = 0) (t : ℕ) : solveL m L lt t = L t := by
  have h10 : angleBr (lt 1) (lt 0) ≠ 0 := by
    rw [angleBr_eq] at h01 ⊢; intro h; exact h01 (by linear_combination -h)
  have hsplit : Ico 0 (m + 3) = insert 0 (insert 1 (Ico 2 (m + 3))) := by ext t; simp; omega
  -- contract the conservation matrix with `⟨c|`
  have hc : ∀ c : Fin 2 → ℂ, ∀ a : Fin 2,
      L 0 a * angleBr (lt 0) c + L 1 a * angleBr (lt 1) c +
        ∑ s ∈ Ico 2 (m + 3), L s a * angleBr (lt s) c = 0 := by
    intro c a
    have e0 := sum_vecMulVec_eq_zero_of_cons hcons a 0
    have e1 := sum_vecMulVec_eq_zero_of_cons hcons a 1
    rw [hsplit, sum_insert (by simp), sum_insert (by simp)] at e0 e1
    simp only [angleBr_eq]
    have : ∑ s ∈ Ico 2 (m + 3), L s a * (lt s 0 * c 1 - lt s 1 * c 0) =
        (∑ s ∈ Ico 2 (m + 3), L s a * lt s 0) * c 1 - (∑ s ∈ Ico 2 (m + 3), L s a * lt s 1) * c 0 := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [this]
    linear_combination c 1 * e0 - c 0 * e1
  have hself : ∀ x : Fin 2 → ℂ, angleBr x x = 0 := fun x => by rw [angleBr_eq]; ring
  rcases Nat.lt_or_ge t 2 with ht | ht
  · interval_cases t
    · funext a
      have := hc (lt 1) a
      rw [hself, mul_zero, add_zero] at this
      simp only [solveL, ite_true, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have e : ∑ s ∈ Ico 2 (m + 3), angleBr (lt s) (lt 1) / angleBr (lt 0) (lt 1) * L s a =
          (∑ s ∈ Ico 2 (m + 3), L s a * angleBr (lt s) (lt 1)) / angleBr (lt 0) (lt 1) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun s _ => by ring
      rw [e]
      field_simp
      linear_combination -this
    · funext a
      have := hc (lt 0) a
      rw [hself, mul_zero, zero_add] at this
      simp only [solveL, one_ne_zero, ite_false, ite_true, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      have e : ∑ s ∈ Ico 2 (m + 3), angleBr (lt s) (lt 0) / angleBr (lt 1) (lt 0) * L s a =
          (∑ s ∈ Ico 2 (m + 3), L s a * angleBr (lt s) (lt 0)) / angleBr (lt 1) (lt 0) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun s _ => by ring
      rw [e]
      field_simp
      linear_combination -this
  · exact solveL_of_two_le L lt ht

/-- Momentum conservation from the vanishing of the entries of `Σ_t |t]⟨t|`. -/
lemma momRange_eq_zero_of_sum {n : ℕ} {L lt : ℕ → Fin 2 → ℂ}
    (h : ∀ a b : Fin 2, ∑ t ∈ Ico 0 (n + 1), L t a * lt t b = 0) :
    momRange (fun t => nullMom (L t) (lt t)) 0 n = 0 := by
  have hM : ∑ t ∈ Ico 0 (n + 1), vecMulVec (L t) (lt t) = 0 := by
    ext a b
    simpa [Matrix.sum_apply, vecMulVec_apply] using h a b
  unfold momRange
  rw [show (fun t => nullMom (L t) (lt t)) = fun t => momOf (-vecMulVec (L t) (lt t)) from rfl,
    momOf_sum', Finset.sum_neg_distrib, hM, neg_zero]
  funext μ; fin_cases μ <;> simp [momOf]

/-- The solved spinors depend on the square spinors only through `|t]`, `t ≥ 2`. -/
lemma solveL_congr {m : ℕ} {X Y : ℕ → Fin 2 → ℂ} (lt : ℕ → Fin 2 → ℂ) (h : ∀ t, 2 ≤ t → X t = Y t) :
    solveL m X lt = solveL m Y lt := by
  funext t
  have hs : ∀ c : ℕ → ℂ, ∑ s ∈ Ico 2 (m + 3), c s • X s = ∑ s ∈ Ico 2 (m + 3), c s • Y s :=
    fun c => Finset.sum_congr rfl fun s hs => by rw [h s (mem_Ico.1 hs).1]
  unfold solveL
  split_ifs with h0 h1
  · rw [hs]
  · rw [hs]
  · exact h t (by omega)

/-- **The reduced kinematics of the channel `[1, 2]` conserve momentum.** -/
theorem momRange_red {m : ℕ} {L lt : ℕ → Fin 2 → ℂ} (h02 : angleBr (lt 0) (lt 2) ≠ 0)
    (hcons : momRange (fun t => nullMom (L t) (lt t)) 0 (m + 3) = 0) :
    momRange (fun t => nullMom (redL L lt t) (redLt lt t)) 0 (m + 2) = 0 := by
  refine momRange_eq_zero_of_sum fun a b => ?_
  have e := sum_vecMulVec_eq_zero_of_cons (m := m + 1) hcons a b
  have hs1 : Ico 0 (m + 1 + 3) = insert 0 (insert 1 (insert 2 (Ico 3 (m + 4)))) := by ext t; simp; omega
  have hs2 : Ico 0 (m + 2 + 1) = insert 0 (insert 1 (Ico 2 (m + 3))) := by ext t; simp; omega
  rw [hs1, sum_insert (by simp), sum_insert (by simp), sum_insert (by simp)] at e
  rw [hs2, sum_insert (by simp), sum_insert (by simp)]
  have hshift : ∑ t ∈ Ico 2 (m + 3), redL L lt t a * redLt lt t b = ∑ t ∈ Ico 3 (m + 4), L t a * lt t b := by
    rw [show Ico 3 (m + 4) = (Ico 2 (m + 3)).map ⟨(· + 1), add_left_injective 1⟩ by
      ext t; simp; constructor
      · intro h; exact ⟨t - 1, by omega, by omega⟩
      · rintro ⟨u, hu, rfl⟩; omega, Finset.sum_map]
    refine Finset.sum_congr rfl fun t ht => ?_
    have := (mem_Ico.1 ht).1
    simp [redL, redLt, show t ≠ 0 by omega, show t ≠ 1 by omega]
  rw [hshift]
  have hsch := schouten_chart (lt 0) (lt 2) (lt 1) h02 b
  simp only [redL, redLt, ite_true, one_ne_zero, ite_false, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hc : angleBr (lt 1) (lt 0) / angleBr (lt 2) (lt 0) = angleBr (lt 0) (lt 1) / angleBr (lt 0) (lt 2) := by
    rw [angleBr_swap (lt 1), angleBr_swap (lt 2), neg_div_neg_eq]
  rw [hc] at hsch
  linear_combination e - L 1 a * hsch

/-- **The reduction of the channel `[1, 2]` is a coordinate projection of the chart**: the reduced kinematics of
the solved kinematics of `m + 4` gluons are the solved kinematics of `m + 3` gluons whose free data forget `⟨1|`
and `|2]`. -/
theorem redL_solveL (m : ℕ) (l lt : ℕ → Fin 2 → ℂ) (h01 : angleBr (lt 0) (lt 1) ≠ 0)
    (h02 : angleBr (lt 0) (lt 2) ≠ 0) :
    redL (solveL (m + 1) l lt) lt = solveL m (fun t => l (t + 1)) (redLt lt) := by
  have hcons := momRange_solveL (m + 1) l lt h01
  have hred := momRange_red (m := m) h02 hcons
  have h01' : angleBr (redLt lt 0) (redLt lt 1) ≠ 0 := by simpa [redLt] using h02
  funext t
  rw [← solveL_eq_of_cons h01' hred t]
  refine congrFun (solveL_congr (redLt lt) fun u hu => ?_) t
  simp [redL, show u ≠ 0 by omega, show u ≠ 1 by omega, solveL_of_two_le l lt (show 2 ≤ u + 1 by omega)]

/-- **The cyclic relabelling maps the chart to itself**: the rotated solved kinematics are the solved kinematics of
their own free data, whenever `⟨12⟩ ≠ 0`. -/
theorem rotLabels_solveL (m : ℕ) (l lt : ℕ → Fin 2 → ℂ) (h01 : angleBr (lt 0) (lt 1) ≠ 0)
    (h12 : angleBr (lt 1) (lt 2) ≠ 0) :
    solveL m (rotLabels (solveL m l lt) (m + 2)) (rotLabels lt (m + 2)) = rotLabels (solveL m l lt) (m + 2) := by
  have hcons := momRange_solveL m l lt h01
  have hrot : momRange (fun t => nullMom (rotLabels (solveL m l lt) (m + 2) t) (rotLabels lt (m + 2) t)) 0 (m + 2) =
      0 := by
    have e : (fun t => nullMom (rotLabels (solveL m l lt) (m + 2) t) (rotLabels lt (m + 2) t)) =
        rotLabels (fun t => nullMom (solveL m l lt t) (lt t)) (m + 2) := by
      funext t; unfold rotLabels; split_ifs <;> rfl
    rw [e, momRange_rotLabels_total, hcons]
  have h01' : angleBr (rotLabels lt (m + 2) 0) (rotLabels lt (m + 2) 1) ≠ 0 := by
    simpa [rotLabels, show (0 : ℕ) < m + 2 by omega, show 1 < m + 2 by omega] using h12
  funext t
  exact solveL_eq_of_cons h01' hrot t

end Lightlike.SpinorHelicity
