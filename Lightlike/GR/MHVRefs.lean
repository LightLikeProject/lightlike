import Lightlike.GR.MHVVanishing
import Lightlike.GR.MHVThreeGen

/-!
# The Feynman amplitude does not depend on the reference spinors

Changing the reference spinor of the polarization of one gluon shifts it by a multiple of its momentum
(`epsPlus_sub_epsPlus`, `epsMinus_sub_epsMinus`), and the amplitude is invariant under such a shift
(`bgAmplitude_update_add_mom`: multilinearity and the Ward identity). Doing this leg by leg shows that the amplitude
with the polarizations `ε_±(p_t; q_t)` is independent of the references (`bgAmplitude_refs`), for conserved null
momenta, nonvanishing channel propagators and nonvanishing reference brackets.

The three-gluon amplitudes with general references are `bgAmplitude_three_mmp_gen` and `bgAmplitude_three_ppm_gen`
(`MHVThreeGen.lean`).

The vanishing for any references, `bgAmplitude_allPlus_refs` and `bgAmplitude_oneMinus_refs`, reduces to the
common-reference forms `Lightlike.SpinorHelicity.bgAmplitude_eq_zero_of_angle`,
`Lightlike.SpinorHelicity.bgAmplitude_allPlus` and `Lightlike.SpinorHelicity.bgAmplitude_oneMinus` in
Lightlike/GR/MHVVanishing.lean (imported here), with the shift invariance
`Lightlike.SpinorHelicity.bgAmplitude_update_add_mom` in Lightlike/GR/FeynmanWard.lean (imported by MHVVanishing.lean).
-/

open Matrix

noncomputable section

namespace Lightlike.SpinorHelicity

/-- The polarizations with the helicity pattern `neg` and the reference spinors `qS` (for negative legs, `|q]`) and `qA`
(for positive legs, `⟨q|`). -/
def polRef (neg : ℕ → Prop) [DecidablePred neg] (l lt qS qA : ℕ → Fin 2 → ℂ) (t : ℕ) : Fin 4 → ℂ :=
  if neg t then epsMinus (l t) (lt t) (qS t) else epsPlus (l t) (lt t) (qA t)

/-- Auxiliary statement `bgCurrent_congr_le` for the true MHV amplitudes. -/
lemma bgCurrent_congr_le (p e e' : ℕ → Fin 4 → ℂ) (N : ℕ) (h : ∀ t ≤ N, e t = e' t) :
    ∀ n a b, b - a ≤ n → a ≤ b → b ≤ N → bgCurrent p e a b = bgCurrent p e' a b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hn hab hbN
    rcases Nat.lt_or_ge a b with hlt | hge
    · rw [bgCurrent_of_lt p e hlt, bgCurrent_of_lt p e' hlt]
      congr 1
      refine bgVertexSum_congr p a b fun c d hac hcd hdb hlen => ?_
      exact ih (d - c) (by omega) c d le_rfl hcd (by omega)
    · have : a = b := le_antisymm hab hge
      subst this
      rw [bgCurrent_self, bgCurrent_self]; exact h a hbN

/-- Auxiliary statement `bgAmplitude_congr_le` for the true MHV amplitudes. -/
lemma bgAmplitude_congr_le (m : ℕ) (p : ℕ → Fin 4 → ℂ) {e e' : ℕ → Fin 4 → ℂ} (h : ∀ t ≤ m + 2, e t = e' t) :
    bgAmplitude m p e = bgAmplitude m p e' := by
  unfold bgAmplitude
  rw [h (m + 2) le_rfl]
  congr 1
  refine bgVertexSum_congr p 0 (m + 1) fun c d hac hcd hdb hlen => ?_
  exact bgCurrent_congr_le p e e' (m + 2) h (d - c) c d le_rfl hcd (by omega)

/-- **Reference independence of the Feynman amplitude.** -/
theorem bgAmplitude_refs (m : ℕ) (neg : ℕ → Prop) [DecidablePred neg] (l lt qS qA qS' qA' : ℕ → Fin 2 → ℂ)
    (p : ℕ → Fin 4 → ℂ) (hp : ∀ t, p t = nullMom (l t) (lt t)) (hcons : momRange p 0 (m + 2) = 0)
    (hprop : ∀ c d, c < d → d ≤ m + 1 → ¬ (c = 0 ∧ d = m + 1) →
      mdot (momRange p c d) (momRange p c d) ≠ 0)
    (hS : ∀ t ≤ m + 2, neg t → squareBr (qS t) (l t) ≠ 0 ∧ squareBr (qS' t) (l t) ≠ 0)
    (hA : ∀ t ≤ m + 2, ¬ neg t → angleBr (qA t) (lt t) ≠ 0 ∧ angleBr (qA' t) (lt t) ≠ 0) :
    bgAmplitude m p (polRef neg l lt qS qA) = bgAmplitude m p (polRef neg l lt qS' qA') := by
  classical
  have hnull : ∀ t ≤ m + 2, mdot (p t) (p t) = 0 := fun t _ => by rw [hp]; exact mdot_nullMom_self _ _
  set e := polRef neg l lt qS qA with he
  set eS : Finset ℕ → ℕ → Fin 4 → ℂ := fun S t => if t ∈ S then polRef neg l lt qS' qA' t else e t with heS
  have htrS : ∀ S : Finset ℕ, ∀ s, mdot (eS S s) (p s) = 0 := fun S s => by
    simp only [heS, he, polRef]
    rw [hp]
    by_cases hs : s ∈ S
    · rw [if_pos hs]
      by_cases hn : neg s
      · rw [if_pos hn, mdot_comm]; exact mdot_epsMinus _ _ _
      · rw [if_neg hn, mdot_comm]; exact mdot_epsPlus _ _ _
    · rw [if_neg hs]
      by_cases hn : neg s
      · rw [if_pos hn, mdot_comm]; exact mdot_epsMinus _ _ _
      · rw [if_neg hn, mdot_comm]; exact mdot_epsPlus _ _ _
  have key : ∀ S : Finset ℕ, (∀ t ∈ S, t ≤ m + 2) → bgAmplitude m p (eS S) = bgAmplitude m p e := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; congr 1
    | insert t S ht ih =>
      intro hSS
      have ht' : t ≤ m + 2 := hSS t (Finset.mem_insert_self _ _)
      have ih' := ih fun s hs => hSS s (Finset.mem_insert_of_mem hs)
      have hshift : ∃ c : ℂ, polRef neg l lt qS' qA' t = polRef neg l lt qS qA t + c • p t := by
        by_cases hn : neg t
        · have := epsMinus_sub_epsMinus (l t) (lt t) (qS t) (qS' t) (hS t ht' hn).1 (hS t ht' hn).2
          refine ⟨-((Real.sqrt 2 : ℝ) : ℂ) * squareBr (qS t) (qS' t) / (squareBr (qS t) (l t) * squareBr (qS' t) (l t)), ?_⟩
          rw [hp, polRef, polRef, if_pos hn, if_pos hn, ← this]; abel
        · have := epsPlus_sub_epsPlus (l t) (lt t) (qA t) (qA' t) (hA t ht' hn).1 (hA t ht' hn).2
          refine ⟨-((Real.sqrt 2 : ℝ) : ℂ) * angleBr (qA t) (qA' t) / (angleBr (qA t) (lt t) * angleBr (qA' t) (lt t)), ?_⟩
          rw [hp, polRef, polRef, if_neg hn, if_neg hn, ← this]; abel
      obtain ⟨c, hc⟩ := hshift
      have hnew : eS (insert t S) = Function.update (eS S) t (eS S t + c • p t) := by
        funext s
        by_cases hst : s = t
        · subst hst
          simp only [heS, Finset.mem_insert_self, if_true, Function.update_self, ht, if_false]
          rw [hc]
        · simp only [heS, Finset.mem_insert, hst, false_or, Function.update_of_ne hst]
      rw [hnew, bgAmplitude_update_add_mom m p (eS S) ht' hnull hcons hprop (fun s _ _ => htrS S s), ih']
  have h := key (Finset.range (m + 3)) fun t ht => by have := Finset.mem_range.1 ht; omega
  rw [← h]
  exact (bgAmplitude_congr_le m p (fun t ht => by
    simp only [heS, Finset.mem_range]; rw [if_pos (by omega)])).symm

/-- Auxiliary statement: the three momenta of `l`, `lt` sum to zero. -/
lemma momRange_three_eq_zero (l lt : ℕ → Fin 2 → ℂ)
    (h : Conserved3 (fun i : Fin 3 => l i) (fun i : Fin 3 => lt i)) (p : ℕ → Fin 4 → ℂ)
    (hp : ∀ t, p t = nullMom (l t) (lt t)) : momRange p 0 2 = 0 := by
  have hs := (conserved3_iff _ _).1 h
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] at hs
  have e : momRange p 0 2 = p 0 + p 1 + p 2 := by
    simp [momRange, Finset.sum_range_succ]
  rw [e, hp, hp, hp]; exact hs

/-- **The three-gluon MHV amplitude `A[1⁻2⁻3⁺]` with independent reference spinors** (Elvang-Huang (2.73)-(2.77)):
for references `|q₁]`, `|q₂]` of the negative legs and `⟨q₃|` of the positive leg, chosen independently, the
amplitude is `⟨12⟩³/(⟨23⟩⟨31⟩)`. -/
theorem bgAmplitude_three_mmp_refs (l lt qS qA : ℕ → Fin 2 → ℂ)
    (h : Conserved3 (fun i : Fin 3 => l i) (fun i : Fin 3 => lt i)) (p : ℕ → Fin 4 → ℂ)
    (hp : ∀ t, p t = nullMom (l t) (lt t))
    (hq0 : squareBr (qS 0) (l 0) ≠ 0) (hq1 : squareBr (qS 1) (l 1) ≠ 0) (hqa : angleBr (qA 2) (lt 2) ≠ 0)
    (a12 : angleBr (lt 1) (lt 2) ≠ 0) (a20 : angleBr (lt 2) (lt 0) ≠ 0) :
    bgAmplitude 0 p (polRef (fun t => t = 0 ∨ t = 1) l lt qS qA) =
      angleBr (lt 0) (lt 1) ^ 3 / (angleBr (lt 1) (lt 2) * angleBr (lt 2) (lt 0)) := by
  have hc := contract_conserved3 h (lt 2) (qS 0)
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] at hc
  have hq01 : squareBr (qS 0) (l 1) ≠ 0 := by
    intro h0
    have z : angleBr (lt 2) (lt 2) = 0 := by rw [angleBr_eq]; ring
    rw [squareBr_antisymm (l 1), h0, neg_zero, mul_zero, z, zero_mul, add_zero, add_zero,
      squareBr_antisymm (l 0)] at hc
    have : angleBr (lt 2) (lt 0) * squareBr (qS 0) (l 0) = 0 := by linear_combination -hc
    exact mul_ne_zero a20 hq0 this
  rw [bgAmplitude_refs 0 _ l lt qS qA (fun _ => qS 0) qA p hp (momRange_three_eq_zero l lt h p hp)
    (fun c d h1 h2 h3 => absurd ⟨by omega, by omega⟩ h3)
    (fun t ht hn => by
      rcases hn with rfl | rfl
      · exact ⟨hq0, hq0⟩
      · exact ⟨hq1, hq01⟩)
    (fun t ht hn => by
      have : t = 2 := by omega
      subst this; exact ⟨hqa, hqa⟩)]
  exact bgAmplitude_three_mmp (fun i : Fin 3 => l i) (fun i : Fin 3 => lt i) h (qS 0) (qA 2) p _
    (hp 0) (hp 1) (by simp [polRef]) (by simp [polRef]) (by simp [polRef]) hq0 hq01 hqa a12 a20

/-- **The three-gluon MHV amplitude `A[1⁻2⁺3⁻]` with independent reference spinors** (Elvang-Huang (2.77)):
`⟨31⟩³/(⟨12⟩⟨23⟩)` for references `|q₁]`, `|q₃]`, `⟨q₂|` chosen independently. -/
theorem bgAmplitude_three_mpm_refs (l lt qS qA : ℕ → Fin 2 → ℂ)
    (h : Conserved3 (fun i : Fin 3 => l i) (fun i : Fin 3 => lt i)) (p : ℕ → Fin 4 → ℂ)
    (hp : ∀ t, p t = nullMom (l t) (lt t))
    (hq2 : squareBr (qS 2) (l 2) ≠ 0) (hq0 : squareBr (qS 0) (l 0) ≠ 0) (hqa : angleBr (qA 1) (lt 1) ≠ 0)
    (a01 : angleBr (lt 0) (lt 1) ≠ 0) (a12 : angleBr (lt 1) (lt 2) ≠ 0) :
    bgAmplitude 0 p (polRef (fun t => t = 0 ∨ t = 2) l lt qS qA) =
      angleBr (lt 2) (lt 0) ^ 3 / (angleBr (lt 0) (lt 1) * angleBr (lt 1) (lt 2)) := by
  have hc := contract_conserved3 h (lt 1) (qS 0)
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] at hc
  have hq02 : squareBr (qS 0) (l 2) ≠ 0 := by
    intro h0
    have z : angleBr (lt 1) (lt 1) = 0 := by rw [angleBr_eq]; ring
    rw [squareBr_antisymm (l 2), h0, neg_zero, mul_zero, z, zero_mul, add_zero, add_zero,
      squareBr_antisymm (l 0)] at hc
    have : angleBr (lt 1) (lt 0) * squareBr (qS 0) (l 0) = 0 := by linear_combination -hc
    exact mul_ne_zero (by rw [angleBr_antisymm]; exact neg_ne_zero.mpr a01) hq0 this
  rw [bgAmplitude_refs 0 _ l lt qS qA (fun _ => qS 0) qA p hp (momRange_three_eq_zero l lt h p hp)
    (fun c d h1 h2 h3 => absurd ⟨by omega, by omega⟩ h3)
    (fun t ht hn => by
      rcases hn with rfl | rfl
      · exact ⟨hq0, hq0⟩
      · exact ⟨hq2, hq02⟩)
    (fun t ht hn => by
      have : t = 1 := by omega
      subst this; exact ⟨hqa, hqa⟩)]
  exact bgAmplitude_three_mpm (fun i : Fin 3 => l i) (fun i : Fin 3 => lt i) h (qS 0) (qA 1) p _
    (hp 0) (hp 1) (hp 2) (by simp [polRef]) (by simp [polRef]) (by simp [polRef]) hq02 hq0 hqa a01 a12

/-! ### The vanishing amplitudes for any reference spinors -/

/-- A reference spinor with nonvanishing angle brackets against finitely many nonzero angle spinors: `(1, c)` for `c`
off the finitely many ratios `lt₁/lt₀`. -/
lemma exists_angleBr_ne_zero (lt : ℕ → Fin 2 → ℂ) (N : ℕ) (h : ∀ t ≤ N, lt t ≠ 0) :
    ∃ qa : Fin 2 → ℂ, ∀ t ≤ N, angleBr qa (lt t) ≠ 0 := by
  classical
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ((Finset.range (N + 1)).image fun t => lt t 1 / lt t 0)
  refine ⟨![1, c], fun t ht => ?_⟩
  rw [angleBr_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_mul]
  intro h0
  by_cases h00 : lt t 0 = 0
  · apply h t ht
    funext i
    fin_cases i
    · exact h00
    · simpa [h00] using h0
  · apply hc
    refine Finset.mem_image.2 ⟨t, Finset.mem_range.2 (by omega), ?_⟩
    field_simp
    linear_combination h0

/-- **The all-plus amplitude vanishes for any reference spinors** (Dixon (38), Elvang-Huang (2.108)): with the
polarizations `ε₊(p_t; q_t)` and references `⟨q_t|` chosen independently for each gluon, for conserved null momenta and
nonvanishing channel propagators. -/
theorem bgAmplitude_allPlus_refs (m : ℕ) (l lt qA : ℕ → Fin 2 → ℂ) (p : ℕ → Fin 4 → ℂ)
    (hp : ∀ t, p t = nullMom (l t) (lt t)) (hcons : momRange p 0 (m + 2) = 0)
    (hprop : ∀ c d, c < d → d ≤ m + 1 → ¬ (c = 0 ∧ d = m + 1) →
      mdot (momRange p c d) (momRange p c d) ≠ 0)
    (hA : ∀ t ≤ m + 2, angleBr (qA t) (lt t) ≠ 0) :
    bgAmplitude m p (fun t => epsPlus (l t) (lt t) (qA t)) = 0 := by
  classical
  obtain ⟨qa, hqa⟩ := exists_angleBr_ne_zero lt (m + 2) fun t ht h0 => hA t ht (by rw [h0, angleBr_eq]; simp)
  have hpol : ∀ q : ℕ → Fin 2 → ℂ,
      polRef (fun _ => False) l lt q q = fun t => epsPlus (l t) (lt t) (q t) := fun q => by
    funext t; simp [polRef]
  rw [← hpol qA, bgAmplitude_refs m (fun _ => False) l lt qA qA (fun _ => qa) (fun _ => qa) p hp hcons hprop
    (fun t _ hn => hn.elim) (fun t ht _ => ⟨hA t ht, hqa t ht⟩), hpol]
  exact bgAmplitude_eq_zero_of_angle m p _ qa fun t _ => inV_epsPlus _ _ _

/-- **The single-minus amplitude vanishes for any reference spinors** (Dixon (38), Elvang-Huang (2.108)): negative
gluon `k` with reference `|q_k]`, positive gluons with references `⟨q_t|`, all chosen independently, for conserved null
momenta, nonvanishing channel propagators and `⟨k t⟩ ≠ 0`. -/
theorem bgAmplitude_oneMinus_refs (m k : ℕ) (l lt qS qA : ℕ → Fin 2 → ℂ) (p : ℕ → Fin 4 → ℂ)
    (hp : ∀ t, p t = nullMom (l t) (lt t)) (hcons : momRange p 0 (m + 2) = 0)
    (hprop : ∀ c d, c < d → d ≤ m + 1 → ¬ (c = 0 ∧ d = m + 1) →
      mdot (momRange p c d) (momRange p c d) ≠ 0)
    (hS : squareBr (qS k) (l k) ≠ 0) (hA : ∀ t ≤ m + 2, t ≠ k → angleBr (qA t) (lt t) ≠ 0)
    (hkt : ∀ t ≤ m + 2, t ≠ k → angleBr (lt k) (lt t) ≠ 0) :
    bgAmplitude m p (polRef (· = k) l lt qS qA) = 0 := by
  classical
  rw [bgAmplitude_refs m (· = k) l lt qS qA qS (fun _ => lt k) p hp hcons hprop
    (fun t _ hn => by subst hn; exact ⟨hS, hS⟩) (fun t ht hn => ⟨hA t ht hn, hkt t ht hn⟩)]
  refine bgAmplitude_eq_zero_of_angle m p _ (lt k) fun t _ => ?_
  by_cases htk : t = k
  · dsimp only [polRef]; rw [if_pos htk]; subst htk; exact inV_epsMinus _ _ _
  · dsimp only [polRef]; rw [if_neg htk]; exact inV_epsPlus _ _ _

end Lightlike.SpinorHelicity
