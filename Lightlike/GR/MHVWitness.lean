import Lightlike.GR.MHVChart

/-!
# Witnesses for the non-degeneracy conditions of the Parke-Taylor induction

Sparse kinematics: angle spinors `⟨t| = (1, t)` (all angle brackets `⟨ab⟩ = b − a` nonzero) and square spinors
`|s] = v s` on a finite support `S ⊆ {2, …, m + 2}`, zero elsewhere, with `|0]`, `|1]` solved by momentum conservation
(`solveL`): `|0] = Σ_{s ∈ S} (s − 1) |s]` and `|1] = −Σ_{s ∈ S} s |s]`. Each non-degeneracy condition of the induction
is shown to hold at one such point for every number of gluons.
-/

open Finset Matrix

noncomputable section

namespace Lightlike.SpinorHelicity

/-- The angle spinors of the witnesses: `⟨t| = (1, t)`. -/
def wLt : ℕ → Fin 2 → ℂ := fun t => ![1, (t : ℂ)]

lemma angleBr_wLt (a b : ℕ) : angleBr (wLt a) (wLt b) = (b : ℂ) - a := by
  simp [wLt, angleBr_eq]

lemma angleBr_wLt_ne {a b : ℕ} (h : a ≠ b) : angleBr (wLt a) (wLt b) ≠ 0 := by
  rw [angleBr_wLt, sub_ne_zero]; exact_mod_cast h.symm

/-- The sparse square spinors of the witnesses: `v s` on the support `S`, zero elsewhere. -/
def wL (S : Finset ℕ) (v : ℕ → Fin 2 → ℂ) : ℕ → Fin 2 → ℂ := fun t => if t ∈ S then v t else 0

/-- **The solved witness kinematics.** -/
lemma solveL_w (m : ℕ) {S : Finset ℕ} (hS : S ⊆ Ico 2 (m + 3)) (v : ℕ → Fin 2 → ℂ) (t : ℕ) :
    solveL m (wL S v) wLt t = if t = 0 then ∑ s ∈ S, ((s : ℂ) - 1) • v s
      else if t = 1 then -∑ s ∈ S, (s : ℂ) • v s else wL S v t := by
  have hsum : ∀ c : ℕ → ℂ, ∑ s ∈ Ico 2 (m + 3), c s • wL S v s = ∑ s ∈ S, c s • v s := fun c => by
    rw [← sum_subset hS (fun s _ hs => by simp [wL, hs])]
    exact sum_congr rfl fun s hs => by simp [wL, hs]
  unfold solveL
  split_ifs with h0 h1
  · rw [hsum]
    simp only [angleBr_wLt, Nat.cast_zero, Nat.cast_one, sub_zero, div_one]
    rw [← sum_neg_distrib]; exact sum_congr rfl fun s _ => by rw [← neg_smul]; congr 1; ring
  · rw [hsum]
    simp only [angleBr_wLt, Nat.cast_zero, Nat.cast_one]
    congr 1; exact sum_congr rfl fun s _ => by congr 1; ring
  · rfl

/-- The witness momenta. -/
def wMom (m : ℕ) (S : Finset ℕ) (v : ℕ → Fin 2 → ℂ) : ℕ → Fin 4 → ℂ :=
  fun t => nullMom (solveL m (wL S v) wLt t) (wLt t)

lemma nullMom_zero_left (lt : Fin 2 → ℂ) : nullMom 0 lt = 0 := by
  funext μ; fin_cases μ <;> simp [nullMom, momOf]

/-- **Channel momenta of the witnesses away from `0` and `1`** are the sums over the support. -/
lemma momRange_wMom {m : ℕ} {S : Finset ℕ} (hS : S ⊆ Ico 2 (m + 3)) (v : ℕ → Fin 2 → ℂ) {a b : ℕ}
    (ha : 2 ≤ a) :
    momRange (wMom m S v) a b = ∑ s ∈ S.filter (fun s => a ≤ s ∧ s ≤ b), nullMom (v s) (wLt s) := by
  unfold momRange
  rw [← sum_subset (s₁ := S.filter (fun s => a ≤ s ∧ s ≤ b)) (s₂ := Ico a (b + 1))
    (fun s hs => by simp at hs ⊢; omega)
    (fun s hs hs' => by
      simp only [mem_filter, not_and, mem_Ico] at hs hs'
      have hnS : s ∉ S := fun h => hs' h hs.1 (by omega)
      simp [wMom, solveL_w m hS, show s ≠ 0 by omega, show s ≠ 1 by omega, wL, hnS, nullMom_zero_left])]
  refine sum_congr rfl fun s hs => ?_
  simp only [mem_filter] at hs
  simp [wMom, solveL_w m hS, show s ≠ 0 by omega, show s ≠ 1 by omega, wL, hs.1]

/-- The witness kinematics conserve momentum. -/
lemma momRange_wMom_total (m : ℕ) (S : Finset ℕ) (v : ℕ → Fin 2 → ℂ) : momRange (wMom m S v) 0 (m + 2) = 0 :=
  momRange_solveL m (wL S v) wLt (angleBr_wLt_ne (by decide))

/-- The Mandelstam invariant of two witness momenta. -/
lemma mdot_two_null (a b : ℕ) (x y : Fin 2 → ℂ) :
    mdot (nullMom x (wLt a) + nullMom y (wLt b)) (nullMom x (wLt a) + nullMom y (wLt b)) =
      ((b : ℂ) - a) * squareBr x y := by
  rw [mdot_add_left, mdot_add_right, mdot_add_right, mdot_nullMom_self, mdot_nullMom_self,
    mdot_nullMom_two, mdot_nullMom_two, angleBr_wLt, angleBr_wLt]
  have : squareBr y x = -squareBr x y := by simp [squareBr, Fin.sum_univ_two]; ring
  rw [this]; ring

/-- The unit square spinors used by the witnesses. -/
def e0 : Fin 2 → ℂ := ![1, 0]
/-- The unit square spinors used by the witnesses. -/
def e1 : Fin 2 → ℂ := ![0, 1]

lemma squareBr_e0_e1 : squareBr e0 e1 ≠ 0 := by
  simp [squareBr, e0, e1, Fin.sum_univ_two, epsU]

/-- **Two-leg witness for a channel away from `0` and `1`**: for `2 ≤ a < b ≤ m + 2`, the support `{a, b}` makes
`P_{a..b}² = (b − a) [e₀ e₁] ≠ 0`. -/
theorem wit_channel {m a b : ℕ} (ha : 2 ≤ a) (hab : a < b) (hb : b ≤ m + 2) :
    mdot (momRange (wMom m {a, b} (fun t => if t = a then e0 else e1)) a b)
      (momRange (wMom m {a, b} (fun t => if t = a then e0 else e1)) a b) ≠ 0 := by
  have hS : ({a, b} : Finset ℕ) ⊆ Ico 2 (m + 3) := by
    intro s hs; simp at hs ⊢; omega
  rw [momRange_wMom hS _ ha]
  have hf : ({a, b} : Finset ℕ).filter (fun s => a ≤ s ∧ s ≤ b) = {a, b} := by
    ext s; simp; omega
  rw [hf, sum_pair hab.ne]
  simp only [ite_true, hab.ne', ite_false]
  rw [mdot_two_null]
  refine mul_ne_zero ?_ squareBr_e0_e1
  rw [sub_ne_zero]; exact_mod_cast hab.ne'

/-- `|1]` of the witness kinematics. -/
lemma wMom_one (m : ℕ) {S : Finset ℕ} (hS : S ⊆ Ico 2 (m + 3)) (v : ℕ → Fin 2 → ℂ) :
    wMom m S v 1 = nullMom (-∑ s ∈ S, (s : ℂ) • v s) (wLt 1) := by
  simp [wMom, solveL_w m hS]

/-- A channel starting at `1` splits off the momentum of gluon `1`. -/
lemma momRange_one (p : ℕ → Fin 4 → ℂ) {d : ℕ} (hd : 2 ≤ d) : momRange p 1 d = p 1 + momRange p 2 d := by
  rw [momRange_split (p := p) (le_refl 1) (by omega)]
  congr 1
  simp [momRange]

/-- A channel starting at `0` is minus its complement, by momentum conservation. -/
lemma momRange_zero_eq_neg (p : ℕ → Fin 4 → ℂ) {b N : ℕ} (hb : b < N) (h : momRange p 0 N = 0) :
    momRange p 0 b = -momRange p (b + 1) N := by
  rw [momRange_split (p := p) (Nat.zero_le b) hb] at h
  exact eq_neg_of_add_eq_zero_left h

lemma squareBr_e0_e1_eq : squareBr e0 e1 = -1 := by simp [squareBr_eq, e0, e1]

/-- **Witness for a channel starting at `0`** (`1 ≤ b ≤ m`): its complement `{b + 1, …, m + 2}` has two legs of
the support. -/
theorem wit_channel_zero {m b : ℕ} (hb1 : 1 ≤ b) (hb : b ≤ m) :
    mdot (momRange (wMom m {b + 1, m + 2} (fun t => if t = b + 1 then e0 else e1)) 0 b)
      (momRange (wMom m {b + 1, m + 2} (fun t => if t = b + 1 then e0 else e1)) 0 b) ≠ 0 := by
  rw [momRange_zero_eq_neg _ (by omega : b < m + 2) (momRange_wMom_total m _ _), mdot_neg_left, mdot_neg_right,
    neg_neg]
  exact wit_channel (by omega) (by omega) le_rfl

/-- The support `{2, m + 2}` with `|2] = e₀`, `|m + 2] = e₁`. -/
def vA : ℕ → Fin 2 → ℂ := fun t => if t = 2 then e0 else e1

lemma supp_A (m : ℕ) : ({2, m + 2} : Finset ℕ) ⊆ Ico 2 (m + 3) := by intro s hs; simp at hs ⊢; omega

lemma momRange_A {m d : ℕ} (hd : 2 ≤ d) (hdm : d ≤ m + 1) :
    momRange (wMom m {2, m + 2} vA) 1 d = nullMom (-(2 • e0 + ((m : ℂ) + 2) • e1)) (wLt 1) +
      nullMom e0 (wLt 2) := by
  rw [momRange_one _ hd, momRange_wMom (supp_A m) _ le_rfl, wMom_one m (supp_A m)]
  have hf : ({2, m + 2} : Finset ℕ).filter (fun s => 2 ≤ s ∧ s ≤ d) = {2} := by ext s; simp; omega
  have hm : m ≠ 0 := by omega
  rw [hf, sum_singleton, sum_pair (by omega)]
  simp only [vA, ite_true, show m + 2 ≠ 2 by omega, ite_false]
  congr 2
  ext i; fin_cases i <;> simp [e0, e1]

/-- **Witness for the propagators `P_{1..d}²`** (`2 ≤ d ≤ m + 1`): `(m + 2) [e₀ e₁]`-proportional. -/
theorem wit_P0 {m d : ℕ} (hd : 2 ≤ d) (hdm : d ≤ m + 1) :
    mdot (momRange (wMom m {2, m + 2} vA) 1 d) (momRange (wMom m {2, m + 2} vA) 1 d) ≠ 0 := by
  rw [momRange_A hd hdm, mdot_two_null]
  simp [squareBr_eq, e0, e1]
  refine ⟨by norm_num, fun h => ?_⟩
  have h' := congrArg Complex.re h; norm_num at h'; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]

/-- **Witness for `P_{1..b} · r ≠ 0`**, `r = |1]⟨0|` (`2 ≤ b ≤ m + 1`). -/
theorem wit_one {m b : ℕ} (hb : 2 ≤ b) (hbm : b ≤ m + 1) :
    mdot (momRange (wMom m {2, m + 2} vA) 1 b)
      (nullMom (solveL m (wL {2, m + 2} vA) wLt 1) (wLt 0)) ≠ 0 := by
  rw [momRange_A hb hbm, solveL_w m (supp_A m)]
  simp only [one_ne_zero, ite_false, ite_true]
  rw [sum_pair (by omega)]
  simp only [mdot_add_left, mdot_nullMom_two, angleBr_wLt, vA, ite_true, show m + 2 ≠ 2 by omega, ite_false]
  simp [squareBr_eq, e0, e1]
  ring_nf
  intro h; have h' := congrArg Complex.re h; norm_num at h'; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]

/-- The support `{2, d', m + 2}` with `|d'] = e₁` and `e₀` at the other two legs. -/
def vB (d' : ℕ) : ℕ → Fin 2 → ℂ := fun t => if t = d' then e1 else e0

lemma supp_B {m d' : ℕ} (h3 : 3 ≤ d') (hd' : d' ≤ m + 1) : ({2, d', m + 2} : Finset ℕ) ⊆ Ico 2 (m + 3) := by
  intro s hs; simp at hs ⊢; omega

lemma l1_B {m d' : ℕ} (h3 : 3 ≤ d') (hd' : d' ≤ m + 1) :
    solveL m (wL {2, d', m + 2} (vB d')) wLt 1 = ![-((m : ℂ) + 4), -(d' : ℂ)] := by
  rw [solveL_w m (supp_B h3 hd')]
  simp only [one_ne_zero, ite_false, ite_true]
  rw [sum_insert (by simp; omega), sum_pair (by omega)]
  simp only [vB, show (2 : ℕ) ≠ d' by omega, ite_false, ite_true, show m + 2 ≠ d' by omega]
  ext i; fin_cases i <;> simp [e0, e1] <;> push_cast <;> ring

lemma momRange_B {m d d' : ℕ} (hd : 2 ≤ d) (hdd : d < d') (hd' : d' ≤ m + 1) (b : ℕ) (hb : 2 ≤ b)
    (hbd : b < d' → b = d) (hbd' : d' ≤ b → b = d') :
    momRange (wMom m {2, d', m + 2} (vB d')) 1 b = nullMom ![-((m : ℂ) + 4), -(d' : ℂ)] (wLt 1) +
      (nullMom e0 (wLt 2) + if d' ≤ b then nullMom e1 (wLt d') else 0) := by
  have h3 : 3 ≤ d' := by omega
  rw [momRange_one _ hb, momRange_wMom (supp_B h3 hd') _ le_rfl]
  have : wMom m {2, d', m + 2} (vB d') 1 = nullMom ![-((m : ℂ) + 4), -(d' : ℂ)] (wLt 1) := by
    rw [wMom, l1_B h3 hd']
  rw [this]
  congr 1
  by_cases hb' : d' ≤ b
  · have hf : ({2, d', m + 2} : Finset ℕ).filter (fun s => 2 ≤ s ∧ s ≤ b) = {2, d'} := by
      ext s; simp; omega
    rw [hf, sum_pair (by omega), if_pos hb']
    simp [vB, show (2 : ℕ) ≠ d' by omega]
  · have hf : ({2, d', m + 2} : Finset ℕ).filter (fun s => 2 ≤ s ∧ s ≤ b) = {2} := by
      ext s; simp; omega
    rw [hf, sum_singleton, if_neg hb', add_zero]
    simp [vB, show (2 : ℕ) ≠ d' by omega]

/-- **Witness for distinct poles**: for `2 ≤ d < d' ≤ m + 1`, the cross-multiplied difference of the poles
`z_d = P_d²/(2 P_d · r)` is `d' (m + 2) (d' − 2)/2 ≠ 0` at the support `{2, d', m + 2}`. -/
theorem wit_inj {m d d' : ℕ} (hd : 2 ≤ d) (hdd : d < d') (hd' : d' ≤ m + 1) :
    let p := wMom m {2, d', m + 2} (vB d')
    let r := nullMom (solveL m (wL {2, d', m + 2} (vB d')) wLt 1) (wLt 0)
    mdot (momRange p 1 d) (momRange p 1 d) * mdot (momRange p 1 d') r -
      mdot (momRange p 1 d') (momRange p 1 d') * mdot (momRange p 1 d) r ≠ 0 := by
  intro p r
  have h3 : 3 ≤ d' := by omega
  have e1' : momRange p 1 d = _ := momRange_B hd hdd hd' d hd (fun _ => rfl) (fun h => absurd h (by omega))
  have e2' : momRange p 1 d' = _ := momRange_B hd hdd hd' d' (by omega) (fun h => absurd h (by omega)) (fun _ => rfl)
  have er : r = nullMom ![-((m : ℂ) + 4), -(d' : ℂ)] (wLt 0) := by simp only [r, l1_B h3 hd']
  rw [e1', e2', er, if_neg (by omega), if_pos le_rfl, add_zero]
  simp only [mdot_add_left, mdot_add_right, mdot_nullMom_two, angleBr_wLt, squareBr_eq]
  simp [e0, e1]
  ring_nf
  have hd'0 : (d' : ℂ) ≠ 0 := by exact_mod_cast (by omega : d' ≠ 0)
  have hm2 : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
  have hd'2 : (d' : ℂ) - 2 ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (by omega : d' ≠ 2)
  have := mul_ne_zero (mul_ne_zero hd'0 hm2) hd'2
  intro h
  apply this
  linear_combination 2 * h

/-- The two-leg support `{j, k}` with `|j] = e₀`, `|k] = e₁`. -/
def vC (j : ℕ) : ℕ → Fin 2 → ℂ := fun t => if t = j then e0 else e1

lemma l1_C {m j k : ℕ} (hj : 2 ≤ j) (hk : 2 ≤ k) (hjk : j ≠ k) (hjm : j ≤ m + 2) (hkm : k ≤ m + 2) :
    solveL m (wL {j, k} (vC j)) wLt 1 = ![-(j : ℂ), -(k : ℂ)] := by
  rw [solveL_w m (by intro s hs; simp at hs ⊢; omega)]
  simp only [one_ne_zero, ite_false, ite_true]
  rw [sum_pair hjk]
  simp only [vC, ite_true, hjk.symm, ite_false]
  ext i; fin_cases i <;> simp [e0, e1]

lemma l0_C {m j k : ℕ} (hj : 2 ≤ j) (hk : 2 ≤ k) (hjk : j ≠ k) (hjm : j ≤ m + 2) (hkm : k ≤ m + 2) :
    solveL m (wL {j, k} (vC j)) wLt 0 = ![(j : ℂ) - 1, (k : ℂ) - 1] := by
  rw [solveL_w m (by intro s hs; simp at hs ⊢; omega)]
  simp only [ite_true]
  rw [sum_pair hjk]
  simp only [vC, ite_true, hjk.symm, ite_false]
  ext i; fin_cases i <;> simp [e0, e1]

lemma lj_C {m j k : ℕ} (hj : 2 ≤ j) (hk : 2 ≤ k) (hjk : j ≠ k) (hjm : j ≤ m + 2) (hkm : k ≤ m + 2) :
    solveL m (wL {j, k} (vC j)) wLt j = e0 := by
  rw [solveL_w m (by intro s hs; simp at hs ⊢; omega)]
  simp [show j ≠ 0 by omega, show j ≠ 1 by omega, wL, vC]

/-- **Witness for `[1 j] ≠ 0`** (`2 ≤ j, k ≤ m + 2`, `j ≠ k`): `[1 j] = k`. -/
theorem wit_sq_one {m j k : ℕ} (hj : 2 ≤ j) (hk : 2 ≤ k) (hjk : j ≠ k) (hjm : j ≤ m + 2) (hkm : k ≤ m + 2) :
    squareBr (solveL m (wL {j, k} (vC j)) wLt 1) (solveL m (wL {j, k} (vC j)) wLt j) ≠ 0 := by
  rw [l1_C hj hk hjk hjm hkm, lj_C hj hk hjk hjm hkm, squareBr_eq]
  simp [e0, e1]; omega

/-- **Witness for `[1 0] ≠ 0`** (`2 ≤ j, k ≤ m + 2`, `j ≠ k`): `[1 0] = k − j`. -/
theorem wit_sq_one_zero {m j k : ℕ} (hj : 2 ≤ j) (hk : 2 ≤ k) (hjk : j ≠ k) (hjm : j ≤ m + 2)
    (hkm : k ≤ m + 2) :
    squareBr (solveL m (wL {j, k} (vC j)) wLt 1) (solveL m (wL {j, k} (vC j)) wLt 0) ≠ 0 := by
  rw [l1_C hj hk hjk hjm hkm, l0_C hj hk hjk hjm hkm, squareBr_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring_nf
  rw [sub_ne_zero]; exact_mod_cast hjk.symm

/-- **Witness for the reference brackets** with `|q] = e₁`: `[e₁ 1] = j` and `[e₁ j] = 1`. -/
theorem wit_sq_ref {m j k : ℕ} (hj : 2 ≤ j) (hk : 2 ≤ k) (hjk : j ≠ k) (hjm : j ≤ m + 2) (hkm : k ≤ m + 2) :
    squareBr e1 (solveL m (wL {j, k} (vC j)) wLt 1) ≠ 0 ∧
      squareBr e1 (solveL m (wL {j, k} (vC j)) wLt j) ≠ 0 := by
  rw [l1_C hj hk hjk hjm hkm, lj_C hj hk hjk hjm hkm, squareBr_eq, squareBr_eq]
  simp [e0, e1]; omega

/-- The angle reference bracket `⟨e₁ t⟩ = −1` of the witnesses. -/
lemma angleBr_e1_wLt (t : ℕ) : angleBr e1 (wLt t) = -1 := by simp [angleBr_eq, e1, wLt]

/-! ### The pole spinors -/

/-- The sandwich `⟨u|p|ξ]` of a momentum between an angle and a square spinor: `⟨u|λ̃⟩[ξ λ]`-linear, with
`sandwich u (nullMom λ λ̃) ξ = −[ξ λ] ⟨λ̃ u⟩`. -/
def sandwich (u : Fin 2 → ℂ) (p : Fin 4 → ℂ) (ξ : Fin 2 → ℂ) : ℂ :=
  ∑ a, ∑ b, ![ξ 1, -ξ 0] a * momBispinor p a b * ![u 1, -u 0] b

lemma sandwich_nullMom (u x lt ξ : Fin 2 → ℂ) :
    sandwich u (nullMom x lt) ξ = -(squareBr ξ x * angleBr lt u) := by
  simp only [sandwich, momBispinor_nullMom, Fin.sum_univ_two, squareBr_eq, angleBr_eq]
  simp [vecMulVec_apply]; ring

lemma sandwich_add (u ξ : Fin 2 → ℂ) (p q : Fin 4 → ℂ) :
    sandwich u (p + q) ξ = sandwich u p ξ + sandwich u q ξ := by
  simp only [sandwich, momBispinor, Fin.sum_univ_two]; simp; ring

lemma sandwich_smul (u ξ : Fin 2 → ℂ) (c : ℂ) (p : Fin 4 → ℂ) :
    sandwich u (c • p) ξ = c * sandwich u p ξ := by
  simp only [sandwich, momBispinor, Fin.sum_univ_two]; simp; ring

lemma sandwich_sub (u ξ : Fin 2 → ℂ) (p q : Fin 4 → ℂ) :
    sandwich u (p - q) ξ = sandwich u p ξ - sandwich u q ξ := by
  simp only [sandwich, momBispinor, Fin.sum_univ_two]; simp; ring

/-- The channel momentum `P_{1..d}` of a kinematics. -/
def chanP (l lt : ℕ → Fin 2 → ℂ) (d : ℕ) : Fin 4 → ℂ := momRange (fun t => nullMom (l t) (lt t)) 1 d

/-- The shift vector `r = |1]⟨0|` of the `[0, 1⟩` shift. -/
def rvec (l lt : ℕ → Fin 2 → ℂ) : Fin 4 → ℂ := nullMom (l 1) (lt 0)

/-- The channel momentum at its pole, times `2 P · r`: `2 (P·r) P − P² r`. -/
def poleMomC (l lt : ℕ → Fin 2 → ℂ) (d : ℕ) : Fin 4 → ℂ :=
  (2 * mdot (chanP l lt d) (rvec l lt)) • chanP l lt d - mdot (chanP l lt d) (chanP l lt d) • rvec l lt

/-- The shifted `⟨1̂|` at the pole of the channel `[1, d]`, times `2 P · r`. -/
def hatOneC (l lt : ℕ → Fin 2 → ℂ) (d : ℕ) : Fin 2 → ℂ :=
  (2 * mdot (chanP l lt d) (rvec l lt)) • lt 1 - mdot (chanP l lt d) (chanP l lt d) • lt 0

/-- The three-leg support `{2, 3, M + 2}` with `|3] = e₁` and `e₀` at the other two legs. -/
def vD : ℕ → Fin 2 → ℂ := fun t => if t = 3 then e1 else e0

lemma supp_D {M : ℕ} (hM : 2 ≤ M) : ({2, 3, M + 2} : Finset ℕ) ⊆ Ico 2 (M + 3) := by
  intro s hs; simp at hs ⊢; omega

lemma l1_D {M : ℕ} (hM : 2 ≤ M) : solveL M (wL {2, 3, M + 2} vD) wLt 1 = ![-((M : ℂ) + 4), -3] := by
  rw [solveL_w M (supp_D hM)]
  simp only [one_ne_zero, ite_false, ite_true]
  rw [sum_insert (by simp; omega), sum_pair (by omega)]
  simp only [vD, show (2 : ℕ) ≠ 3 by omega, ite_false, ite_true, show M + 2 ≠ 3 by omega]
  ext i; fin_cases i <;> simp [e0, e1] <;> ring

lemma chanP_D {M d : ℕ} (hM : 2 ≤ M) (hd : 3 ≤ d) (hdM : d ≤ M + 1) :
    chanP (solveL M (wL {2, 3, M + 2} vD) wLt) wLt d =
      nullMom ![-((M : ℂ) + 4), -3] (wLt 1) + (nullMom e0 (wLt 2) + nullMom e1 (wLt 3)) := by
  have := momRange_wMom (m := M) (supp_D hM) vD (a := 2) (b := d) le_rfl
  unfold chanP
  rw [momRange_one _ (by omega)]
  rw [show (fun t => nullMom (solveL M (wL {2, 3, M + 2} vD) wLt t) (wLt t)) = wMom M {2, 3, M + 2} vD from rfl]
  rw [this, l1_D hM]
  have hf : ({2, 3, M + 2} : Finset ℕ).filter (fun s => 2 ≤ s ∧ s ≤ d) = {2, 3} := by ext s; simp; omega
  rw [hf, sum_pair (by omega)]
  simp [vD]

lemma rvec_D {M : ℕ} (hM : 2 ≤ M) :
    rvec (solveL M (wL {2, 3, M + 2} vD) wLt) wLt = nullMom ![-((M : ℂ) + 4), -3] (wLt 0) := by
  rw [rvec, l1_D hM]

/-- **The pole sandwiches at the support `{2, 3, M + 2}`**: `⟨u| 2(P·r) P̂ |1] = −3 (M + 2) ((M + 4) ⟨3u⟩ − 3 ⟨2u⟩)`. -/
lemma sandwich_poleMomC_D {M d : ℕ} (hM : 2 ≤ M) (hd : 3 ≤ d) (hdM : d ≤ M + 1) (u : Fin 2 → ℂ) :
    sandwich u (poleMomC (solveL M (wL {2, 3, M + 2} vD) wLt) wLt d)
      (solveL M (wL {2, 3, M + 2} vD) wLt 1) =
      -3 * ((M : ℂ) + 2) * (((M : ℂ) + 4) * angleBr (wLt 3) u - 3 * angleBr (wLt 2) u) := by
  unfold poleMomC
  rw [chanP_D hM hd hdM, rvec_D hM, l1_D hM]
  simp only [sandwich_sub, sandwich_smul, sandwich_add, sandwich_nullMom, mdot_add_left, mdot_add_right,
    mdot_nullMom_two, angleBr_wLt, squareBr_eq]
  simp [e0, e1, angleBr_eq, wLt]
  ring

lemma natCast_add_two_ne (M : ℕ) : (M : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : M + 2 ≠ 0)

/-- **Witness for `⟨0|P̂|1] ≠ 0`** at the pole of `[1, d]`, `3 ≤ d ≤ M + 1`: `9 (M + 2)²`. -/
theorem wit_pole_zero {M d : ℕ} (hM : 2 ≤ M) (hd : 3 ≤ d) (hdM : d ≤ M + 1) :
    sandwich (wLt 0) (poleMomC (solveL M (wL {2, 3, M + 2} vD) wLt) wLt d)
      (solveL M (wL {2, 3, M + 2} vD) wLt 1) ≠ 0 := by
  rw [sandwich_poleMomC_D hM hd hdM, angleBr_wLt, angleBr_wLt]
  have h := natCast_add_two_ne M
  have : -3 * ((M : ℂ) + 2) * (((M : ℂ) + 4) * (((0 : ℕ) : ℂ) - ((3 : ℕ) : ℂ)) - 3 * (((0 : ℕ) : ℂ) - ((2 : ℕ) : ℂ))) =
      9 * ((M : ℂ) + 2) ^ 2 := by push_cast; ring
  rw [this]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 h)

/-- **Witness for `⟨s|P̂|1] ≠ 0`** at the pole of `[1, d]`, `2 ≤ s ≤ M + 1`: `−3 (M + 2) ((M + 1) s − 3 (M + 2))`. -/
theorem wit_pole_leg {M d s : ℕ} (hM : 2 ≤ M) (hd : 3 ≤ d) (hdM : d ≤ M + 1) (hs : 2 ≤ s) (hsM : s ≤ M + 1) :
    sandwich (wLt s) (poleMomC (solveL M (wL {2, 3, M + 2} vD) wLt) wLt d)
      (solveL M (wL {2, 3, M + 2} vD) wLt 1) ≠ 0 := by
  rw [sandwich_poleMomC_D hM hd hdM, angleBr_wLt, angleBr_wLt]
  have hne : (M + 1) * s ≠ 3 * (M + 2) := by
    rcases Nat.lt_or_ge s 4 with h4 | h4
    · interval_cases s <;> omega
    · nlinarith
  have hc : ((M : ℂ) + 1) * (s : ℂ) - 3 * ((M : ℂ) + 2) ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast hne
  have : -3 * ((M : ℂ) + 2) * (((M : ℂ) + 4) * ((s : ℂ) - ((3 : ℕ) : ℂ)) - 3 * ((s : ℂ) - ((2 : ℕ) : ℂ))) =
      -3 * ((M : ℂ) + 2) * (((M : ℂ) + 1) * (s : ℂ) - 3 * ((M : ℂ) + 2)) := by push_cast; ring
  rw [this]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (natCast_add_two_ne M)) hc

lemma hatOneC_D {M d : ℕ} (hM : 2 ≤ M) (hd : 3 ≤ d) (hdM : d ≤ M + 1) :
    hatOneC (solveL M (wL {2, 3, M + 2} vD) wLt) wLt d = ![(M : ℂ) + 2, 3 * ((M : ℂ) + 2)] := by
  unfold hatOneC
  rw [chanP_D hM hd hdM, rvec_D hM]
  simp only [mdot_add_left, mdot_add_right, mdot_nullMom_two, angleBr_wLt, squareBr_eq]
  ext i; fin_cases i <;> simp [e0, e1, wLt] <;> ring

/-- **Witness for `⟨1̂|P̂|1] ≠ 0`** at the pole of `[1, d]`: `9 (M + 2)³`. -/
theorem wit_pole_hat {M d : ℕ} (hM : 2 ≤ M) (hd : 3 ≤ d) (hdM : d ≤ M + 1) :
    sandwich (hatOneC (solveL M (wL {2, 3, M + 2} vD) wLt) wLt d)
      (poleMomC (solveL M (wL {2, 3, M + 2} vD) wLt) wLt d) (solveL M (wL {2, 3, M + 2} vD) wLt 1) ≠ 0 := by
  rw [sandwich_poleMomC_D hM hd hdM, hatOneC_D hM hd hdM]
  simp only [angleBr_eq, wLt]
  have h := natCast_add_two_ne M
  have : -3 * ((M : ℂ) + 2) * (((M : ℂ) + 4) * (![1, ((3 : ℕ) : ℂ)] 0 * ![(M : ℂ) + 2, 3 * ((M : ℂ) + 2)] 1 -
      ![1, ((3 : ℕ) : ℂ)] 1 * ![(M : ℂ) + 2, 3 * ((M : ℂ) + 2)] 0) -
      3 * (![1, ((2 : ℕ) : ℂ)] 0 * ![(M : ℂ) + 2, 3 * ((M : ℂ) + 2)] 1 -
        ![1, ((2 : ℕ) : ℂ)] 1 * ![(M : ℂ) + 2, 3 * ((M : ℂ) + 2)] 0)) = 9 * ((M : ℂ) + 2) ^ 2 := by
    simp; push_cast; ring
  rw [this]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 h)

lemma hatOneC_A {M d : ℕ} (hd : 2 ≤ d) (hdM : d ≤ M + 1) :
    hatOneC (solveL M (wL {2, M + 2} vA) wLt) wLt d = ![-((M : ℂ) + 2), -2 * ((M : ℂ) + 2)] := by
  unfold hatOneC chanP rvec
  rw [show (fun t => nullMom (solveL M (wL {2, M + 2} vA) wLt t) (wLt t)) = wMom M {2, M + 2} vA from rfl,
    momRange_A hd hdM]
  have hl1 : solveL M (wL {2, M + 2} vA) wLt 1 = -(2 • e0 + ((M : ℂ) + 2) • e1) := by
    have := wMom_one M (supp_A M) vA
    rw [solveL_w M (supp_A M)]
    simp only [one_ne_zero, ite_false, ite_true]
    rw [sum_pair (by omega)]
    simp only [vA, ite_true, show M + 2 ≠ 2 by omega, ite_false]
    ext i; fin_cases i <;> simp [e0, e1] <;> ring
  rw [hl1]
  simp only [mdot_add_left, mdot_add_right, mdot_nullMom_two, angleBr_wLt, squareBr_eq]
  ext i; fin_cases i <;> simp [e0, e1, wLt] <;> ring

/-- **Witness for `⟨j 1̂⟩ ≠ 0`** at the pole of `[1, d]` (`2 ≤ j ≤ d ≤ M + 1`, `3 ≤ d`): the support `{2, 3, M + 2}`
for `j ≠ 3` (value `(M + 2)(3 − j)`) and `{2, M + 2}` for `j = 3` (value `M + 2`). -/
theorem wit_hat_leg {M d j : ℕ} (hM : 2 ≤ M) (hd : 3 ≤ d) (hdM : d ≤ M + 1) (hj : 2 ≤ j) (hjd : j ≤ d) :
    ∃ (S : Finset ℕ) (v : ℕ → Fin 2 → ℂ), S ⊆ Ico 2 (M + 3) ∧
      angleBr (wLt j) (hatOneC (solveL M (wL S v) wLt) wLt d) ≠ 0 := by
  have h := natCast_add_two_ne M
  by_cases hj3 : j = 3
  · subst hj3
    refine ⟨{2, M + 2}, vA, supp_A M, ?_⟩
    rw [hatOneC_A (by omega) hdM]
    simp [angleBr_eq, wLt]
    intro h'; apply h; linear_combination h'
  · refine ⟨{2, 3, M + 2}, vD, supp_D hM, ?_⟩
    rw [hatOneC_D hM hd hdM]
    simp only [angleBr_eq, wLt]
    simp
    have hj' : (3 : ℂ) - j ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast (Ne.symm hj3)
    intro h'; apply mul_ne_zero h hj'; linear_combination h'

end Lightlike.SpinorHelicity
