import Lightlike.RandomGeometry.PlanarMaps.CvsMap

/-!
# The labels of the closure are distances

In the closure of a closed labelled contour (`Closure.Data.closure`), give the dart arriving at a
corner of label `l` the label `l - L 0 + 1`, and the dart arriving at the successor of that corner the
label `l - L 0` (`Closure.Data.lab`). These labels are a **distance labelling** from the extra vertex
(`IsDistLabel`): constant around each vertex, changing by at most `1` along each edge, zero exactly at
the extra vertex, and decreasing by one along some edge at every other vertex
(`Closure.Data.isDistLabel`).

A distance labelling is unique (`IsDistLabel.unique`), so an isomorphism of rooted pointed maps carries
the labels of one closure to the labels of the other (`IsDistLabel.comp`).

Along the way: the darts arriving at the same vertex of the closure are exactly the darts of one cycle
of its vertex permutation (`Closure.Data.sameCycle_of_hv`), because the closure has exactly `n + 2`
vertices (`Closure.Data.numCycles_σc_eq`).
-/

namespace Lightlike.RandomGeometry.PlanarMap

open Equiv

section DistLabel

variable {X : Type*} [Fintype X]

/-- **A distance labelling** of the darts of a map `(σ, α)` from the vertex of `p`: constant around each
vertex, changing by at most `1` along each edge, nonnegative, zero exactly at the vertex of `p`, and at
every other vertex decreasing by one along some edge. -/
structure IsDistLabel (σ α : Perm X) (p : X) (lab : X → ℤ) : Prop where
  inv : ∀ x, lab (σ x) = lab x
  edge : ∀ x, lab x ≤ lab (α x) + 1
  nonneg : ∀ x, 0 ≤ lab x
  zero : ∀ x, lab x = 0 ↔ σ.SameCycle x p
  desc : ∀ x, 0 < lab x → ∃ y, σ.SameCycle x y ∧ lab (α y) = lab x - 1

variable {σ α : Perm X} {p : X} {lab mu : X → ℤ}

lemma IsDistLabel.sameCycle (h : IsDistLabel σ α p lab) {x y : X} (hxy : σ.SameCycle x y) :
    lab x = lab y := by
  obtain ⟨m, rfl⟩ := sameCycle_iff_nat.1 hxy
  clear hxy
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', Perm.mul_apply, h.inv]; exact ih

lemma IsDistLabel.le (hl : IsDistLabel σ α p lab) (hm : IsDistLabel σ α p mu) (x : X) :
    mu x ≤ lab x := by
  have key : ∀ k : ℕ, ∀ x, lab x = k → mu x ≤ k := by
    intro k
    induction k with
    | zero =>
      intro x hx
      have := (hm.zero x).2 ((hl.zero x).1 (by simpa using hx))
      rw [this]; simp
    | succ k ih =>
      intro x hx
      obtain ⟨y, hxy, hy⟩ := hl.desc x (by rw [hx]; positivity)
      have h1 := ih (α y) (by rw [hy, hx]; push_cast; ring)
      have h2 := hm.edge y
      rw [hm.sameCycle hxy]; push_cast; linarith
  have := key (lab x).toNat x (by rw [Int.toNat_of_nonneg (hl.nonneg x)])
  rwa [Int.toNat_of_nonneg (hl.nonneg x)] at this

/-- **A distance labelling is unique.** -/
theorem IsDistLabel.unique (hl : IsDistLabel σ α p lab) (hm : IsDistLabel σ α p mu) : lab = mu :=
  funext fun x => le_antisymm (hm.le hl x) (hl.le hm x)

omit [Fintype X] in
/-- A distance labelling of a relabelled map gives a distance labelling of the map. -/
lemma IsDistLabel.comp (ρ : Perm X) {q : X} (h : IsDistLabel (ρ * σ * ρ⁻¹) (ρ * α * ρ⁻¹) q lab)
    (hq : (ρ * σ * ρ⁻¹).SameCycle q (ρ p)) : IsDistLabel σ α p (fun x => lab (ρ x)) where
  inv x := by simpa [Perm.mul_apply] using h.inv (ρ x)
  edge x := by simpa [Perm.mul_apply] using h.edge (ρ x)
  nonneg x := h.nonneg _
  zero x := by
    rw [h.zero]
    constructor
    · intro e
      have := e.trans hq
      rw [Perm.sameCycle_conj] at this
      simpa using this
    · intro e
      refine Perm.SameCycle.trans ?_ hq.symm
      rw [Perm.sameCycle_conj]
      simpa using e
  desc x hx := by
    obtain ⟨y, hxy, hy⟩ := h.desc (ρ x) hx
    refine ⟨ρ⁻¹ y, ?_, ?_⟩
    · rw [Perm.sameCycle_conj] at hxy
      simpa using hxy
    · simpa [Perm.mul_apply] using hy

/-- A distance labelling carried along a bijection of the darts. -/
lemma IsDistLabel.permCongr {Y : Type*} [Fintype Y] (e : X ≃ Y)
    (h : IsDistLabel σ α p lab) :
    IsDistLabel (e.permCongr σ) (e.permCongr α) (e p) (fun y => lab (e.symm y)) where
  inv y := by simpa using h.inv (e.symm y)
  edge y := by simpa using h.edge (e.symm y)
  nonneg y := h.nonneg _
  zero y := by
    rw [h.zero, ← sameCycle_permCongr e σ, Equiv.apply_symm_apply]
  desc y hy := by
    obtain ⟨x, hxy, hx⟩ := h.desc (e.symm y) hy
    refine ⟨e x, ?_, by simpa using hx⟩
    rw [← Equiv.apply_symm_apply e y, sameCycle_permCongr e σ]
    exact hxy

end DistLabel

namespace Closure

namespace Data

variable {n : ℕ} (D : Data n)

/-! ## The closure has exactly `n + 2` vertices -/

lemma hv_inv {p q : Fin (2 * n) × Bool} (h : D.σc.SameCycle p q) : D.hv p = D.hv q := by
  obtain ⟨m, rfl⟩ := sameCycle_iff_nat.1 h
  clear h
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', Perm.mul_apply, D.hv_σc, ih]

lemma hv_surjective : Function.Surjective D.hv := by
  rintro (q | ⟨⟩)
  · induction q using Quotient.ind with | _ d => ?_
    refine ⟨D.dart (d.val + 1) true, ?_⟩
    rw [hv_true, D.cv_mod, D.cv_succ d.isLt]
  · refine ⟨D.dart 0 false, ?_⟩
    rw [hv_false, Nat.zero_mod]
    simp [headv]

lemma card_V : Nat.card D.V = n + 2 := by
  have h2 : Nat.card D.V = numCycles (chordσ (chordPerm D.f D.hf)) + 1 := by
    rw [Nat.card_sum, numCycles, Nat.card_unique (α := Unit)]
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := D.hn; omega⟩
  have h3 : numCycles (chordσ (chordPerm D.f D.hf)) = n + 1 := by
    subst hm
    exact numCycles_chordσ m (chordPerm D.f D.hf) (fun x => Fin.ext (D.hf.2.2.1 x))
      (fun x h => (D.hf.2.1 x x.isLt).2 (congrArg Fin.val h)) (nonCrossing_chordPerm D.f D.hf)
  omega

/-- **The closure has exactly `n + 2` vertices.** -/
theorem numCycles_σc_eq : numCycles D.σc = n + 2 := by
  have h := D.isPlanar_closure.2
  have hφ := four_mul_numCycles D.closure.φ (fun x => (D.isQuadrangulation_closure x).1)
    (fun x => (D.isQuadrangulation_closure x).2.1) (fun x => (D.isQuadrangulation_closure x).2.2)
  rw [Fintype.card_fin] at hφ
  have hσ : numCycles D.closure.σ = numCycles D.σc := numCycles_permCongr _ _
  unfold PreMap.euler at h
  rw [hσ] at h
  have : (numCycles D.closure.φ : ℤ) = n := by omega
  push_cast at h
  omega

/-- **Darts arriving at the same vertex lie in one cycle of the vertex permutation.** -/
theorem sameCycle_of_hv {p q : Fin (2 * n) × Bool} (h : D.hv p = D.hv q) : D.σc.SameCycle p q := by
  classical
  let g : Quotient (Perm.SameCycle.setoid D.σc) → D.V :=
    Quotient.lift D.hv fun _ _ h => D.hv_inv h
  have hg : Function.Surjective g := by
    intro v
    obtain ⟨d, rfl⟩ := D.hv_surjective v
    exact ⟨Quotient.mk _ d, rfl⟩
  have hb := hg.bijective_of_nat_card_le (by
    rw [card_V, ← D.numCycles_σc_eq, numCycles])
  have : (Quotient.mk _ p : Quotient (Perm.SameCycle.setoid D.σc)) = Quotient.mk _ q :=
    hb.1 (by exact h)
  exact Quotient.exact this

/-! ## The labels -/

/-- **The label of a dart**: `L x - L 0 + 1` for the dart arriving at corner `x`, `L x - L 0` for the
dart leaving it. -/
def lab (p : Fin (2 * n) × Bool) : ℤ := if p.2 then D.L p.1.val - D.L 0 + 1 else D.L p.1.val - D.L 0

lemma L_mod {v : ℕ} (hv : v ≤ 2 * n) : D.L (v % (2 * n)) = D.L v := by
  rcases Nat.eq_or_lt_of_le hv with e | e
  · subst e; rw [Nat.mod_self, D.hend]
  · rw [Nat.mod_eq_of_lt e]

lemma lab_dart {v : ℕ} (hv : v ≤ 2 * n) (b : Bool) :
    D.lab (D.dart v b) = if b then D.L v - D.L 0 + 1 else D.L v - D.L 0 := by
  simp only [lab, dart, D.L_mod hv]

lemma tα_dart (v : ℕ) (b : Bool) : PreMap.tα (D.dart v b) = D.dart v (!b) := rfl

lemma lab_face (q : Fin (2 * n) × Bool) : D.lab (PreMap.tα (D.faceFun q)) = D.lab q := by
  obtain ⟨x, b⟩ := q
  cases b with
  | false =>
    have e : D.dart x.val false = (x, false) := D.dart_surj (x, false)
    rw [← e]
    have hx := x.isLt
    have st := D.step' hx
    rw [D.lab_dart hx.le]
    rcases lt_trichotomy (D.L (x.val + 1)) (D.L x.val) with h | h | h
    · rw [D.face_F_down hx h, tα_dart, D.lab_dart (D.f_lt hx).le, D.hfL x.val hx]
      simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      linarith
    · rw [D.face_F_flat hx h, tα_dart, D.lab_dart (by omega)]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, h]
    · obtain ⟨k1, k2, k3, -, -⟩ := D.key_up (z := x.val + 1) (by omega) (by omega)
        (by rw [Nat.add_sub_cancel]; linarith)
      simp only [Nat.add_sub_cancel] at k1 k2 k3
      rw [D.face_F_up hx h, tα_dart, D.lab_dart k2]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, k3]
  | true =>
    have hb := lin_bounds x.val x.isLt
    have e : D.dart (lin n x.val) true = (x, true) := D.dart_lin (x, true)
    rw [← e]
    set y := lin n x.val
    rw [D.lab_dart hb.2]
    have st := D.step' (x := y - 1) (by omega)
    rw [Nat.sub_add_cancel hb.1] at st
    by_cases h : D.L y < D.L (y - 1)
    · obtain ⟨k1, k2, k3, -⟩ := D.key_down hb.1 hb.2 (by linarith)
      rw [D.face_T_down hb.1 hb.2 h, tα_dart, D.lab_dart (by omega)]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [k3, k2]; ring
    · have hfl := D.hfL (y - 1) (by omega)
      rw [Nat.sub_add_cancel hb.1] at hfl
      rw [D.face_T_up hb.1 hb.2 (not_lt.1 h), tα_dart, D.lab_dart (D.f_lt (by omega)).le, hfl]
      simp

lemma lab_σc (p : Fin (2 * n) × Bool) : D.lab (D.σc p) = D.lab p := by
  have h := D.lab_face (D.σc p)
  have e : D.faceFun (D.σc p) = PreMap.tα p := by
    rw [← facePerm_apply, σc, Perm.mul_apply, perm_apply_inv_self]
  rw [e] at h
  have e2 : (PreMap.tα : Perm (Fin (2 * n) × Bool)) (PreMap.tα p) = p := by simp
  rw [e2] at h
  exact h.symm

lemma lab_nonneg (p : Fin (2 * n) × Bool) : 0 ≤ D.lab p := by
  have := D.hmin p.1.val p.1.isLt.le
  simp only [lab]; split_ifs <;> linarith

lemma lab_zero (p : Fin (2 * n) × Bool) : D.lab p = 0 ↔ D.σc.SameCycle p (D.dart 0 false) := by
  constructor
  · intro h
    apply D.sameCycle_of_hv
    obtain ⟨x, b⟩ := p
    cases b with
    | true => simp only [lab, ↓reduceIte] at h; have := D.hmin x.val x.isLt.le; linarith
    | false =>
      simp only [lab, Bool.false_eq_true, ↓reduceIte] at h
      rw [hv_false, Nat.zero_mod]
      simp [hv, headv, show D.L x.val ≤ D.L 0 by linarith]
  · intro h
    have hd : D.lab (D.dart 0 false) = 0 := by
      rw [D.lab_dart (Nat.zero_le _)]; simp
    rw [← hd]
    obtain ⟨m, rfl⟩ := sameCycle_iff_nat.1 h.symm
    clear h hd
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', Perm.mul_apply, D.lab_σc, ih]

lemma lab_desc (p : Fin (2 * n) × Bool) (hp : 0 < D.lab p) :
    ∃ q, D.σc.SameCycle p q ∧ D.lab (PreMap.tα q) = D.lab p - 1 := by
  obtain ⟨x, b⟩ := p
  cases b with
  | true => exact ⟨(x, true), Perm.SameCycle.refl _ _, by simp [lab]⟩
  | false =>
    simp only [lab, Bool.false_eq_true, ↓reduceIte] at hp
    have hx := x.isLt
    have hex : ∃ j, x.val < j ∧ j ≤ 2 * n ∧ D.L j = D.L x.val - 1 := by
      obtain ⟨j, h1, h2, h3⟩ := D.ivt_down x.val (2 * n) hx.le le_rfl (D.L x.val - 1) (by linarith)
        (by rw [D.hend]; linarith)
      refine ⟨j, ?_, h2, h3⟩
      rcases Nat.eq_or_lt_of_le h1 with e | e
      · subst e; linarith
      · exact e
    obtain ⟨s1, s2, s3, -⟩ := D.next_spec hex
    refine ⟨D.dart (D.next x.val (D.L x.val - 1)) true, ?_, ?_⟩
    · apply D.sameCycle_of_hv
      have e : D.dart x.val false = (x, false) := D.dart_surj (x, false)
      rw [← e, hv_false, hv_true, Nat.mod_eq_of_lt hx, D.headv_pos (by linarith), D.cv_mod]
    · rw [tα_dart, D.lab_dart s2, s3]
      simp only [lab, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      ring

/-- **The labels of the closure are a distance labelling from the extra vertex.** -/
theorem isDistLabel : IsDistLabel D.σc PreMap.tα (D.dart 0 false) D.lab where
  inv := D.lab_σc
  edge p := by
    obtain ⟨x, b⟩ := p
    cases b
    · simp [lab]; linarith
    · simp [lab]
  nonneg := D.lab_nonneg
  zero := D.lab_zero
  desc := D.lab_desc

/-- The labels on the darts of the closure. -/
def clab (d : Fin (2 * (2 * n))) : ℤ := D.lab ((PreMap.dartEquiv n).symm d)

/-- **The labels of the closure, on its darts, are a distance labelling from the extra vertex.** -/
theorem isDistLabel_closure :
    IsDistLabel D.closure.σ D.closure.α (PreMap.dartEquiv n (D.dart 0 false)) D.clab :=
  D.isDistLabel.permCongr (PreMap.dartEquiv n)

end Data

end Closure

end Lightlike.RandomGeometry.PlanarMap
