import Lightlike.RandomGeometry.PlanarMaps.CvsDist

/-!
# Opening a pointed planar quadrangulation

Let `Q` be a planar quadrangulation with `n` faces, labelled by the distances from the vertex of a dart
`p` (`Opening.Lab`, which exists by `Opening.exists_lab`). An arc is **downward** (`IsF`) when it ends
at the lower of its two vertices. Every face has exactly two downward arcs, in one of three patterns
(`face_cases`).

The **tree map** of `Q` has the downward arcs as darts: two downward arcs of one face form an edge
(`αT`), and the arcs leaving a vertex are taken in their order around that vertex (`ρ`, a first-return
permutation). It has at least `n + 1` vertex cycles (`card_ρ`), and it is connected (`conn_tree`).
By the Euler bound it then has exactly one face (`numCycles_succ`): this is the contour of the
Cori–Vauquelin–Schaeffer tree of `Q`. No Jordan curve argument is needed.
-/

namespace Lightlike.RandomGeometry.PlanarMap

open Equiv

namespace Opening

variable {n : ℕ}

/-- **A planar quadrangulation labelled by the distances from the vertex of `p`.** -/
structure Lab (Q : PreMap (2 * n)) (p : Fin (2 * (2 * n))) where
  /-- the label of the vertex of each dart -/
  lab : Fin (2 * (2 * n)) → ℤ
  /-- the labels are the distances from the vertex of `p` -/
  dist : IsDistLabel Q.σ Q.α p lab
  /-- the labels at the two ends of an edge differ by exactly `1` -/
  edge : ∀ x, lab (Q.α x) = lab x + 1 ∨ lab (Q.α x) = lab x - 1
  /-- `Q` is planar -/
  planar : Q.IsPlanar
  /-- `Q` is a quadrangulation -/
  quad : Q.IsQuadrangulation

/-- **Every pointed planar quadrangulation has its distance labels.** -/
theorem exists_lab (Q : PreMap (2 * n)) (hP : Q.IsPlanar) (hQ : Q.IsQuadrangulation)
    (p : Fin (2 * (2 * n))) : Nonempty (Lab Q p) := by
  have hc := Q.conn_of_isConnected hP.1
  have hd := exists_isDistLabel (p := p) Q.α_invol hc
  obtain ⟨col, hcp, hcol⟩ := PreMap.exists_bipartition Q hP hQ p
  exact ⟨⟨_, hd, hd.edge_eq Q.α_invol col hcp (fun x => (hcol x).1) (fun x => (hcol x).2), hP, hQ⟩⟩

namespace Lab

variable {Q : PreMap (2 * n)} {p : Fin (2 * (2 * n))} (H : Lab Q p)

/-- A **downward** arc: it ends at the lower of its two vertices. -/
def IsF (x : Fin (2 * (2 * n))) : Prop := H.lab x < H.lab (Q.α x)

/-- Being downward is decidable. -/
instance : DecidablePred H.IsF := fun _ => Int.decLt _ _

lemma isF_iff (x : Fin (2 * (2 * n))) : H.IsF x ↔ H.lab (Q.α x) = H.lab x + 1 := by
  unfold IsF; rcases H.edge x with h | h <;> rw [h] <;> constructor <;> intro <;> omega

lemma not_isF_iff (x : Fin (2 * (2 * n))) : ¬ H.IsF x ↔ H.lab (Q.α x) = H.lab x - 1 := by
  unfold IsF; rcases H.edge x with h | h <;> rw [h] <;> constructor <;> intro <;> omega

lemma isF_α (x : Fin (2 * (2 * n))) : H.IsF (Q.α x) ↔ ¬ H.IsF x := by
  unfold IsF; rw [Q.α_invol]; rcases H.edge x with h | h <;> rw [h] <;> omega

omit H in
lemma σ_α_φ (x : Fin (2 * (2 * n))) : Q.σ (Q.α (Q.φ x)) = x := by
  have : (Q.σ * Q.α) (Q.φ x) = x := by rw [PreMap.φ]; exact perm_apply_inv_self _ x
  exact this

omit H in
lemma σ_α (x : Fin (2 * (2 * n))) : Q.σ (Q.α x) = Q.φ⁻¹ x := by
  rw [← σ_α_φ (Q := Q) (Q.φ⁻¹ x), perm_apply_inv_self]

omit H in
lemma σ_inv (x : Fin (2 * (2 * n))) : Q.σ⁻¹ x = Q.α (Q.φ x) := by
  rw [Perm.inv_eq_iff_eq, σ_α_φ]

/-- The arc after `x` in its face starts where `x` ends. -/
lemma lab_α_φ (x : Fin (2 * (2 * n))) : H.lab (Q.α (Q.φ x)) = H.lab x := by
  have := H.dist.inv (Q.α (Q.φ x)); rw [σ_α_φ] at this; exact this.symm

lemma isF_φ (x : Fin (2 * (2 * n))) : H.IsF (Q.φ x) ↔ H.lab (Q.φ x) = H.lab x - 1 := by
  rw [isF_iff, lab_α_φ]; omega

lemma step_φ (x : Fin (2 * (2 * n))) : H.lab (Q.φ x) = H.lab x + 1 ∨ H.lab (Q.φ x) = H.lab x - 1 := by
  rcases H.edge (Q.φ x) with h | h <;> rw [lab_α_φ] at h <;> omega

omit H in
lemma φ_four (x : Fin (2 * (2 * n))) (hQ : Q.IsQuadrangulation) : Q.φ (Q.φ (Q.φ (Q.φ x))) = x := by
  have := (hQ x).1
  simp only [pow_succ, pow_zero, one_mul, Perm.mul_apply] at this
  exact this

/-- **The three patterns of a face** after a downward arc `d`: the next downward arc of the face comes
after one, two or three steps. -/
lemma face_cases {d : Fin (2 * (2 * n))} (hd : H.IsF d) :
    (H.IsF (Q.φ d) ∧ ¬ H.IsF (Q.φ (Q.φ d)) ∧ ¬ H.IsF (Q.φ (Q.φ (Q.φ d)))) ∨
    (¬ H.IsF (Q.φ d) ∧ H.IsF (Q.φ (Q.φ d)) ∧ ¬ H.IsF (Q.φ (Q.φ (Q.φ d)))) ∨
    (¬ H.IsF (Q.φ d) ∧ ¬ H.IsF (Q.φ (Q.φ d)) ∧ H.IsF (Q.φ (Q.φ (Q.φ d)))) := by
  have h4 := φ_four d H.quad
  have e1 := H.step_φ d
  have e2 := H.step_φ (Q.φ d)
  have e3 := H.step_φ (Q.φ (Q.φ d))
  have e4 := H.step_φ (Q.φ (Q.φ (Q.φ d)))
  have f4 := H.isF_φ (Q.φ (Q.φ (Q.φ d)))
  rw [h4] at e4 f4
  have hd' := f4.1 hd
  rw [H.isF_φ, H.isF_φ (Q.φ d), H.isF_φ (Q.φ (Q.φ d))]
  omega

include H in
lemma φ_ne (x : Fin (2 * (2 * n))) : Q.φ x ≠ x := (H.quad x).2.1

include H in
lemma φ_sq_ne (x : Fin (2 * (2 * n))) : Q.φ (Q.φ x) ≠ x := by
  have := (H.quad x).2.2; rwa [pow_two, Perm.mul_apply] at this

include H in
lemma φ_cube_ne (x : Fin (2 * (2 * n))) : Q.φ (Q.φ (Q.φ x)) ≠ x := by
  intro e
  have := φ_four x H.quad
  rw [e] at this
  exact H.φ_ne x this

/-! ## The tree map -/

/-- The edges of the tree map: the other downward arc of the face. -/
noncomputable def αT : Perm {x // H.IsF x} := firstRetPerm Q.φ H.IsF

lemma αT_down {d : Fin (2 * (2 * n))} (hd : H.IsF d) (h : H.IsF (Q.φ d)) : (H.αT ⟨d, hd⟩).1 = Q.φ d :=
  firstRet_of_mem h

lemma αT_flat {d : Fin (2 * (2 * n))} (hd : H.IsF d) (h1 : ¬ H.IsF (Q.φ d)) (h2 : H.IsF (Q.φ (Q.φ d))) :
    (H.αT ⟨d, hd⟩).1 = Q.φ (Q.φ d) := by
  change firstRet Q.φ H.IsF d = _
  rw [firstRet_of_not_mem h1 (exists_return hd), firstRet_of_mem h2]

lemma αT_up {d : Fin (2 * (2 * n))} (hd : H.IsF d) (h1 : ¬ H.IsF (Q.φ d)) (h2 : ¬ H.IsF (Q.φ (Q.φ d)))
    (h3 : H.IsF (Q.φ (Q.φ (Q.φ d)))) : (H.αT ⟨d, hd⟩).1 = Q.φ (Q.φ (Q.φ d)) := by
  change firstRet Q.φ H.IsF d = _
  have hex := exists_return (π := Q.φ) hd
  rw [firstRet_of_not_mem h1 hex]
  have hex' : ∃ k, 0 < k ∧ H.IsF ((Q.φ ^ k) (Q.φ d)) :=
    ⟨3, by norm_num, by rw [show (Q.φ ^ 3) (Q.φ d) = d by
      simp only [pow_succ, pow_zero, one_mul, Perm.mul_apply]; exact φ_four d H.quad]; exact hd⟩
  rw [firstRet_of_not_mem h2 hex', firstRet_of_mem h3]

lemma αT_invol (d : {x // H.IsF x}) : H.αT (H.αT d) = d := by
  obtain ⟨d, hd⟩ := d
  have h4 := φ_four d H.quad
  apply Subtype.ext
  rcases H.face_cases hd with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
  · have e := H.αT_down hd a1
    have : H.αT ⟨d, hd⟩ = ⟨Q.φ d, a1⟩ := Subtype.ext e
    rw [this, H.αT_up a1 a2 a3 (by rw [h4]; exact hd), h4]
  · have : H.αT ⟨d, hd⟩ = ⟨Q.φ (Q.φ d), a2⟩ := Subtype.ext (H.αT_flat hd a1 a2)
    rw [this, H.αT_flat a2 a3 (by rw [h4]; exact hd), h4]
  · have : H.αT ⟨d, hd⟩ = ⟨Q.φ (Q.φ (Q.φ d)), a3⟩ := Subtype.ext (H.αT_up hd a1 a2 a3)
    rw [this, H.αT_down a3 (by rw [h4]; exact hd), h4]

lemma αT_ne (d : {x // H.IsF x}) : H.αT d ≠ d := by
  obtain ⟨d, hd⟩ := d
  intro e
  have e' := congrArg Subtype.val e
  rcases H.face_cases hd with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
  · rw [H.αT_down hd a1] at e'; exact H.φ_ne d e'
  · rw [H.αT_flat hd a1 a2] at e'; exact H.φ_sq_ne d e'
  · rw [H.αT_up hd a1 a2 a3] at e'; exact H.φ_cube_ne d e'

/-- The edge involution between downward and upward arcs. -/
def αFT : {x // H.IsF x} ≃ {x // ¬ H.IsF x} where
  toFun c := ⟨Q.α c.1, (H.isF_α c.1).not.2 (not_not.2 c.2)⟩
  invFun t := ⟨Q.α t.1, (H.isF_α t.1).2 t.2⟩
  left_inv c := Subtype.ext (Q.α_invol c.1)
  right_inv t := Subtype.ext (Q.α_invol t.1)

/-- The vertex rotation of the tree map: the next arc leaving the same vertex. -/
noncomputable def ρ : Perm {x // H.IsF x} :=
  (H.αFT.trans (firstRetPerm Q.σ fun x => ¬ H.IsF x)).trans H.αFT.symm

lemma ρ_val (c : {x // H.IsF x}) : (H.ρ c).1 = Q.α (firstRet Q.σ (fun x => ¬ H.IsF x) (Q.α c.1)) := rfl

lemma α_ρ (c : {x // H.IsF x}) : Q.α (H.ρ c).1 = firstRet Q.σ (fun x => ¬ H.IsF x) (Q.α c.1) := by
  rw [ρ_val, Q.α_invol]

/-- The arcs leaving a vertex: `ρ` keeps the start of the arc. -/
lemma ρ_sameCycle (c : {x // H.IsF x}) : Q.σ.SameCycle (Q.α c.1) (Q.α (H.ρ c).1) := by
  rw [α_ρ]; exact firstRet_sameCycle _

/-- The successor in the contour. -/
noncomputable def succ : Perm {x // H.IsF x} := H.ρ * H.αT

lemma succ_val_eq (c : {x // H.IsF x}) : (H.succ c).1 = (H.ρ (H.αT c)).1 := rfl

lemma firstRet_α_of_T {x : Fin (2 * (2 * n))} (h : ¬ H.IsF (Q.φ⁻¹ x)) :
    firstRet Q.σ (fun x => ¬ H.IsF x) (Q.α x) = Q.φ⁻¹ x := by
  apply firstRet_of_mem; rw [σ_α]; exact h

lemma succ_flat {d : Fin (2 * (2 * n))} (hd : H.IsF d) (h1 : ¬ H.IsF (Q.φ d)) (h2 : H.IsF (Q.φ (Q.φ d))) :
    (H.succ ⟨d, hd⟩).1 = Q.α (Q.φ d) := by
  rw [succ_val_eq, show H.αT ⟨d, hd⟩ = ⟨_, h2⟩ from Subtype.ext (H.αT_flat hd h1 h2), ρ_val]
  congr 1
  rw [H.firstRet_α_of_T (by rwa [perm_inv_apply_self])]
  exact perm_inv_apply_self _ _

lemma succ_up {d : Fin (2 * (2 * n))} (hd : H.IsF d) (h1 : ¬ H.IsF (Q.φ d)) (h2 : ¬ H.IsF (Q.φ (Q.φ d)))
    (h3 : H.IsF (Q.φ (Q.φ (Q.φ d)))) : (H.succ ⟨d, hd⟩).1 = Q.α (Q.φ (Q.φ d)) := by
  rw [succ_val_eq, show H.αT ⟨d, hd⟩ = ⟨_, h3⟩ from Subtype.ext (H.αT_up hd h1 h2 h3), ρ_val]
  congr 1
  rw [H.firstRet_α_of_T (by rwa [perm_inv_apply_self])]
  exact perm_inv_apply_self _ _

/-- After a downward arc `d` whose next arc is also downward, the successor is the arc leaving the
corner where `d` arrives: the first upward arc after `d` around its end. -/
lemma α_succ_down {d : Fin (2 * (2 * n))} (hd : H.IsF d) (h : H.IsF (Q.φ d)) :
    Q.α (H.succ ⟨d, hd⟩).1 = firstRet Q.σ (fun x => ¬ H.IsF x) d := by
  rw [succ_val_eq, show H.αT ⟨d, hd⟩ = ⟨_, h⟩ from Subtype.ext (H.αT_down hd h), α_ρ]
  have hT : ¬ H.IsF (Q.α (Q.φ d)) := by rw [H.isF_α]; exact not_not.2 h
  show firstRet Q.σ (fun x => ¬ H.IsF x) (Q.α (Q.φ d)) = _
  rw [firstRet_of_not_mem (π := Q.σ) (S := fun x => ¬ H.IsF x) (by rw [σ_α_φ]; exact not_not.2 hd)
    (exists_return (π := Q.σ) (S := fun x => ¬ H.IsF x) hT), σ_α_φ]

/-- The labels of the starts of the arcs. -/
def tl (c : {x // H.IsF x}) : ℤ := H.lab (Q.α c.1)

lemma tl_ρ (c : {x // H.IsF x}) : H.tl (H.ρ c) = H.tl c :=
  (H.dist.sameCycle (H.ρ_sameCycle c)).symm

/-! ## The tree map has at least `n + 1` vertices -/

include H in
lemma numCycles_σ : numCycles Q.σ = n + 2 := by
  have h := H.planar.2
  have hφ := four_mul_numCycles Q.φ (fun x => (H.quad x).1) (fun x => (H.quad x).2.1)
    (fun x => (H.quad x).2.2)
  rw [Fintype.card_fin] at hφ
  unfold PreMap.euler at h
  have : (numCycles Q.φ : ℤ) = n := by omega
  push_cast at h
  omega

lemma sameCycle_of_ρ {c c' : {x // H.IsF x}} (h : H.ρ.SameCycle c c') :
    Q.σ.SameCycle (Q.α c.1) (Q.α c'.1) := by
  obtain ⟨m, rfl⟩ := sameCycle_iff_nat.1 h
  clear h
  induction m with
  | zero => exact Perm.SameCycle.refl _ _
  | succ m ih => rw [pow_succ', Perm.mul_apply]; exact ih.trans (H.ρ_sameCycle _)

lemma lab_p : H.lab p = 0 := (H.dist.zero p).2 (Perm.SameCycle.refl _ _)

lemma isF_p : H.IsF p := by
  rw [isF_iff, H.lab_p]
  have := H.dist.nonneg (Q.α p)
  rcases H.edge p with h | h <;> rw [H.lab_p] at h <;> omega

lemma isF_of_lab_zero {x : Fin (2 * (2 * n))} (h : H.lab x = 0) : H.IsF x := by
  rw [isF_iff, h]
  have := H.dist.nonneg (Q.α x)
  rcases H.edge x with e | e <;> rw [h] at e <;> omega

lemma isF_α_of_desc {y : Fin (2 * (2 * n))} (h : H.lab (Q.α y) = H.lab y - 1) : H.IsF (Q.α y) := by
  unfold IsF; rw [Q.α_invol]; omega

/-- **The tree map has at least `n + 1` vertices**: every vertex of `Q` other than the pointed one is
the start of a downward arc. -/
theorem card_ρ : n + 1 ≤ numCycles H.ρ := by
  classical
  let g : Quotient (Perm.SameCycle.setoid H.ρ) ⊕ Unit → Quotient (Perm.SameCycle.setoid Q.σ) :=
    Sum.elim (Quotient.lift (fun c => Quotient.mk _ (Q.α c.1)) fun _ _ h => Quotient.sound (H.sameCycle_of_ρ h))
      fun _ => Quotient.mk _ p
  have hg : Function.Surjective g := by
    intro v
    induction v using Quotient.ind with
    | _ q =>
      by_cases hq : H.lab q = 0
      · exact ⟨Sum.inr (), Quotient.sound ((H.dist.zero q).1 hq).symm⟩
      · obtain ⟨y, hqy, hy⟩ := H.dist.desc q (lt_of_le_of_ne (H.dist.nonneg q) (Ne.symm hq))
        have hyq := H.dist.sameCycle hqy
        refine ⟨Sum.inl (Quotient.mk _ ⟨Q.α y, H.isF_α_of_desc (by rw [hy, hyq])⟩), ?_⟩
        change Quotient.mk _ (Q.α (Q.α y)) = _
        rw [Q.α_invol]
        exact Quotient.sound hqy.symm
  have h1 := Nat.card_le_card_of_surjective g hg
  rw [Nat.card_sum, Nat.card_unique (α := Unit), ← numCycles, ← numCycles, numCycles_σ H] at h1
  omega

/-! ## The tree map is connected -/

lemma conn_ρ (c : {x // H.IsF x}) : conn H.ρ H.αT c (H.ρ c) := Relation.EqvGen.rel _ _ (Or.inl rfl)

lemma conn_αT (c : {x // H.IsF x}) : conn H.ρ H.αT c (H.αT c) := Relation.EqvGen.rel _ _ (Or.inr rfl)

lemma conn_succ (c : {x // H.IsF x}) : conn H.ρ H.αT c (H.succ c) :=
  (conn H.ρ H.αT).iseqv.trans (H.conn_αT c) (H.conn_ρ _)

lemma conn_trans {a b c : {x // H.IsF x}} (h1 : conn H.ρ H.αT a b) (h2 : conn H.ρ H.αT b c) :
    conn H.ρ H.αT a c := (conn H.ρ H.αT).iseqv.trans h1 h2

/-- **Arcs leaving the same vertex are connected** in the tree map. -/
lemma conn_of_vertex {c c' : {x // H.IsF x}} (h : Q.σ.SameCycle (Q.α c.1) (Q.α c'.1)) :
    conn H.ρ H.αT c c' := by
  obtain ⟨j, hj⟩ := exists_iterate_firstRet (π := Q.σ) (S := fun x => ¬ H.IsF x) (H.αFT c).2
    (H.αFT c').2 h
  change (firstRet Q.σ fun x => ¬ H.IsF x)^[j] (Q.α c.1) = Q.α c'.1 at hj
  have key : ∀ j, Q.α ((H.ρ)^[j] c).1 = (firstRet Q.σ fun x => ¬ H.IsF x)^[j] (Q.α c.1) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', α_ρ, ih]
  have e : (H.ρ)^[j] c = c' := by
    apply Subtype.ext
    have := key j
    rw [hj] at this
    have := congrArg Q.α this
    rwa [Q.α_invol, Q.α_invol] at this
  rw [← e]
  clear e hj
  induction j with
  | zero => exact (conn H.ρ H.αT).iseqv.refl _
  | succ j ih => rw [Function.iterate_succ_apply']; exact H.conn_trans ih (H.conn_ρ _)

/-- The downward arc `d` reaches, in the tree map, an arc leaving the vertex where `d` arrives. -/
def Reach (d : {x // H.IsF x}) : Prop :=
  ∃ c : {x // H.IsF x}, Q.σ.SameCycle (Q.α c.1) d.1 ∧ conn H.ρ H.αT d c

lemma isF_σ_inv {d : Fin (2 * (2 * n))} (h : ¬ H.IsF (Q.φ d)) : H.IsF (Q.σ⁻¹ d) := by
  rw [σ_inv, H.isF_α]; exact h

lemma lab_σ_inv (d : Fin (2 * (2 * n))) : H.lab (Q.σ⁻¹ d) = H.lab d := by
  have := H.dist.inv (Q.σ⁻¹ d); rw [perm_apply_inv_self] at this; exact this.symm

lemma lab_up {d : Fin (2 * (2 * n))} (h : ¬ H.IsF (Q.φ d)) :
    H.lab (Q.α (Q.φ (Q.φ d))) = H.lab d + 1 := by
  rw [lab_α_φ]
  have := H.step_φ d
  rw [H.isF_φ] at h
  omega

/-- After a downward arc that is not followed by a downward arc, the tree map connects it to the
previous arc around its end. -/
lemma conn_σ_inv {d : Fin (2 * (2 * n))} (hd : H.IsF d) (h1 : ¬ H.IsF (Q.φ d))
    (hup : ∀ (h : H.IsF (Q.α (Q.φ (Q.φ d)))), H.Reach ⟨_, h⟩) :
    conn H.ρ H.αT ⟨d, hd⟩ ⟨Q.σ⁻¹ d, H.isF_σ_inv h1⟩ := by
  rcases H.face_cases hd with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
  · exact absurd a1 h1
  · have e : H.succ ⟨d, hd⟩ = ⟨Q.σ⁻¹ d, H.isF_σ_inv h1⟩ := by
      apply Subtype.ext; show (H.succ ⟨d, hd⟩).1 = Q.σ⁻¹ d; rw [H.succ_flat hd a1 a2, σ_inv]
    rw [← e]; exact H.conn_succ _
  · have hs := H.succ_up hd a1 a2 a3
    have hsF : H.IsF (Q.α (Q.φ (Q.φ d))) := hs ▸ (H.succ ⟨d, hd⟩).2
    obtain ⟨c1, hc1, hc1'⟩ := hup hsF
    have e : H.succ ⟨d, hd⟩ = ⟨_, hsF⟩ := Subtype.ext hs
    have hc1v : Q.σ.SameCycle (Q.α c1.1) (Q.α (Q.φ (Q.φ d))) := hc1
    have hv : Q.σ.SameCycle (Q.α (Q.φ (Q.φ d))) (Q.φ d) := by
      refine ⟨1, ?_⟩
      rw [zpow_one, σ_α, perm_inv_apply_self]
    have hσd : Q.α (Q.σ⁻¹ d) = Q.φ d := by rw [σ_inv, Q.α_invol]
    refine H.conn_trans (H.conn_trans (e ▸ H.conn_succ _) hc1')
      (H.conn_of_vertex (c' := ⟨Q.σ⁻¹ d, H.isF_σ_inv h1⟩) ?_)
    show Q.σ.SameCycle (Q.α c1.1) (Q.α (Q.σ⁻¹ d))
    rw [hσd]
    exact hc1v.trans hv

/-- **Every downward arc reaches an arc leaving its end**, unless it ends at the pointed vertex. -/
theorem reach (d : {x // H.IsF x}) (hd : 0 < H.lab d.1) : H.Reach d := by
  classical
  obtain ⟨xm, -, hxm⟩ := Finset.exists_max_image Finset.univ H.lab ⟨p, Finset.mem_univ _⟩
  have outer : ∀ m : ℕ, ∀ d : {x // H.IsF x}, (H.lab xm - H.lab d.1).toNat = m → 0 < H.lab d.1 →
      H.Reach d := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ihm =>
      intro d hm hd
      obtain ⟨y, hdy, hy⟩ := H.dist.desc d.1 hd
      have hyT : ¬ H.IsF y := by rw [not_isF_iff, hy, H.dist.sameCycle hdy]
      obtain ⟨k, hk⟩ := sameCycle_iff_nat.1 (Perm.sameCycle_inv.2 hdy)
      have inner : ∀ k, ∀ e : {x // H.IsF x}, H.lab e.1 = H.lab d.1 → ¬ H.IsF ((Q.σ⁻¹ ^ k) e.1) →
          H.Reach e := by
        intro k
        induction k with
        | zero => intro e _ he; exact absurd e.2 he
        | succ k ih =>
          intro e he hk
          by_cases hφ : H.IsF (Q.φ e.1)
          · refine ⟨H.succ e, ?_, H.conn_succ e⟩
            rw [show e = ⟨e.1, e.2⟩ from rfl, H.α_succ_down e.2 hφ]
            exact (firstRet_sameCycle _).symm
          · have he' : H.lab (Q.σ⁻¹ e.1) = H.lab d.1 := by rw [H.lab_σ_inv, he]
            obtain ⟨c, hc, hc'⟩ := ih ⟨_, H.isF_σ_inv hφ⟩ he' (by
              rw [pow_succ, Perm.mul_apply] at hk; exact hk)
            refine ⟨c, hc.trans ?_, H.conn_trans (H.conn_σ_inv e.2 hφ fun hs => ?_) hc'⟩
            · exact ⟨1, by simp⟩
            · have hl := H.lab_up hφ
              refine ihm _ ?_ ⟨_, hs⟩ rfl (by rw [hl]; linarith)
              have := hxm (Q.α (Q.φ (Q.φ e.1))) (Finset.mem_univ _)
              rw [← hm]; simp only; omega
      exact inner k d rfl (by rw [hk]; exact hyT)
  exact outer _ d rfl hd

lemma conn_star : ∀ k : ℕ, ∀ d : {x // H.IsF x}, (Q.σ⁻¹ ^ k) d.1 = p →
    conn H.ρ H.αT d ⟨p, H.isF_p⟩ := by
  intro k
  induction k with
  | zero => intro d hd; rw [show d = ⟨p, H.isF_p⟩ from Subtype.ext hd]
  | succ k ih =>
    intro d hd
    have hl : H.lab d.1 = 0 := by
      have := H.dist.sameCycle (sameCycle_iff_nat.2 ⟨k + 1, hd⟩ |> Perm.sameCycle_inv.1)
      rw [this, H.lab_p]
    have hφ : ¬ H.IsF (Q.φ d.1) := by
      rw [H.isF_φ, hl]; have := H.dist.nonneg (Q.φ d.1); omega
    refine H.conn_trans (H.conn_σ_inv d.2 hφ fun hs => H.reach ⟨_, hs⟩ (by
      change 0 < H.lab (Q.α (Q.φ (Q.φ d.1))); rw [H.lab_up hφ, hl]; norm_num)) (ih _ ?_)
    rw [pow_succ, Perm.mul_apply] at hd; exact hd

/-- **The tree map is connected.** -/
theorem conn_tree (c c' : {x // H.IsF x}) : conn H.ρ H.αT c c' := by
  have key : ∀ m : ℕ, ∀ c : {x // H.IsF x}, (H.lab c.1).toNat = m → conn H.ρ H.αT c ⟨p, H.isF_p⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro c hm
      by_cases h0 : H.lab c.1 = 0
      · obtain ⟨k, hk⟩ := sameCycle_iff_nat.1 (Perm.sameCycle_inv.2 ((H.dist.zero c.1).1 h0))
        exact H.conn_star k c hk
      · have hpos : 0 < H.lab c.1 := lt_of_le_of_ne (H.dist.nonneg _) (Ne.symm h0)
        obtain ⟨c1, hc1, hc1'⟩ := H.reach c hpos
        have h1 : H.lab c1.1 = H.lab c.1 - 1 := by
          have := (H.isF_iff c1.1).1 c1.2
          rw [H.dist.sameCycle hc1] at this; omega
        exact H.conn_trans hc1' (ih _ (by rw [← hm, h1]; omega) c1 rfl)
  exact (conn H.ρ H.αT).iseqv.trans (key _ c rfl) ((conn H.ρ H.αT).iseqv.symm (key _ c' rfl))

/-! ## One face -/

lemma card_F : Fintype.card {x // H.IsF x} = 2 * n := by
  have h1 := Fintype.card_congr H.αFT
  have h2 := Fintype.card_subtype_compl (p := H.IsF)
  rw [Fintype.card_fin] at h2
  have h3 := Fintype.card_subtype_le H.IsF
  rw [Fintype.card_fin] at h3
  omega

/-- The tree map as a map on `Fin (2n)`. -/
noncomputable def treeMap : PreMap n where
  σ := (Fintype.equivFinOfCardEq H.card_F).permCongr H.ρ
  α := (Fintype.equivFinOfCardEq H.card_F).permCongr H.αT
  α_invol x := by simp [H.αT_invol]
  α_fpf x h := by
    have := congrArg (Fintype.equivFinOfCardEq H.card_F).symm h
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply] at this
    exact H.αT_ne _ this

/-- **The tree map has one face and `n + 1` vertices**: the contour is a single cycle. -/
theorem numCycles_succ : numCycles H.succ = 1 ∧ numCycles H.ρ = n + 1 := by
  set e := Fintype.equivFinOfCardEq H.card_F
  have hc : H.treeMap.IsConnected := by
    rw [PreMap.isConnected_iff_conn]
    intro x y
    have := conn_permCongr e (H.conn_tree (e.symm x) (e.symm y))
    simp only [Equiv.apply_symm_apply] at this
    exact this
  have hE := H.treeMap.euler_le_two hc
  have hσ : numCycles H.treeMap.σ = numCycles H.ρ := numCycles_permCongr _ _
  have hφ : numCycles H.treeMap.φ = numCycles H.succ := by
    rw [PreMap.φ, numCycles_inv]
    change numCycles (e.permCongr H.ρ * e.permCongr H.αT) = _
    rw [← permCongr_mul, numCycles_permCongr]
    rfl
  have hpos : 0 < numCycles H.succ := by
    rw [numCycles]
    have : Nonempty (Quotient (Perm.SameCycle.setoid H.succ)) := ⟨Quotient.mk _ ⟨p, H.isF_p⟩⟩
    exact Nat.card_pos
  have := H.card_ρ
  unfold PreMap.euler at hE
  rw [hσ, hφ] at hE
  omega

end Lab

end Opening

end Lightlike.RandomGeometry.PlanarMap
