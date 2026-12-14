import Lightlike.RandomGeometry.PlanarMaps.Pointing
import Lightlike.RandomGeometry.PlanarMaps.EulerBound

/-!
# Planar quadrangulations are bipartite

The double cover of a map `(σ, α)` on darts `D` has darts `D × Bool`, vertex permutation
`σ̃ (x, s) = (σ x, s)` and edge involution `α̃ (x, s) = (α x, ¬ s)`. For a planar quadrangulation with
`n` faces on `4n` darts, the cover has `2(n + 2)` vertices, `4n` edges and, since every face has even
degree, `2n` faces: its Euler characteristic is `4`. By the Euler bound it has at least two components,
so the two sheets over a dart are never connected, and the component of a sheet colours the vertices
in two colours with every edge joining the two colours.

* `numCycles_liftσ`: the cover has twice as many vertices;
* `PreMap.exists_bipartition`: a planar quadrangulation is bipartite.
-/

open Equiv Finset

namespace Lightlike.RandomGeometry.PlanarMap

/-- Negation as a permutation of `Bool`. -/
def notPerm : Perm Bool := ⟨not, not, fun b => Bool.not_not b, fun b => Bool.not_not b⟩

section Cover

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The vertex permutation of the double cover. -/
def liftσ (σ : Perm D) : Perm (D × Bool) := Equiv.prodCongr σ (Equiv.refl Bool)

/-- The edge involution of the double cover: it changes the sheet. -/
def liftα (α : Perm D) : Perm (D × Bool) := Equiv.prodCongr α notPerm

omit [Fintype D] [DecidableEq D] in
@[simp] lemma liftσ_apply (σ : Perm D) (p : D × Bool) : liftσ σ p = (σ p.1, p.2) := rfl

omit [Fintype D] [DecidableEq D] in
@[simp] lemma liftα_apply (α : Perm D) (p : D × Bool) : liftα α p = (α p.1, !p.2) := rfl

omit [Fintype D] [DecidableEq D] in
lemma liftσ_pow_apply (σ : Perm D) (m : ℕ) (p : D × Bool) : ((liftσ σ) ^ m) p = ((σ ^ m) p.1, p.2) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]; rfl

omit [DecidableEq D] in
lemma sameCycle_liftσ (σ : Perm D) (p q : D × Bool) :
    (liftσ σ).SameCycle p q ↔ p.2 = q.2 ∧ σ.SameCycle p.1 q.1 := by
  rw [sameCycle_iff_nat, sameCycle_iff_nat]
  constructor
  · rintro ⟨m, hm⟩
    rw [liftσ_pow_apply] at hm
    subst hm
    exact ⟨rfl, m, rfl⟩
  · rintro ⟨h2, m, hm⟩
    exact ⟨m, by rw [liftσ_pow_apply]; exact Prod.ext hm h2⟩

omit [DecidableEq D] in
/-- **The cover has twice as many vertices.** -/
lemma numCycles_liftσ (σ : Perm D) : numCycles (liftσ σ) = 2 * numCycles σ := by
  have : numCycles (liftσ σ) = Nat.card (Quotient (Perm.SameCycle.setoid σ) × Bool) := by
    rw [numCycles]
    refine Nat.card_eq_of_bijective (Quotient.lift (fun p : D × Bool =>
      ((Quotient.mk _ p.1 : Quotient (Perm.SameCycle.setoid σ)), p.2)) fun p q h => ?_) ⟨?_, ?_⟩
    · obtain ⟨h2, h1⟩ := (sameCycle_liftσ σ p q).1 h
      exact Prod.ext (Quotient.sound h1) h2
    · intro a b hab
      induction a using Quotient.ind with | _ p => ?_
      induction b using Quotient.ind with | _ q => ?_
      have h1 := congrArg Prod.fst hab
      have h2 := congrArg Prod.snd hab
      exact Quotient.sound ((sameCycle_liftσ σ p q).2 ⟨h2, Quotient.exact h1⟩)
    · rintro ⟨c, s⟩
      induction c using Quotient.ind with | _ x => ?_
      exact ⟨Quotient.mk _ (x, s), rfl⟩
  rw [this, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, numCycles, mul_comm]

omit [Fintype D] [DecidableEq D] in
/-- The flip of the sheets preserves the components of the cover. -/
lemma conn_lift_flip (σ α : Perm D) {p q : D × Bool} (h : conn (liftσ σ) (liftα α) p q) :
    conn (liftσ σ) (liftα α) (p.1, !p.2) (q.1, !q.2) := by
  rw [conn_iff] at h ⊢
  induction h with
  | rel p q h =>
    rcases h with rfl | rfl
    · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
    · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm _ _
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂

omit [Fintype D] [DecidableEq D] in
/-- A path in the base lifts to the cover from either sheet. -/
lemma conn_lift_of_conn (σ α : Perm D) {x y : D} (h : conn σ α x y) (s : Bool) :
    ∃ t, conn (liftσ σ) (liftα α) (x, s) (y, t) := by
  rw [conn_iff] at h
  induction h generalizing s with
  | rel x y h =>
    rcases h with rfl | rfl
    · exact ⟨s, Relation.EqvGen.rel _ _ (Or.inl rfl)⟩
    · exact ⟨!s, Relation.EqvGen.rel _ _ (Or.inr rfl)⟩
  | refl x => exact ⟨s, (conn _ _).iseqv.refl _⟩
  | symm x y _ ih =>
    obtain ⟨t, ht⟩ := ih s
    -- `ht` starts at `y`; start at `x` instead, using the flip when needed
    by_cases hts : t = s
    · subst hts; exact ⟨t, (conn _ _).iseqv.symm ht⟩
    · have hf := conn_lift_flip σ α ht
      refine ⟨!s, ?_⟩
      have : (!t) = s := by cases t <;> cases s <;> simp_all
      rw [this] at hf
      exact (conn _ _).iseqv.symm hf
  | trans x y z _ _ ih₁ ih₂ =>
    obtain ⟨t, ht⟩ := ih₁ s
    obtain ⟨u, hu⟩ := ih₂ t
    exact ⟨u, (conn _ _).iseqv.trans ht hu⟩

omit [DecidableEq D] in
/-- In a connected map whose cover has at least two components, the two sheets over a dart lie in
different components. -/
lemma not_conn_sheets (σ α : Perm D) (hc : ∀ x y, conn σ α x y)
    (hK : 2 ≤ Nat.card (Quotient (conn (liftσ σ) (liftα α)))) (x : D) :
    ¬ conn (liftσ σ) (liftα α) (x, false) (x, true) := by
  intro h0
  have hall : ∀ p : D × Bool, conn (liftσ σ) (liftα α) (x, false) p := by
    rintro ⟨y, t⟩
    obtain ⟨t', ht'⟩ := conn_lift_of_conn σ α (hc x y) false
    by_cases htt : t' = t
    · subst htt; exact ht'
    · have hf := conn_lift_flip σ α ht'
      have : (!t') = t := by cases t <;> cases t' <;> simp_all
      rw [this] at hf
      exact (conn _ _).iseqv.trans h0 hf
  have : Nat.card (Quotient (conn (liftσ σ) (liftα α))) ≤ 1 := by
    rw [Finite.card_le_one_iff_subsingleton]
    refine ⟨fun q q' => ?_⟩
    induction q using Quotient.ind with | _ p => ?_
    induction q' using Quotient.ind with | _ p' => ?_
    exact Quotient.sound ((conn _ _).iseqv.trans ((conn _ _).iseqv.symm (hall p)) (hall p'))
  omega

end Cover

namespace PreMap

variable {n : ℕ}

lemma conn_of_isConnected {N : ℕ} (m : PreMap N) (hm : m.IsConnected) (x y : Fin (2 * N)) :
    conn m.σ m.α x y := by
  obtain ⟨g, hg, rfl⟩ := hm x y
  exact m.conn_of_mem_closure hg x

/-- **A planar quadrangulation is bipartite**: its darts are coloured so that the colour is constant on
vertices and changes along every edge, with a given dart coloured `false`. -/
theorem exists_bipartition (Q : PreMap (2 * n)) (hP : Q.IsPlanar) (hQ : Q.IsQuadrangulation)
    (r : Fin (2 * (2 * n))) :
    ∃ col : Fin (2 * (2 * n)) → Bool, col r = false ∧ ∀ x, col (Q.σ x) = col x ∧ col (Q.α x) = !col x := by
  classical
  set σ := Q.σ
  set α := Q.α
  set ψ := σ * α with hψ
  have hφ : Q.φ = ψ⁻¹ := rfl
  -- the faces, as cycles of `ψ = φ⁻¹`, have length four
  have hψ4 : ∀ x, (ψ ^ 4) x = x := fun x => by
    have := (hQ x).1
    rw [hφ, inv_pow] at this
    exact (Perm.inv_eq_iff_eq.1 this).symm
  have hψ1 : ∀ x, ψ x ≠ x := fun x he => (hQ x).2.1 (by rw [hφ, Perm.inv_eq_iff_eq, he])
  have hψ2 : ∀ x, (ψ ^ 2) x ≠ x := fun x he => (hQ x).2.2 (by
    rw [hφ, inv_pow, Perm.inv_eq_iff_eq, he])
  -- the faces of the cover
  set ψ' := liftσ σ * liftα α with hψ'
  have hψ'1 : ∀ p : Fin (2 * (2 * n)) × Bool, ψ' p = (ψ p.1, !p.2) := fun p => rfl
  have hψ'2 : ∀ p : Fin (2 * (2 * n)) × Bool, (ψ' ^ 2) p = ((ψ ^ 2) p.1, p.2) := fun p => by
    rw [pow_two, Perm.mul_apply, hψ'1 p, hψ'1, pow_two, Perm.mul_apply]
    simp only [Bool.not_not]
    rfl
  have hc4 : 4 * numCycles ψ' = Fintype.card (Fin (2 * (2 * n)) × Bool) := by
    refine four_mul_numCycles ψ' (fun p => ?_) (fun p he => ?_) (fun p he => ?_)
    · rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, Perm.mul_apply, hψ'2, hψ'2, ← Perm.mul_apply,
        ← pow_add]
      exact Prod.ext (hψ4 p.1) rfl
    · rw [hψ'1] at he
      exact Bool.not_ne_self p.2 (congrArg Prod.snd he)
    · rw [hψ'2] at he
      exact hψ2 p.1 (congrArg Prod.fst he)
  have hcσ := numCycles_liftσ σ
  have hV : numCycles σ = n + 2 := numCycles_σ_of_quadrangulation Q hP hQ
  have hcα : 2 * numCycles (liftα α) = Fintype.card (Fin (2 * (2 * n)) × Bool) :=
    two_mul_numCycles_of_invol (fun p => by simp [α, Q.α_invol])
      (fun p he => Bool.not_ne_self p.2 (congrArg Prod.snd he))
  have hinv : liftα α * liftα α = 1 := Equiv.ext fun p => by simp [α, Q.α_invol]
  have hbound := numCycles_add_le (liftσ σ) (liftα α) hinv
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hc4 hcα hbound
  have hK : 2 ≤ Nat.card (Quotient (conn (liftσ σ) (liftα α))) := by
    have hb' : numCycles (liftσ σ * liftα α) = numCycles ψ' := rfl
    omega
  have hsheet := not_conn_sheets σ α (Q.conn_of_isConnected hP.1) hK
  -- colour a dart by whether its `false` sheet is connected to that of `r`
  let c := conn (liftσ σ) (liftα α)
  refine ⟨fun x => if c (r, false) (x, false) then false else true, ?_, fun x => ⟨?_, ?_⟩⟩
  · simp only [c, (conn _ _).iseqv.refl, ↓reduceIte]
  · have hx : c (x, false) (σ x, false) := Relation.EqvGen.rel _ _ (Or.inl rfl)
    have hiff : c (r, false) (σ x, false) ↔ c (r, false) (x, false) :=
      ⟨fun h => c.iseqv.trans h (c.iseqv.symm hx), fun h => c.iseqv.trans h hx⟩
    simp only [hiff]
  · -- `(x, false)` and `(α x, true)` are joined by an edge of the cover
    have hx : c (x, true) (α x, false) := Relation.EqvGen.rel _ _ (Or.inr rfl)
    have hx' : c (x, false) (α x, true) := Relation.EqvGen.rel _ _ (Or.inr rfl)
    have key : c (r, false) (α x, false) ↔ ¬ c (r, false) (x, false) := by
      constructor
      · intro h1 h2
        exact hsheet (α x) (c.iseqv.trans (c.iseqv.symm h1) (c.iseqv.trans h2 hx'))
      · intro h2
        obtain ⟨t, ht⟩ := conn_lift_of_conn σ α (Q.conn_of_isConnected hP.1 r x) false
        cases t
        · exact absurd ht h2
        · exact c.iseqv.trans ht hx
    by_cases h : c (r, false) (x, false)
    · have : ¬ c (r, false) (α x, false) := fun h' => key.1 h' h
      simp only [h, this, ↓reduceIte, Bool.not_false]
    · have : c (r, false) (α x, false) := key.2 h
      simp only [h, this, ↓reduceIte, Bool.not_true]

end PreMap

end Lightlike.RandomGeometry.PlanarMap
