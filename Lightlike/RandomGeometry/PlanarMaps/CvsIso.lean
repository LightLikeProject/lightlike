import Lightlike.RandomGeometry.PlanarMaps.CvsLabels

/-!
# Isomorphisms of closures are rotations of the contour

Let `r` be a bijection of the darts of the closures of two closed labelled contours `D₁`, `D₂` that
commutes with the face permutations and with the edge involution and sends the extra vertex to the
extra vertex. Then `r` is a **rotation of the contour**: there is `k` with
`r (x, b) = (x + k, b)` for every corner `x`, and the rotation carries the chords and the labels of
`D₁` to those of `D₂` (`Closure.Data.iso_rotation`).

The proof reads the contour off the closure:

* the labels are the distances from the extra vertex (`IsDistLabel.unique`), so `r` keeps the labels
  and the direction of every arc;
* the face of the arc leaving corner `x` meets the arcs at `x + 1` and `f x` in an order fixed by the
  step at `x` (`face_down`, `face_flat`, `face_up`);
* after a step down, turning around the vertex of corner `x + 1` from the arc arriving at it meets
  only arcs leaving corners before the arc leaving `x` (`turn_down`).
-/

namespace Lightlike.RandomGeometry.PlanarMap

open Equiv

namespace Closure

namespace Data

variable {n : ℕ}

section One

variable (D : Data n)

/-- Turning backwards around a vertex: the next dart arriving at the same vertex. -/
noncomputable def bwd (d : Fin (2 * n) × Bool) : Fin (2 * n) × Bool := PreMap.tα (D.faceFun d)

lemma bwd_eq (d : Fin (2 * n) × Bool) : D.bwd d = D.σc⁻¹ d := by
  have : D.σc⁻¹ = PreMap.tα * D.facePerm := by
    rw [σc, mul_inv_rev, inv_inv]
    congr 1
  rw [this, Perm.mul_apply, facePerm_apply, bwd]

lemma faceFun_σc (p : Fin (2 * n) × Bool) : D.faceFun (D.σc p) = PreMap.tα p := by
  rw [← facePerm_apply, σc, Perm.mul_apply, perm_apply_inv_self]

lemma face_flat {x : ℕ} (hx : x < 2 * n) (h : D.L (x + 1) = D.L x) :
    D.faceFun (D.dart x false) = D.dart (x + 1) true ∧
      D.faceFun (D.dart (x + 1) true) = D.dart (D.f x) false := by
  refine ⟨D.face_F_flat hx h, ?_⟩
  have := D.face_T_up (y := x + 1) (by omega) (by omega) (by rw [Nat.add_sub_cancel, h])
  rwa [Nat.add_sub_cancel] at this

lemma face_up {x : ℕ} (hx : x < 2 * n) (h : D.L x < D.L (x + 1)) :
    (D.faceFun (D.dart x false)).2 = true ∧
      D.faceFun (D.faceFun (D.dart x false)) = D.dart (x + 1) true ∧
      D.faceFun (D.dart (x + 1) true) = D.dart (D.f x) false := by
  have st := D.step' hx
  obtain ⟨k1, k2, k3, k4, k5⟩ := D.key_up (z := x + 1) (by omega) (by omega)
    (by rw [Nat.add_sub_cancel]; linarith)
  simp only [Nat.add_sub_cancel] at k1 k2 k3 k4 k5
  rw [D.face_F_up hx h]
  refine ⟨rfl, ?_, ?_⟩
  · rw [D.face_T_down (by omega) k2 (by rw [k3, k4]; linarith), k5]
  · have := D.face_T_up (y := x + 1) (by omega) (by omega) (by rw [Nat.add_sub_cancel]; linarith)
    rwa [Nat.add_sub_cancel] at this

/-- **Turning around the vertex after a step down**: from the arc arriving at corner `x + 1`, turning
backwards meets arcs leaving corners (the last of them the arc leaving `x`), and then the arc arriving
at corner `f x`. -/
lemma turn_down {x : ℕ} (hx : x < 2 * n) (h : D.L (x + 1) < D.L x) :
    ∃ k, D.bwd^[k + 1] (D.dart (x + 1) true) = D.dart x false ∧
      (∀ i, i ≤ k → (D.bwd^[i + 1] (D.dart (x + 1) true)).2 = false) ∧
      (D.bwd^[k + 2] (D.dart (x + 1) true)).2 = true := by
  have st := D.step' hx
  have hd : D.L (x + 1 - 1) = D.L (x + 1) + 1 := by rw [Nat.add_sub_cancel]; linarith
  obtain ⟨k1, k2, k3, k4⟩ := D.key_down (y := x + 1) (by omega) (by omega) hd
  set z := D.prev (x + 1)
  have hex : ∃ j, z + 1 < j ∧ j ≤ 2 * n ∧ D.L j = D.L z := ⟨x + 1, k1, by omega, k2.symm⟩
  obtain ⟨-, -, -, s4⟩ := D.next_spec hex
  rw [k4] at s4
  -- every corner from `z + 1` to `x` is above the label of `x + 1`
  have above : ∀ j, z + 1 ≤ j → j ≤ x → D.L (x + 1) + 1 ≤ D.L j := by
    intro j hj1 hj2
    by_contra hc
    rcases Nat.eq_or_lt_of_le hj1 with e | e
    · subst e; rw [k3, k2] at hc; exact hc le_rfl
    · obtain ⟨i, i1, i2, i3⟩ := D.ivt_down (z + 1) j hj1 (by omega) (D.L (x + 1)) (by rw [k3, k2]; linarith)
        (by linarith)
      rcases Nat.eq_or_lt_of_le i1 with e' | e'
      · subst e'; rw [k3, k2] at i3; linarith
      · exact s4 i e' (by omega) (by rw [i3, k2])
  have inner : ∀ m j, x - j = m → z + 1 ≤ j → j ≤ x → D.L j = D.L (x + 1) + 1 →
      ∃ k, D.bwd^[k] (D.dart j false) = D.dart x false ∧
        ∀ i, i ≤ k → (D.bwd^[i] (D.dart j false)).2 = false := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro j hm hj1 hj2 hj
      rcases Nat.eq_or_lt_of_le hj2 with e | e
      · subst e; exact ⟨0, rfl, fun i hi => by rw [Nat.le_zero.1 hi]; rfl⟩
      · have hjn : j < 2 * n := by omega
        have stj := D.step' hjn
        have hstep : ∃ j', D.bwd (D.dart j false) = D.dart j' false ∧ j < j' ∧ j' ≤ x ∧
            D.L j' = D.L (x + 1) + 1 := by
          rcases lt_trichotomy (D.L (j + 1)) (D.L j) with h' | h' | h'
          · have := above (j + 1) (by omega) (by omega); linarith
          · refine ⟨j + 1, ?_, by omega, by omega, by rw [h', hj]⟩
            rw [bwd, D.face_F_flat hjn h', tα_dart]; rfl
          · have hlx : D.L x = D.L (x + 1) + 1 := by linarith
            have hj1x : j + 1 < x := by
              rcases Nat.eq_or_lt_of_le (show j + 1 ≤ x by omega) with e' | e'
              · rw [e'] at h'; linarith
              · exact e'
            have hex' : ∃ i, j + 1 < i ∧ i ≤ 2 * n ∧ D.L i = D.L j :=
              ⟨x, hj1x, by omega, by rw [hlx, hj]⟩
            obtain ⟨t1, -, t3, t4⟩ := D.next_spec hex'
            refine ⟨D.next (j + 1) (D.L j), ?_, by omega, ?_, by rw [t3, hj]⟩
            · rw [bwd, D.face_F_up hjn h', tα_dart]; rfl
            · by_contra hc
              exact t4 x hj1x (by omega) (by rw [hlx, hj])
        obtain ⟨j', e1, e2, e3, e4⟩ := hstep
        obtain ⟨k, hk1, hk2⟩ := ih (x - j') (by omega) j' rfl (by omega) e3 e4
        refine ⟨k + 1, ?_, ?_⟩
        · rw [Function.iterate_succ_apply, e1, hk1]
        · intro i hi
          rcases i with _ | i
          · rfl
          · rw [Function.iterate_succ_apply, e1]; exact hk2 i (by omega)
  have first : D.bwd (D.dart (x + 1) true) = D.dart (z + 1) false := by
    rw [bwd, D.face_T_down (by omega) (by omega) (by rw [Nat.add_sub_cancel]; linarith), tα_dart]; rfl
  obtain ⟨k, hk1, hk2⟩ := inner (x - (z + 1)) (z + 1) rfl le_rfl (by omega) (by rw [k3, k2])
  refine ⟨k, ?_, ?_, ?_⟩
  · rw [Function.iterate_succ_apply, first, hk1]
  · intro i hi
    rw [Function.iterate_succ_apply, first]; exact hk2 i hi
  · rw [Function.iterate_succ_apply, first, Function.iterate_succ_apply', hk1, bwd,
      D.face_F_down hx h, tα_dart]
    rfl

end One

/-! ## Isomorphisms -/

section Iso

variable (D₁ D₂ : Data n) (r : Perm (Fin (2 * n) × Bool))

/-- **An isomorphism of closures**: a bijection of the darts commuting with the faces and the edges and
keeping the extra vertex. -/
structure IsIso : Prop where
  face : ∀ d, r (D₁.faceFun d) = D₂.faceFun (r d)
  edge : ∀ d, r (PreMap.tα d) = PreMap.tα (r d)
  point : D₂.σc.SameCycle (D₂.dart 0 false) (r (D₁.dart 0 false))

variable {D₁ D₂ r}

lemma IsIso.σc (h : IsIso D₁ D₂ r) : D₂.σc = r * D₁.σc * r⁻¹ := by
  refine Equiv.ext fun d => ?_
  have e1 : D₂.faceFun (r (D₁.σc (r⁻¹ d))) = PreMap.tα d := by
    rw [← h.face, D₁.faceFun_σc, h.edge, perm_apply_inv_self]
  have := D₂.facePerm.injective
    (show D₂.facePerm (D₂.σc d) = D₂.facePerm (r (D₁.σc (r⁻¹ d))) from (D₂.faceFun_σc d).trans e1.symm)
  simp only [Perm.mul_apply]
  exact this

lemma IsIso.tα (h : IsIso D₁ D₂ r) :
    (PreMap.tα : Perm (Fin (2 * n) × Bool)) = r * PreMap.tα * r⁻¹ := by
  refine Equiv.ext fun d => ?_
  rw [Perm.mul_apply, Perm.mul_apply, h.edge, perm_apply_inv_self]

/-- **An isomorphism keeps the labels.** -/
lemma IsIso.lab (h : IsIso D₁ D₂ r) (d : Fin (2 * n) × Bool) : D₂.lab (r d) = D₁.lab d := by
  have h2 : IsDistLabel (r * D₁.σc * r⁻¹) (r * PreMap.tα * r⁻¹) (D₂.dart 0 false) D₂.lab := by
    rw [← h.σc, ← h.tα]; exact D₂.isDistLabel
  have h3 := IsDistLabel.comp r h2 (by rw [← h.σc]; exact h.point)
  exact congrFun (h3.unique D₁.isDistLabel) d

lemma lab_tα (D : Data n) (d : Fin (2 * n) × Bool) :
    D.lab (PreMap.tα d) = D.lab d + if d.2 then -1 else 1 := by
  obtain ⟨x, b⟩ := d
  cases b <;> simp [lab]

/-- **An isomorphism keeps the direction of each arc.** -/
lemma IsIso.dir (h : IsIso D₁ D₂ r) (d : Fin (2 * n) × Bool) : (r d).2 = d.2 := by
  have e1 := h.lab (PreMap.tα d)
  rw [h.edge, lab_tα, lab_tα, h.lab] at e1
  have e2 : (if (r d).2 then (-1 : ℤ) else 1) = if d.2 then -1 else 1 := by linarith
  cases hr : (r d).2 <;> cases hd : d.2 <;> simp [hr, hd] at e2 ⊢

omit r in
/-- The corner to which a bijection of the darts sends corner `v`. -/
def pos (D : Data n) (r : Perm (Fin (2 * n) × Bool)) (v : ℕ) : ℕ := (r (D.dart v false)).1.val

omit r in
lemma pos_lt (D : Data n) (r : Perm (Fin (2 * n) × Bool)) (v : ℕ) : pos D r v < 2 * n :=
  (r (D.dart v false)).1.isLt

lemma IsIso.dart (h : IsIso D₁ D₂ r) (v : ℕ) (b : Bool) :
    r (D₁.dart v b) = D₂.dart (pos D₁ r v) b := by
  have e0 : r (D₁.dart v false) = D₂.dart (pos D₁ r v) false := by
    apply Prod.ext
    · apply Fin.ext
      exact (Nat.mod_eq_of_lt (r (D₁.dart v false)).1.isLt).symm
    · rw [h.dir]; rfl
  cases b with
  | false => exact e0
  | true =>
    have : D₁.dart v true = PreMap.tα (D₁.dart v false) := rfl
    rw [this, h.edge, e0]; rfl

lemma IsIso.iterate_face (h : IsIso D₁ D₂ r) (k : ℕ) (d : Fin (2 * n) × Bool) :
    r (D₁.faceFun^[k] d) = D₂.faceFun^[k] (r d) := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, h.face]

lemma IsIso.iterate_bwd (h : IsIso D₁ D₂ r) (k : ℕ) (d : Fin (2 * n) × Bool) :
    r (D₁.bwd^[k] d) = D₂.bwd^[k] (r d) := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, bwd, h.edge, h.face]; rfl

lemma dart_snd (D : Data n) (v : ℕ) (b : Bool) : (D.dart v b).2 = b := rfl

lemma dart_ne {D : Data n} {a b : ℕ} {c c' : Bool} (hc : c ≠ c') : D.dart a c ≠ D.dart b c' :=
  fun e => hc (congrArg Prod.snd e)

lemma dart_inj {D : Data n} {a b : ℕ} {c c' : Bool} (ha : a < 2 * n) (hb : b < 2 * n)
    (e : D.dart a c = D.dart b c') : a = b := by
  have := (D.dart_eq_iff.1 e).1
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- Two sequences of directions, each first `true` after a run of `false`, have equal runs. -/
lemma run_unique {s : ℕ → Bool} {k k' : ℕ} (h1 : ∀ i, i ≤ k → s i = false) (h2 : s (k + 1) = true)
    (h1' : ∀ i, i ≤ k' → s i = false) (h2' : s (k' + 1) = true) : k = k' := by
  rcases lt_trichotomy k k' with e | e | e
  · have := h1' (k + 1) (by omega); rw [h2] at this; exact absurd this (by decide)
  · exact e
  · have := h1 (k' + 1) (by omega); rw [h2'] at this; exact absurd this (by decide)

/-- **An isomorphism follows the contour**: it sends `x + 1` to the successor of the image of `x`, and
the chord of `x` to the chord of the image of `x`. -/
lemma IsIso.step (h : IsIso D₁ D₂ r) {x : ℕ} (hx : x < 2 * n) :
    pos D₁ r (x + 1) = (pos D₁ r x + 1) % (2 * n) ∧ pos D₁ r (D₁.f x) = D₂.f (pos D₁ r x) := by
  set y := pos D₁ r x
  have hy : y < 2 * n := pos_lt _ _ _
  have hr := h.dart x false
  have hf2 : ∀ k, r (D₁.faceFun^[k] (D₁.dart x false)) = D₂.faceFun^[k] (D₂.dart y false) := by
    intro k; rw [h.iterate_face, hr]
  have st2 := D₂.step' hy
  have hf2lt := D₂.f_lt hy
  have hf1lt := D₁.f_lt hx
  have hpf := pos_lt D₁ r (D₁.f x)
  rcases lt_trichotomy (D₁.L (x + 1)) (D₁.L x) with h1 | h1 | h1
  · -- a step down
    have e1 := hf2 1
    simp only [Function.iterate_one, D₁.face_F_down hx h1, h.dart] at e1
    have hd2 : D₂.L (y + 1) < D₂.L y := by
      rcases lt_trichotomy (D₂.L (y + 1)) (D₂.L y) with h2 | h2 | h2
      · exact h2
      · rw [D₂.face_F_flat hy h2] at e1; exact absurd e1 (dart_ne (by decide))
      · have := (D₂.face_up hy h2).1; rw [← e1, dart_snd] at this; exact absurd this (by decide)
    rw [D₂.face_F_down hy hd2] at e1
    refine ⟨?_, dart_inj hpf hf2lt e1⟩
    -- the successor, by turning around the vertex of `x + 1`
    obtain ⟨k, hk1, hk2, hk3⟩ := D₁.turn_down hx h1
    have hb : ∀ i, r (D₁.bwd^[i] (D₁.dart (x + 1) true)) =
        D₂.bwd^[i] (D₂.dart (pos D₁ r (x + 1)) true) := by
      intro i; rw [h.iterate_bwd, h.dart]
    -- the vertex of `pos (x + 1)` in `D₂` is entered by a step down
    set w := pos D₁ r (x + 1)
    have hw : w < 2 * n := pos_lt _ _ _
    have hwy : w = (y + 1) % (2 * n) := by
      -- compare the runs of arcs leaving corners
      have hs : ∀ i, (D₂.bwd^[i] (D₂.dart w true)).2 = (D₁.bwd^[i] (D₁.dart (x + 1) true)).2 := by
        intro i; rw [← hb, h.dir]
      -- `w - 1` is a step down in `D₂`
      set x' := (w + 2 * n - 1) % (2 * n)
      have hx' : x' < 2 * n := Nat.mod_lt _ (by omega)
      have hx'w : D₂.dart (x' + 1) true = D₂.dart w true := by
        rw [D₂.dart_eq_iff]
        refine ⟨?_, rfl⟩
        simp only [x']
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.mod_eq_of_lt hw]
        rw [show w + 2 * n - 1 + 1 = w + 2 * n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hw]
      have hd' : D₂.L (x' + 1) < D₂.L x' := by
        by_contra hc
        have e := D₂.face_T_up (y := x' + 1) (by omega) (by omega)
          (by rw [Nat.add_sub_cancel]; exact not_lt.1 hc)
        have h0 := hs 1
        rw [Function.iterate_one, Function.iterate_one, ← hx'w, bwd, e, tα_dart] at h0
        have := hk2 0 (Nat.zero_le _)
        rw [zero_add, Function.iterate_one] at this
        rw [this, dart_snd] at h0
        exact absurd h0 (by decide)
      obtain ⟨k', hk1', hk2', hk3'⟩ := D₂.turn_down hx' hd'
      rw [hx'w] at hk1' hk2' hk3'
      have hkk : k = k' := by
        refine run_unique (s := fun i => (D₂.bwd^[i + 1] (D₂.dart w true)).2) ?_ ?_ hk2' hk3'
        · intro i hi; show (D₂.bwd^[i + 1] (D₂.dart w true)).2 = false; rw [hs]; exact hk2 i hi
        · show (D₂.bwd^[k + 1 + 1] (D₂.dart w true)).2 = true; rw [hs]; exact hk3
      subst hkk
      have e := hb (k + 1)
      rw [hk1, h.dart, hk1'] at e
      have := dart_inj hy hx' e
      rw [this]
      simp only [x']
      rw [Nat.mod_add_mod, show w + 2 * n - 1 + 1 = w + 2 * n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hw]
    exact hwy
  · -- a flat step
    obtain ⟨e1, e2⟩ := D₁.face_flat hx h1
    have g1 : r (D₁.faceFun (D₁.dart x false)) = D₂.faceFun (D₂.dart y false) := hf2 1
    have g2 : r (D₁.faceFun (D₁.faceFun (D₁.dart x false))) =
      D₂.faceFun (D₂.faceFun (D₂.dart y false)) := hf2 2
    rw [e1, h.dart] at g1
    rw [e1, e2, h.dart] at g2
    have hf2' : D₂.L (y + 1) = D₂.L y := by
      rcases lt_trichotomy (D₂.L (y + 1)) (D₂.L y) with h2 | h2 | h2
      · rw [D₂.face_F_down hy h2] at g1; exact absurd g1 (dart_ne (by decide))
      · exact h2
      · rw [(D₂.face_up hy h2).2.1] at g2
        exact absurd g2 (dart_ne (by decide))
    obtain ⟨d1, d2⟩ := D₂.face_flat hy hf2'
    rw [d1] at g1 g2
    rw [d2] at g2
    refine ⟨?_, dart_inj hpf hf2lt g2⟩
    have := (D₂.dart_eq_iff.1 g1).1
    rwa [Nat.mod_eq_of_lt (pos_lt _ _ _)] at this
  · -- a step up
    obtain ⟨u1, u2, u3⟩ := D₁.face_up hx h1
    have g1 : r (D₁.faceFun (D₁.dart x false)) = D₂.faceFun (D₂.dart y false) := hf2 1
    have g2 : r (D₁.faceFun (D₁.faceFun (D₁.dart x false))) =
      D₂.faceFun (D₂.faceFun (D₂.dart y false)) := hf2 2
    have g3 : r (D₁.faceFun (D₁.faceFun (D₁.faceFun (D₁.dart x false)))) =
      D₂.faceFun (D₂.faceFun (D₂.faceFun (D₂.dart y false))) := hf2 3
    rw [u2, h.dart] at g2
    rw [u2, u3, h.dart] at g3
    have hu2 : D₂.L y < D₂.L (y + 1) := by
      rcases lt_trichotomy (D₂.L (y + 1)) (D₂.L y) with h2 | h2 | h2
      · have := h.dir (D₁.faceFun (D₁.dart x false))
        rw [g1, D₂.face_F_down hy h2, u1, dart_snd] at this; exact absurd this (by decide)
      · rw [(D₂.face_flat hy h2).1, (D₂.face_flat hy h2).2] at g2
        exact absurd g2 (dart_ne (by decide))
      · exact h2
    obtain ⟨-, v2, v3⟩ := D₂.face_up hy hu2
    rw [v2] at g2 g3
    rw [v3] at g3
    refine ⟨?_, dart_inj hpf hf2lt g3⟩
    have := (D₂.dart_eq_iff.1 g2).1
    rwa [Nat.mod_eq_of_lt (pos_lt _ _ _)] at this

/-- **An isomorphism of closures is a rotation of the contour.** -/
theorem iso_rotation (h : IsIso D₁ D₂ r) :
    ∃ k < 2 * n, (∀ v b, r (D₁.dart v b) = D₂.dart (v + k) b) ∧
      (∀ x, x < 2 * n → D₂.f ((x + k) % (2 * n)) = (D₁.f x + k) % (2 * n)) ∧
      (∀ x, x < 2 * n → D₂.L ((x + k) % (2 * n)) - D₂.L 0 = D₁.L x - D₁.L 0) := by
  set k := pos D₁ r 0
  have hk : k < 2 * n := pos_lt _ _ _
  have hpos : ∀ x, x < 2 * n → pos D₁ r x = (x + k) % (2 * n) := by
    intro x hx
    induction x with
    | zero => rw [zero_add, Nat.mod_eq_of_lt hk]
    | succ x ih =>
      rw [(h.step (by omega)).1, ih (by omega), Nat.mod_add_mod, show x + k + 1 = x + 1 + k by ring]
  have hposm : ∀ v, pos D₁ r v = pos D₁ r (v % (2 * n)) := by
    intro v; simp [pos, dart]
  refine ⟨k, hk, ?_, ?_, ?_⟩
  · intro v b
    rw [h.dart, hposm, hpos _ (Nat.mod_lt _ (by have := D₁.hn; omega)), D₂.dart_eq_iff]
    refine ⟨?_, rfl⟩
    rw [Nat.mod_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  · intro x hx
    rw [← hpos x hx, ← (h.step hx).2, hpos _ (D₁.f_lt hx)]
  · intro x hx
    have e := h.lab (D₁.dart x false)
    rw [h.dart, D₂.lab_dart (pos_lt _ _ _).le, D₁.lab_dart hx.le, hpos x hx] at e
    simpa using e

end Iso

end Data

end Closure

end Lightlike.RandomGeometry.PlanarMap
