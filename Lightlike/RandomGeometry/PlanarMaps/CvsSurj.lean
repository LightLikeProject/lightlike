import Lightlike.RandomGeometry.PlanarMaps.CvsWalk
import Lightlike.RandomGeometry.PlanarMaps.CvsInj

/-!
# The closure of the contour of the tree of a quadrangulation is the quadrangulation

The tree map of a pointed planar quadrangulation has one face (`Opening.Lab.numCycles_succ`).
Let `D` be closure data whose chords are those of the walk along the tree map of a pointed planar
quadrangulation `Q` from `s`, and whose labels are the labels of the walk up to a constant. Then the
darts of the closure of `D` correspond to the darts of `Q`, compatibly with the faces and the edges
(`Opening.Lab.iso`). The only global fact needed is that the first arc going down from the end of the
`j`-th arc of the walk, turning around that end, is reversed at the next position with the label of
that end (`Opening.Lab.firstRet_walk`).

Reading the tree from the walk started at the root arc (`exists_tree`) then shows that the
Cori–Vauquelin–Schaeffer map is surjective (`cvsMap_surjective`), hence bijective (`cvsMap_bijective`),
which proves `CvsBijection` (`cvsBijection`) and Tutte's count of rooted planar maps (`tutteCount`).
-/

namespace Lightlike.RandomGeometry.PlanarMap

open Equiv

namespace Opening

namespace Lab

variable {n : ℕ} {Q : PreMap (2 * n)} {p : Fin (2 * (2 * n))} (H : Lab Q p)

lemma exists_T {x : Fin (2 * (2 * n))} (h : 0 < H.lab x) :
    ∃ k, 0 < k ∧ ¬ H.IsF ((Q.σ ^ k) x) := by
  obtain ⟨y, hxy, hy⟩ := H.dist.desc x h
  have hyT : ¬ H.IsF y := by rw [not_isF_iff, hy, H.dist.sameCycle hxy]
  obtain ⟨m, hm⟩ := sameCycle_iff_nat.1 hxy
  refine ⟨m + orderOf Q.σ, by have := orderOf_pos Q.σ; omega, ?_⟩
  rw [pow_add, pow_orderOf_eq_one, mul_one, hm]; exact hyT

lemma firstRet_σ_inv {d : Fin (2 * (2 * n))} (hd : H.IsF d) (h : 0 < H.lab d) :
    firstRet Q.σ (fun x => ¬ H.IsF x) (Q.σ⁻¹ d) = firstRet Q.σ (fun x => ¬ H.IsF x) d := by
  have hex : ∃ k, 0 < k ∧ ¬ H.IsF ((Q.σ ^ k) (Q.σ⁻¹ d)) := by
    apply H.exists_T; rw [H.lab_σ_inv]; exact h
  have e := firstRet_of_not_mem (π := Q.σ) (S := fun x => ¬ H.IsF x) (x := Q.σ⁻¹ d)
    (by rw [perm_apply_inv_self]; exact not_not.2 hd) hex
  rw [perm_apply_inv_self] at e; exact e

lemma firstRet_up {d : Fin (2 * (2 * n))} (h1 : ¬ H.IsF (Q.φ d)) :
    firstRet Q.σ (fun x => ¬ H.IsF x) (Q.α (Q.φ (Q.φ d))) = Q.φ d := by
  have e : Q.σ (Q.α (Q.φ (Q.φ d))) = Q.φ d := by rw [σ_α, perm_inv_apply_self]
  rw [firstRet_of_mem (by rw [e]; exact h1), e]

variable (s : {x // H.IsF x}) (D : Closure.Data n) (hf : ∀ x, x < 2 * n → D.f x = H.cf s x) (k : ℤ)
  (hL : ∀ x, x ≤ 2 * n → D.L x = H.cL s x + k)

include hf in
lemma walk_f {x : ℕ} (hx : x < 2 * n) : H.walk s (D.f x) = H.αT (H.walk s x) := by
  rw [hf x hx]; exact H.walk_cf s hx

include hL in
lemma L_succ {x : ℕ} (hx : x < 2 * n) :
    D.L (x + 1) = D.L x + (H.tl (H.αT (H.walk s x)) - H.tl (H.walk s x)) := by
  rw [hL (x + 1) hx, hL x hx.le, cL_succ, cL]; ring

include hL in
lemma lab_pos {j : ℕ} (hj : j < 2 * n) (hpos : D.L 0 < D.L j) : 0 < H.lab (H.walk s j).1 := by
  have h0 := hL 0 (by omega)
  have hj' := hL j hj.le
  have := H.tl_pos (H.walk s 0)
  have := H.tl_eq (H.walk s j)
  unfold cL at h0 hj'
  omega

include hL in
/-- **The first arc going down from the end of the `j`-th arc of the walk** is reversed at the next
position with the label of that end. -/
theorem firstRet_walk : ∀ j, j < 2 * n → D.L 0 < D.L j →
    firstRet Q.σ (fun x => ¬ H.IsF x) (H.walk s j).1 = Q.α (H.walk s (D.next j (D.L j - 1))).1 := by
  suffices ∀ m j, 2 * n - j = m → j < 2 * n → D.L 0 < D.L j →
      firstRet Q.σ (fun x => ¬ H.IsF x) (H.walk s j).1 = Q.α (H.walk s (D.next j (D.L j - 1))).1 from
    fun j => this _ j rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro j hm hj hpos
    have hlab := H.lab_pos s D k hL hj hpos
    have hsucc := H.walk_succ s j
    have hLs := H.L_succ s D k hL hj
    have hend := D.hend
    generalize H.walk s j = c at hsucc hLs hlab ⊢
    obtain ⟨d, hd⟩ := c
    rcases H.face_cases hd with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
    · rw [H.tl_αT_down hd a1] at hLs
      rw [D.next_down hj (by omega), hsucc, H.α_succ_down hd a1]
    · rw [H.tl_αT_flat hd a1 a2] at hLs
      have hj1 : j + 1 < 2 * n := by
        rcases Nat.lt_or_ge (j + 1) (2 * n) with h | h
        · exact h
        · have : j + 1 = 2 * n := by omega
          rw [this] at hLs; omega
      have e := ih _ (by omega) (j + 1) rfl hj1 (by omega)
      rw [hsucc, H.succ_flat hd a1 a2, ← σ_inv, H.firstRet_σ_inv hd hlab] at e
      rw [e, D.next_flat hj (by omega) hpos, show D.L (j + 1) = D.L j by omega]
    · rw [H.tl_αT_up hd a1 a2 a3] at hLs
      obtain ⟨k1, k2, k3, -, -⟩ := D.key_up (z := j + 1) (by omega) (by omega)
        (by rw [Nat.add_sub_cancel]; omega)
      simp only [Nat.add_sub_cancel] at k1 k2 k3
      set m' := D.next (j + 1) (D.L j)
      have e1 := ih _ (by omega) (j + 1) rfl (by omega) (by omega)
      rw [hsucc, H.succ_up hd a1 a2 a3, H.firstRet_up a1, show D.L (j + 1) - 1 = D.L j by omega] at e1
      have hw : (H.walk s m').1 = Q.σ⁻¹ d := by
        rw [σ_inv, e1, Q.α_invol]
      have hm' : m' < 2 * n := by
        rcases Nat.lt_or_ge m' (2 * n) with h | h
        · exact h
        · have : m' = 2 * n := by omega
          rw [this] at k3; omega
      have e2 := ih _ (by omega) m' rfl hm' (by omega)
      rw [hw, H.firstRet_σ_inv hd hlab, k3] at e2
      rw [e2, D.next_up hj (by omega) hpos]

/-- The darts of the closure as darts of `Q`. -/
noncomputable def rmap (q : Fin (2 * n) × Bool) : Fin (2 * (2 * n)) :=
  if q.2 then Q.α (H.walk s q.1).1 else (H.walk s q.1).1

lemma rmap_dart (v : ℕ) (b : Bool) :
    H.rmap s (D.dart v b) = if b then Q.α (H.walk s v).1 else (H.walk s v).1 := by
  have : (D.dart v b).1.val = v % (2 * n) := rfl
  simp only [rmap, this, H.walk_mod]
  rfl

lemma rmap_true (v : ℕ) : H.rmap s (D.dart v true) = Q.α (H.walk s v).1 := by
  rw [rmap_dart]; rfl

lemma rmap_false (v : ℕ) : H.rmap s (D.dart v false) = (H.walk s v).1 := by
  rw [rmap_dart]; rfl

lemma rmap_α (q : Fin (2 * n) × Bool) : H.rmap s (q.1, !q.2) = Q.α (H.rmap s q) := by
  rcases q with ⟨x, b⟩
  cases b <;> simp [rmap, Q.α_invol]

lemma rmap_injective : Function.Injective (H.rmap s) := by
  rintro ⟨x, b⟩ ⟨x', b'⟩ e
  have hW : ∀ y y' : Fin (2 * n), (H.walk s y).1 = (H.walk s y').1 → y = y' := fun y y' h =>
    (H.walk_bijective s).1 (Subtype.ext h)
  cases b <;> cases b' <;> simp only [rmap, Bool.false_eq_true, ↓reduceIte] at e
  · rw [hW x x' e]
  · have h1 := (H.walk s x).2
    have h2 := (H.isF_α (H.walk s x').1).1 (by rw [← e]; exact h1)
    exact absurd (H.walk s x').2 h2
  · have h1 := (H.walk s x').2
    have h2 := (H.isF_α (H.walk s x).1).1 (by rw [e]; exact h1)
    exact absurd (H.walk s x).2 h2
  · rw [hW x x' (Q.α.injective e)]

lemma rmap_bijective : Function.Bijective (H.rmap s) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨H.rmap_injective s, ?_⟩
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

include hf hL in
/-- **The face rule**: the darts of the closure of `D` follow the faces of `Q`. -/
theorem rmap_face (q : Fin (2 * n) × Bool) : H.rmap s (D.faceFun q) = Q.φ (H.rmap s q) := by
  have hend := D.hend
  have hmin := D.hmin
  rcases q with ⟨x, b⟩
  cases b with
  | false =>
    rw [← D.dart_surj (x, false)]
    simp only
    have hx := x.isLt
    set x := x.val
    have hLs := H.L_succ s D k hL hx
    have hsucc := H.walk_succ s x
    have hfx := H.walk_f s D hf hx
    rw [H.rmap_false]
    generalize hc : H.walk s x = c at hLs hsucc hfx
    obtain ⟨d, hd⟩ := c
    simp only
    rcases H.face_cases hd with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
    · rw [H.tl_αT_down hd a1] at hLs
      rw [D.face_F_down hx (by omega), H.rmap_false, hfx, H.αT_down hd a1]
    · rw [H.tl_αT_flat hd a1 a2] at hLs
      rw [D.face_F_flat hx (by omega), H.rmap_true, hsucc, H.succ_flat hd a1 a2,
        Q.α_invol]
    · rw [H.tl_αT_up hd a1 a2 a3] at hLs
      have hx1 : x + 1 < 2 * n := by
        rcases Nat.lt_or_ge (x + 1) (2 * n) with h | h
        · exact h
        · have : x + 1 = 2 * n := by omega
          rw [this] at hLs; have := hmin x hx.le; omega
      have e := H.firstRet_walk s D k hL (x + 1) hx1 (by have := hmin x hx.le; omega)
      rw [hsucc, H.succ_up hd a1 a2 a3, H.firstRet_up a1, show D.L (x + 1) - 1 = D.L x by omega] at e
      rw [D.face_F_up hx (by omega), H.rmap_true, ← e]
  | true =>
    rw [← D.dart_lin (x, true)]
    obtain ⟨hy1, hy⟩ := Closure.Data.lin_bounds x.val x.isLt
    simp only
    set y := Closure.lin n x.val
    have hy0 : y - 1 < 2 * n := by omega
    have hLs := H.L_succ s D k hL hy0
    have hsucc := H.walk_succ s (y - 1)
    have hfx := H.walk_f s D hf hy0
    rw [Nat.sub_add_cancel hy1] at hLs hsucc
    rw [H.rmap_true]
    rcases Int.lt_or_le (D.L y) (D.L (y - 1)) with hdown | hup
    · obtain ⟨k1, k2, k3, k4⟩ := D.key_down hy1 hy (by have := D.step' hy0; rw [Nat.sub_add_cancel hy1] at this; omega)
      set z := D.prev y
      have hz : z < 2 * n := by omega
      have hLz := H.L_succ s D k hL hz
      have hsz := H.walk_succ s z
      generalize hc : H.walk s z = c at hLz hsz
      obtain ⟨g, hg⟩ := c
      have hpat : ¬ H.IsF (Q.φ g) ∧ ¬ H.IsF (Q.φ (Q.φ g)) ∧ H.IsF (Q.φ (Q.φ (Q.φ g))) := by
        rcases H.face_cases hg with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
        · rw [H.tl_αT_down hg a1] at hLz; omega
        · rw [H.tl_αT_flat hg a1 a2] at hLz; omega
        · exact ⟨a1, a2, a3⟩
      obtain ⟨a1, a2, a3⟩ := hpat
      have e := H.firstRet_walk s D k hL (z + 1) (by omega) (by have := hmin y hy; omega)
      rw [hsz, H.succ_up hg a1 a2 a3, H.firstRet_up a1, show D.L (z + 1) - 1 = D.L z by omega, k4] at e
      rw [D.face_T_down hy1 hy hdown, H.rmap_true, hsz, H.succ_up hg a1 a2 a3, Q.α_invol,
        ← e]
    · rw [D.face_T_up hy1 hy hup, H.rmap_false, hfx, hsucc]
      generalize H.walk s (y - 1) = c at hLs ⊢
      obtain ⟨d, hd⟩ := c
      rcases H.face_cases hd with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
      · rw [H.tl_αT_down hd a1] at hLs; omega
      · rw [H.αT_flat hd a1 a2, H.succ_flat hd a1 a2, Q.α_invol]
      · rw [H.αT_up hd a1 a2 a3, H.succ_up hd a1 a2 a3, Q.α_invol]

include hf hL in
/-- **The pointed closure of `D` is the pointed quadrangulation `Q`**, rooted at the image of any dart. -/
theorem pointed_iso (hs : H.tl s = 1) (v : ℕ) (b : Bool) :
    (Quotient.mk (pointedSetoid (2 * n) fun m => m.IsPlanar ∧ m.IsQuadrangulation)
      (⟨D.closure, D.isPlanar_closure, D.isQuadrangulation_closure⟩, PreMap.dartEquiv n (D.dart v b),
        PreMap.dartEquiv n (D.dart 0 false)) : RootedPointedQuadrangulation n) =
    Quotient.mk _ (⟨Q, H.planar, H.quad⟩, H.rmap s (D.dart v b), p) := by
  let r := Equiv.ofBijective _ (H.rmap_bijective s)
  let ρ : Perm (Fin (2 * (2 * n))) := (PreMap.dartEquiv n).symm.trans r
  have hρ : ∀ q, ρ (PreMap.dartEquiv n q) = H.rmap s q := fun q => by
    simp only [ρ, r, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.ofBijective_apply]
  have hρi : ∀ q, ρ⁻¹ (H.rmap s q) = PreMap.dartEquiv n q := fun q => by
    rw [Perm.inv_eq_iff_eq, hρ]
  have hface : ∀ q, H.rmap s (D.facePerm⁻¹ q) = Q.φ⁻¹ (H.rmap s q) := fun q => by
    rw [Perm.eq_inv_iff_eq, ← H.rmap_face s D hf k hL, ← Closure.Data.facePerm_apply,
      perm_apply_inv_self]
  apply Quotient.sound
  refine ⟨ρ, ?_, (hρ _).symm, ?_⟩
  · show Q = D.closure.relabel ρ
    apply PreMap.ext
    · refine Equiv.ext fun x => ?_
      obtain ⟨q, rfl⟩ := (H.rmap_bijective s).2 x
      simp only [PreMap.relabel, Perm.mul_apply, hρi, Closure.Data.closure, Equiv.permCongr_apply,
        Equiv.symm_apply_apply, hρ, hface, PreMap.tα_apply]
      rw [H.rmap_α, ← σ_α, Q.α_invol]
    · refine Equiv.ext fun x => ?_
      obtain ⟨q, rfl⟩ := (H.rmap_bijective s).2 x
      simp only [PreMap.relabel, Perm.mul_apply, hρi, Closure.Data.closure, Equiv.permCongr_apply,
        Equiv.symm_apply_apply, hρ, PreMap.tα_apply]
      rw [H.rmap_α]
  · show Q.σ.SameCycle p (ρ (PreMap.dartEquiv n (D.dart 0 false)))
    rw [hρ, rmap_false, walk_zero]
    have h0 : H.lab s.1 = 0 := by have := H.tl_eq s; omega
    exact ((H.dist.zero s.1).1 h0).symm

/-! ## Reading the tree -/

lemma walk_walk (c u : ℕ) : H.walk (H.walk s c) u = H.walk s (u + c) := by
  simp only [walk]; rw [Function.iterate_add_apply]

lemma cf_shift (c : ℕ) {x u : ℕ} (hx : x < 2 * n) (hu : u < 2 * n)
    (h : (u + c) % (2 * n) = H.cf s ((x + c) % (2 * n))) : H.cf (H.walk s c) x = u := by
  have h2 : 0 < 2 * n := by omega
  have hw : H.walk (H.walk s c) u = H.αT (H.walk (H.walk s c) x) := by
    rw [walk_walk, walk_walk, ← H.walk_mod s (u + c), h, H.walk_cf s (Nat.mod_lt _ h2), H.walk_mod]
  simp only [cf, hx, ↓reduceIte]
  rw [← hw, H.pos_walk _ hu]

lemma cL_shift (c x : ℕ) : H.cL (H.walk s c) x = H.cL s ((x + c) % (2 * n)) := by
  simp only [cL]; rw [walk_walk, H.walk_mod]

lemma tl_start (h : ∀ x, x < 2 * n → H.cL s 0 ≤ H.cL s x) : H.tl s = 1 := by
  obtain ⟨i, hi⟩ := (H.walk_bijective s).2 ⟨p, H.isF_p⟩
  have hi' : H.walk s i = ⟨p, H.isF_p⟩ := hi
  have h1 := h i i.isLt
  simp only [cL, walk_zero] at h1
  rw [hi'] at h1
  have e := H.tl_eq ⟨p, H.isF_p⟩
  have hp := H.lab_p
  have := H.tl_pos s
  simp only at e
  rw [hp] at e
  omega

end Lab

end Opening

open Closure

/-- **A closed labelled contour is the contour of a labelled tree**, read from its root corner. -/
lemma exists_tree {n : ℕ} {f : ℕ → ℕ} {L : ℕ → ℤ} (h : Contour (2 * n) f L) :
    ∃ t : LabelledTree n, LTree.forestChord t.1.children = f ∧
      ∀ x, x ≤ 2 * n → LTree.forestLabel t.1.children 0 x = L x - L 0 := by
  let L' : ℕ → ℤ := fun x => if x ≤ 2 * n then L x - L 0 else 0
  obtain ⟨F, hE, hlab, hc, hl⟩ := LTree.exists_forest (2 * n) 0 f L' h.hf
    ⟨by simp [L'], fun z hz => by simp [L', show ¬ z ≤ 2 * n by omega], fun x hx _ => by
      have hfx := (h.hf.2.1 x hx).1
      have e := h.hfL (f x) hfx
      rw [h.hf.2.2.1] at e
      have st := h.step x hx
      simp only [L', show x + 1 ≤ 2 * n by omega, show x ≤ 2 * n by omega,
        show f x + 1 ≤ 2 * n by omega, ↓reduceIte]
      refine ⟨by rw [show L (x + 1) - L 0 - (L x - L 0) = L (x + 1) - L x by ring]; exact st, ?_⟩
      rw [e]⟩
  refine ⟨⟨LTree.node 0 F, rfl, (LTree.isLabelled_node 0 F).2 hlab, by rw [LTree.edges_node]; omega⟩,
    hc, fun x hx => ?_⟩
  show LTree.forestLabel F 0 x = _
  rw [hl]; simp [L', hx]

/-- **The Cori–Vauquelin–Schaeffer map is surjective**: every rooted pointed planar quadrangulation with
`n` faces is the closure of a labelled tree with `n` edges. -/
theorem cvsMap_surjective (n : ℕ) (hn : 1 ≤ n) : Function.Surjective (cvsMap n hn) := by
  intro y
  induction y using Quotient.ind with
  | _ y =>
  obtain ⟨⟨Q, hPQ⟩, a, p⟩ := y
  obtain ⟨H⟩ := Opening.exists_lab Q hPQ.1 hPQ.2 p
  obtain ⟨s1, b0, hab⟩ : ∃ (s1 : {x // H.IsF x}) (b0 : Bool), (if b0 then Q.α s1.1 else s1.1) = a := by
    by_cases ha : H.IsF a
    · exact ⟨⟨a, ha⟩, false, rfl⟩
    · exact ⟨⟨Q.α a, (H.isF_α a).2 ha⟩, true, by simp [Q.α_invol]⟩
  obtain ⟨t, htf, htL⟩ := exists_tree (H.contour s1 hn)
  have h2 : 0 < 2 * n := by omega
  set c := minPos (2 * n) (by omega) (LTree.forestLabel t.1.children 0)
  have hc : c < 2 * n := (minPos_spec _ _ _).1
  set D := treeData hn t
  have hrot := rotate_apply (by omega) (treeContour t) c
  have hf : ∀ x, x < 2 * n → D.f x = H.cf (H.walk s1 c) x := by
    intro x hx
    have e : (D.f x + c) % (2 * n) = H.cf s1 ((x + c) % (2 * n)) := by
      rw [← htf]; exact (hrot x hx).1
    exact (H.cf_shift s1 c hx (D.f_lt hx) e).symm
  have hL0 : ∀ x, x < 2 * n → D.L x = H.cL (H.walk s1 c) x + -H.cL s1 0 := by
    intro x hx
    have e := (hrot x hx).2
    rw [htL _ (Nat.mod_lt _ h2).le] at e
    rw [H.cL_shift s1 c x]
    exact e.trans (by ring)
  have hL : ∀ x, x ≤ 2 * n → D.L x = H.cL (H.walk s1 c) x + -H.cL s1 0 := by
    intro x hx
    rcases Nat.lt_or_ge x (2 * n) with h | h
    · exact hL0 x h
    · have hx2 : x = 2 * n := by omega
      rw [hx2, D.hend, hL0 0 h2, H.cL_shift s1 c (2 * n), H.cL_shift s1 c 0]
      congr 2
      rw [Nat.add_mod_left]; simp
  have hs : H.tl (H.walk s1 c) = 1 := by
    apply H.tl_start
    intro x hx
    have := D.hmin x hx.le
    rw [hL x hx.le, hL 0 (by omega)] at this
    linarith
  refine ⟨(t, b0), ?_⟩
  have key := H.pointed_iso (H.walk s1 c) D hf _ hL hs (treeRoot hn t) b0
  have hroot : H.rmap (H.walk s1 c) (D.dart (treeRoot hn t) b0) = a := by
    rw [H.rmap_dart (H.walk s1 c) D, H.walk_walk, ← H.walk_mod s1, treeRoot_add hn t, H.walk_zero]
    exact hab
  exact key.trans (by rw [hroot])

/-- **The Cori–Vauquelin–Schaeffer bijection** (Le Gall–Miermont, Theorem 5.5): the closure map from
labelled trees with `n` edges and a sign to rooted pointed planar quadrangulations with `n` faces is a
bijection. -/
theorem cvsMap_bijective (n : ℕ) (hn : 1 ≤ n) : Function.Bijective (cvsMap n hn) :=
  ⟨cvsMap_injective n hn, cvsMap_surjective n hn⟩

/-- **The Cori–Vauquelin–Schaeffer bijection** (Le Gall–Miermont, Theorem 5.5), as stated in
`CvsBijection`. -/
theorem cvsBijection : CvsBijection := fun n hn => ⟨(Equiv.ofBijective _ (cvsMap_bijective n hn)).symm⟩

/-- **Tutte's count of rooted planar maps** (Le Gall–Miermont, Corollary 5.6):
`#M_n · n! (n + 2)! = 2 · 3ⁿ (2n)!` for `n ≥ 1`. -/
theorem tutteCount : TutteCount := tutteCount_of_cvs cvsBijection

end Lightlike.RandomGeometry.PlanarMap
