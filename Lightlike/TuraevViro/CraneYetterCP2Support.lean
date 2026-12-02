import Lightlike.TuraevViro.CraneYetterCP2Data
import Lightlike.TuraevViro.CraneYetterWeightFourGlobal

/-!
# The colourings of `cp2_9` with the theta parities, at `r = 3`

The 84 triangles and 90 tetrahedra of `cp2_9` are listed in `cp2Face` (indices `0, …, 173`). A colouring by `{0, 1}` with
the theta parities of every tetrahedron is fixed by its colours on the 29 triangles `cp2Free`: the colour of the face
`n` is the sum (mod 2) of the free colours `cp2S n` (`eq_extCol_of_tetParity`), by a certificate per face (a set
`cp2Cert n` of theta relations whose sum is the face plus its free part). Conversely, every choice of the 29 free
colours extends (`extCol`, `tetParity_extCol`). Hence the state sum at `r = 3` is a sum over `ℤ/2²⁹`
(`craneYetter_three_cp2_eq_sum`).
-/

open Finset Lightlike.FourD

namespace Lightlike.TV

/-! ### Sums mod 2 -/

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> decide

lemma sum_symmDiff_zmod2 (A B : Finset ℕ) (u : ℕ → ZMod 2) :
    ∑ i ∈ symmDiff A B, u i = ∑ i ∈ A, u i + ∑ i ∈ B, u i := by
  rw [symmDiff_def, sup_eq_union, sum_union disjoint_sdiff_sdiff]
  rw [← sum_sdiff (inter_subset_left : A ∩ B ⊆ A), ← sum_sdiff (inter_subset_right : A ∩ B ⊆ B),
    sdiff_inter_self_left, sdiff_inter_self_right]
  have h := zmod2_add_self (∑ i ∈ A ∩ B, u i)
  linear_combination -h

lemma natCast_zmod2_eq_zero {x y z : ℕ} (h : (x + y + z) % 2 = 0) : ((x : ZMod 2) + y + z = 0) := by
  rw [← Nat.cast_add, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
  omega

variable {c : Finset (Fin 9) → ℕ}

/-- **A theta relation** holds mod 2 on a colouring with the theta parities. -/
lemma relSum (hpar : TetParity cp2_9 c) {r : ℕ} (hr : r < 180) :
    ∑ i ∈ relFaces r, (c (fidx i) : ZMod 2) = 0 := by
  obtain ⟨ht, hb, hcc, h1, h2, h3⟩ := cp2Rel_spec r hr
  have ht' : fidx (cp2Rel.getD r (0, 0, 0)).1 ∈ cp2_9.tets := by rw [tets_cp2]; exact ht
  have h4 := cp2_9.card_of_mem_faces ht'
  have hp := hpar _ ht' h4
  have e0 : (fidx (cp2Rel.getD r (0, 0, 0)).1).orderEmbOfFin h4 0 = sel9 (fidx (cp2Rel.getD r (0, 0, 0)).1) 0 :=
    oef_cp2_tet ht h4 0
  have e1 : (fidx (cp2Rel.getD r (0, 0, 0)).1).orderEmbOfFin h4 1 = sel9 (fidx (cp2Rel.getD r (0, 0, 0)).1) 1 :=
    oef_cp2_tet ht h4 1
  have e2 : (fidx (cp2Rel.getD r (0, 0, 0)).1).orderEmbOfFin h4 2 = sel9 (fidx (cp2Rel.getD r (0, 0, 0)).1) 2 :=
    oef_cp2_tet ht h4 2
  have e3 : (fidx (cp2Rel.getD r (0, 0, 0)).1).orderEmbOfFin h4 3 = sel9 (fidx (cp2Rel.getD r (0, 0, 0)).1) 3 :=
    oef_cp2_tet ht h4 3
  rw [e0, e1, e2, e3] at hp
  unfold relFaces
  simp only
  rw [sum_insert (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨h1, h2⟩),
    sum_insert (by simp only [mem_singleton]; exact h3), sum_singleton, hb, hcc, ← add_assoc]
  rcases Nat.mod_two_eq_zero_or_one r with h | h
  · rw [h]; exact natCast_zmod2_eq_zero hp.1
  · rw [h]; exact natCast_zmod2_eq_zero hp.2

lemma relFold_sum (hpar : TetParity cp2_9 c) : ∀ l : List ℕ, (∀ r ∈ l, r < 180) →
    ∑ i ∈ relFold l, (c (fidx i) : ZMod 2) = 0
  | [] => fun _ => by simp [relFold]
  | r :: rs => fun h => by
    rw [relFold, sum_symmDiff_zmod2, relSum hpar (h r (by simp)),
      relFold_sum hpar rs (fun x hx => h x (by simp [hx])), add_zero]

/-- **Every face colour is the sum of its free colours**, on a colouring with the theta parities. -/
lemma face_eq_free_sum (hpar : TetParity cp2_9 c) {n : ℕ} (hn : n < 174) :
    (c (fidx n) : ZMod 2) = ∑ k ∈ cp2S n, (c (fidx (cp2Free.getD k 0)) : ZMod 2) := by
  by_cases hf : n ∈ cp2Free
  · obtain ⟨k, hk, rfl⟩ := (mem_cp2Free_iff n hn).1 hf
    rw [(cp2Free_spec k hk).1, sum_singleton]
  · obtain ⟨hfold, hnot⟩ := cp2Cert_spec n hn hf
    have h0 := relFold_sum hpar (cp2Cert n) (cp2Cert_lt n hn)
    rw [hfold, sum_insert hnot, sum_image] at h0
    · have h2 : ∀ x : ZMod 2, -x = x := by decide
      rw [eq_neg_of_add_eq_zero_left h0, h2]
    · intro k hk l hl hkl
      exact cp2Free_inj k (cp2S_lt n k hk) l (cp2S_lt n l hl) hkl

/-! ### The extension of the free colours -/

/-- The free colours as a function on `ℕ`. -/
def dN (d : Fin 29 → ZMod 2) (k : ℕ) : ZMod 2 := if h : k < 29 then d ⟨k, h⟩ else 0

/-- **The colouring of `cp2_9` with the free colours `d`**: on the face `f`, the sum of its free colours. -/
def extCol (d : Fin 29 → ZMod 2) (f : Finset (Fin 9)) : ℕ := (∑ k ∈ cp2S (fix f), dN d k).val

lemma extCol_le_one (d : Fin 29 → ZMod 2) (f : Finset (Fin 9)) : extCol d f ≤ 1 := by
  unfold extCol
  have := ZMod.val_lt (∑ k ∈ cp2S (fix f), dN d k)
  omega

lemma extCol_of_not_mem (d : Fin 29 → ZMod 2) {f : Finset (Fin 9)} (hf : f ∉ cp2Tris ∪ cp2Tets) :
    extCol d f = 0 := by
  unfold extCol fix cp2S
  rw [List.idxOf_eq_length (by rw [← List.mem_toFinset, cp2Face_toFinset]; exact hf),
    List.getD_eq_default _ _ (by rw [cp2Face_length, cp2SL_length]), sum_empty]
  rfl

lemma val_add3 (a b c : ZMod 2) : (a.val + b.val + c.val) % 2 = (a + b + c).val := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

lemma par_of_symmDiff (d : Fin 29 → ZMod 2) {A B C : Finset ℕ} (h : symmDiff A (symmDiff B C) = ∅) :
    ((∑ k ∈ A, dN d k).val + (∑ k ∈ B, dN d k).val + (∑ k ∈ C, dN d k).val) % 2 = 0 := by
  have hs := congrArg (fun X => ∑ k ∈ X, dN d k) h
  simp only [sum_empty, sum_symmDiff_zmod2] at hs
  rw [val_add3, add_assoc, hs]
  rfl

/-- The extension has the theta parities. -/
theorem tetParity_extCol (d : Fin 29 → ZMod 2) : TetParity cp2_9 (extCol d) := by
  intro t ht h4
  rw [tets_cp2] at ht
  rw [oef_cp2_tet ht h4 0, oef_cp2_tet ht h4 1, oef_cp2_tet ht h4 2, oef_cp2_tet ht h4 3]
  obtain ⟨hA, hB⟩ := cp2S_tets t ht
  unfold extCol
  exact ⟨par_of_symmDiff d hA, par_of_symmDiff d hB⟩

/-- **A colouring by `{0, 1}` with the theta parities is the extension of its free colours.** -/
theorem eq_extCol_of_tetParity (hc : ∀ f, c f ≤ 1) (hpar : TetParity cp2_9 c) {f : Finset (Fin 9)}
    (hf : f ∈ cp2Tris ∪ cp2Tets) : c f = extCol (fun k => (c (fidx (cp2Free.getD k 0)) : ZMod 2)) f := by
  have hn := fix_lt f hf
  have h := face_eq_free_sum hpar hn
  rw [fidx_fix f hf] at h
  unfold extCol
  have hS : ∑ k ∈ cp2S (fix f), dN (fun k : Fin 29 => (c (fidx (cp2Free.getD k 0)) : ZMod 2)) k =
      ∑ k ∈ cp2S (fix f), (c (fidx (cp2Free.getD k 0)) : ZMod 2) := by
    refine sum_congr rfl fun k hk => ?_
    unfold dN
    rw [dite_eq_left (cp2S_lt _ k hk)]
  rw [hS, ← h, ZMod.val_natCast]
  have := hc f
  omega

/-- The free colours of the extension are `d`. -/
lemma extCol_free (d : Fin 29 → ZMod 2) (k : Fin 29) :
    extCol d (fidx (cp2Free.getD k 0)) = (d k).val := by
  have hk := cp2Free_spec k k.2
  have hlt : cp2Free.getD k 0 < 174 := by omega
  unfold extCol
  rw [(tris_tets_mem_fidx _ hlt).2, hk.1, sum_singleton]
  unfold dN
  rw [dite_eq_left k.2]

end Lightlike.TV
