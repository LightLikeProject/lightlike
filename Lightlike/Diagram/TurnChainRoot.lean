import Mathlib
import Lightlike.Diagram.TurnChain
import Lightlike.Diagram.WalkStepAdm
import Lightlike.TuraevViro.HopfLinkRoot
import Lightlike.TuraevViro.FusionRootGlue

/-!
# Box turns at a root of unity

`BTurn.eval_at` keeps the operator of a band word along one box turn when the projectors of *every* band label are
defined. Two forms with the conditions of the word itself:
* `BTurn.eval_at_of_vertex`: the parity and triangle conditions and the defined projectors are needed only at the
  three bands of the turned vertex;
* `BTurn.at_vertex`: those three bands are bands entering the turned generator or labels it names, and its own
  conditions (`BGenB.Adm`) give the parity and triangle conditions;
* `BTurn.eval_at_root`, `BTurn.closedVal_eq_root`: at a root angle `θ₀` of level `r`, one turn keeps the operator
  and the closed value of every word that is admissible with colours at most `r - 2` (`BWord.AdmFrom`,
  `BWord.BoundFrom`), the conditions of a step of an extended walk (`StepX.closedVal_eq`). No condition on the
  turned word is needed.
-/

namespace Lightlike.TemperleyLieb

open Lightlike.TV

variable {k : Type*} [Field k] {L : Type*} [Inhabited L] [DecidableEq L]

omit [DecidableEq L] in
/-- **One turn keeps the operator**, with the parity and triangle conditions and the defined projectors needed only
at the three bands of the turned vertex (`BTurn.eval_at` asks for the projectors of every label). -/
theorem BTurn.eval_at_of_vertex (a : kˣ) (ν : L → ℕ) {t : BTurn} {w w' : BWord L} {j : ℕ}
    {v : Option (L × L × L)} (h : t.at w j = some (w', v))
    (hv : ∀ u, v = some u → TriOK ν u ∧
      ∀ ℓ ∈ [u.1, u.2.1, u.2.2], ∀ i, i < ν ℓ → chebD (loopVal (a ^ 2)) i ≠ 0) :
    BWord.eval a ν w' = BWord.eval a ν w := by
  unfold BTurn.at at h
  split at h
  · rename_i bs i o hB hg
    split_ifs at h with hi
    have hl : (bs.take i).length = i := by simp; omega
    have hsplit := bands_split2 hi
    rw [word_split hg]
    cases t <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;> obtain ⟨rfl, rfl⟩ := h
    · obtain ⟨⟨hp, h1, h2, h3⟩, hd⟩ := hv _ rfl
      exact BWord.eval_boxV1 a ν _ _ _ _ _ hl hp h1 h2 h3 (hd _ (by simp)) _ (by rw [hB, ← hsplit])
    · obtain ⟨⟨hp, h1, h2, h3⟩, hd⟩ := hv _ rfl
      exact BWord.eval_boxV2 a ν _ _ _ _ _ hl hp h1 h2 h3 (hd _ (by simp)) _ (by rw [hB, ← hsplit])
  · rename_i bs i x y hB hg
    split_ifs at h with hi
    have hl : (bs.take i).length = i := by simp; omega
    have hsplit := bands_split1 hi
    rw [word_split hg]
    cases t <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;> obtain ⟨rfl, rfl⟩ := h
    · obtain ⟨⟨hp, h1, h2, h3⟩, hd⟩ := hv _ rfl
      exact BWord.eval_boxW1 a ν _ _ _ _ _ hl hp h1 h2 h3 (hd _ (by simp)) _ (by rw [hB, ← hsplit])
    · obtain ⟨⟨hp, h1, h2, h3⟩, hd⟩ := hv _ rfl
      exact BWord.eval_boxW2 a ν _ _ _ _ _ hl hp h1 h2 h3 (hd _ (by simp)) _ (by rw [hB, ← hsplit])
  · rename_i bs i d hB hg
    split_ifs at h with hi
    have hl : (bs.take i).length = i := by simp; omega
    have hsplit := bands_split2 hi
    rw [word_split hg]
    cases t <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact (BWord.eval_crossQuarter a ν _ _ _ _ d hl _ (by rw [hB, ← hsplit])).symm
  · simp at h

omit [DecidableEq L] in
/-- **The turned vertex is read from the word**: a vertex turn at the generator `g = w[j]` with the bands `bs` below
it has its three bands among `bs` and the labels `g` names (so they lie in the bands `bs''` after `g`), and the
conditions of `g` on `bs` give the parity and triangle conditions of the vertex. -/
theorem BTurn.at_vertex (ν : L → ℕ) {t : BTurn} {w w' : BWord L} {j : ℕ} {u : L × L × L}
    (h : t.at w j = some (w', some u)) :
    ∃ g bs bs'', BWord.bands (w.drop (j + 1)) = some bs ∧ w[j]? = some g ∧ g.bands bs = some bs'' ∧
      (g.Adm ν bs → TriOK ν u) ∧ ∀ ℓ ∈ [u.1, u.2.1, u.2.2], ℓ ∈ bs ∨ ℓ ∈ g.labels := by
  have mem : ∀ {bs : List L} {i : ℕ}, i < bs.length → bs.getD i default ∈ bs := fun hi => by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  unfold BTurn.at at h
  split at h
  · rename_i bs i o hB hg
    split_ifs at h with hi
    refine ⟨_, bs, bs.take i ++ [o] ++ bs.drop (i + 2), hB, hg, by simp [BGenB.bands, hi], ?_⟩
    cases t <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;> obtain ⟨-, rfl⟩ := h
    · refine ⟨fun ⟨f, h1, h2, h3⟩ => ?_, fun ℓ hℓ => ?_⟩
      · simp only [TriOK]
        exact ⟨⟨ν (bs.getD i default) + ν (bs.getD (i + 1) default) - f, by omega⟩, by omega, by omega, by omega⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hℓ
        rcases hℓ with rfl | rfl | rfl
        · exact Or.inl (mem (by omega))
        · exact Or.inr (by simp [BGenB.labels])
        · exact Or.inl (mem hi)
    · refine ⟨fun ⟨f, h1, h2, h3⟩ => ?_, fun ℓ hℓ => ?_⟩
      · simp only [TriOK]
        exact ⟨⟨ν (bs.getD i default) + ν (bs.getD (i + 1) default) - f, by omega⟩, by omega, by omega, by omega⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hℓ
        rcases hℓ with rfl | rfl | rfl
        · exact Or.inr (by simp [BGenB.labels])
        · exact Or.inl (mem hi)
        · exact Or.inl (mem (by omega))
  · rename_i bs i x y hB hg
    split_ifs at h with hi
    refine ⟨_, bs, bs.take i ++ [x, y] ++ bs.drop (i + 1), hB, hg, by simp [BGenB.bands, hi], ?_⟩
    cases t <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;> obtain ⟨-, rfl⟩ := h
    · refine ⟨fun ⟨f, h1, h2, h3⟩ => ?_, fun ℓ hℓ => ?_⟩
      · simp only [TriOK]
        exact ⟨⟨ν x + ν y - f, by omega⟩, by omega, by omega, by omega⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hℓ
        rcases hℓ with rfl | rfl | rfl
        · exact Or.inr (by simp [BGenB.labels])
        · exact Or.inl (mem hi)
        · exact Or.inr (by simp [BGenB.labels])
    · refine ⟨fun ⟨f, h1, h2, h3⟩ => ?_, fun ℓ hℓ => ?_⟩
      · simp only [TriOK]
        exact ⟨⟨ν x + ν y - f, by omega⟩, by omega, by omega, by omega⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hℓ
        rcases hℓ with rfl | rfl | rfl
        · exact Or.inl (mem hi)
        · exact Or.inr (by simp [BGenB.labels])
        · exact Or.inr (by simp [BGenB.labels])
  · rename_i bs i d hB hg
    split_ifs at h with hi
    cases t <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_false] at h
  · simp at h

omit [DecidableEq L] in
/-- **One turn keeps the operator at a root of unity**: at a root angle `θ₀` of level `r`, a box turn of a band word
`w` that is admissible with colours at most `r - 2` gives a word with the same operator. The conditions are those of
`w` alone, as in a step of an extended walk (`StepX.closedVal_eq`); the turned word needs none. -/
theorem BTurn.eval_at_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (ν : L → ℕ) {t : BTurn}
    {w w' : BWord L} {j : ℕ} {v : Option (L × L × L)} (h : t.at w j = some (w', v))
    (hw : BWord.AdmFrom ν [] w) (hb : BWord.BoundFrom ν (r - 2) [] w) :
    BWord.eval (aHalf θ₀) ν w' = BWord.eval (aHalf θ₀) ν w := by
  refine BTurn.eval_at_of_vertex (aHalf θ₀) ν h fun u hu => ?_
  subst hu
  obtain ⟨g, bs, bs'', hB, hg, hgb, htri, hmem⟩ := BTurn.at_vertex ν h
  have hB' : BWord.bandsFrom [] (w.drop (j + 1)) = some bs := by rwa [← BWord.bands_eq_bandsFrom]
  rw [word_split hg] at hw hb
  have ha : BWord.AdmFrom ν bs [g] := (hw.append_left hB').of_append
  have hb1 : BWord.BoundFrom ν (r - 2) bs [g] := (hb.append_left hB').of_append
  refine ⟨htri (ha.2 bs rfl), fun ℓ hℓ i hi => ?_⟩
  have hle : ν ℓ ≤ r - 2 := by
    rcases hmem ℓ hℓ with h' | h'
    · exact hb1.start ℓ h'
    · exact hb1.2 bs bs'' rfl hgb ℓ (BGenB.labels_sub_bands hgb ℓ h')
  rw [aHalf_sq]
  exact hθ₀.chebD_ne hr (by omega)

omit [DecidableEq L] in
/-- **One turn keeps the closed value at a root of unity** (`BTurn.eval_at_root`), for every colouring under which
the word is admissible with colours at most `r - 2`. -/
theorem BTurn.closedVal_eq_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (ν : L → ℕ) {t : BTurn}
    {w w' : BWord L} {j : ℕ} {v : Option (L × L × L)} (h : t.at w j = some (w', v))
    (hw : BWord.AdmFrom ν [] w ∧ BWord.BoundFrom ν (r - 2) [] w) :
    closedVal (BWord.eval (aHalf θ₀) ν w) = closedVal (BWord.eval (aHalf θ₀) ν w') :=
  congrArg closedVal (BTurn.eval_at_root hθ₀ hr ν h hw.1 hw.2).symm

/-- Non-vacuity: a theta network `[cap 0, W 0 2, V 1 1 2, cup 0 0]` with all colours `2`, admissible with colours at
most `r - 2` at level `r = 4`, has its dual vertex turned into a vertex and a cap with the same operator. -/
example : BWord.eval (aHalf (Real.pi / (4 : ℕ))) (fun _ : ℕ => 2) [.cap 0, .cap 0, .V 1 0 2, .V 1 1 2, .cup 0 0] =
    BWord.eval (aHalf (Real.pi / (4 : ℕ))) (fun _ : ℕ => 2) [.cap 0, .W 0 2, .V 1 1 2, .cup 0 0] := by
  have hT : ∀ v ∈ ([(1, 2, 0), (0, 1, 2)] : List (ℕ × ℕ × ℕ)), TriOK (fun _ : ℕ => 2) v :=
    fun v _ => ⟨⟨3, rfl⟩, by norm_num, by norm_num, by norm_num⟩
  obtain ⟨ha, hb⟩ := BWord.adm_bound_of_check (fun _ : ℕ => 2) (4 - 2) _ hT [0, 1, 2] (fun _ _ => by norm_num)
    (w := [.cap 0, .W 0 2, .V 1 1 2, .cup 0 0]) (by decide +kernel) (by decide +kernel)
  exact BTurn.eval_at_root (Or.inl rfl) (by norm_num) _ (t := .V1) (j := 1) (v := some (0, 2, 1)) rfl ha hb

end Lightlike.TemperleyLieb
