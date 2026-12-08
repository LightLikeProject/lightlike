import Mathlib
import Lightlike.TemperleyLieb.StrandBoxes

/-!
# Words with boxes holding operators, and linearity in each box

`boxOp q T w` is the operator of a word with boxes when the box `b` holds the operator `T b`, translated to its
strands. With strand words in the boxes it is the operator of the marked strand word (`sWordEval_substW`), since
the marks are the identity. When a box occurs once, the operator is linear in what the box holds
(`boxOp_update_add`, `boxOp_update_smul`), and does not depend on boxes that do not occur (`boxOp_update_not_mem`).

Beyond QU2: multilinearity in coupons, to pass from single diagrams to linear combinations in any network.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- The operator of a word with boxes, the box `b` holding `T b`. -/
noncomputable def boxOp (q : kˣ) (T : ℕ → Module.End k (ModelSpace k)) : List BGen → Module.End k (ModelSpace k)
  | [] => 1
  | .cup i :: w => cupOp q i * boxOp q T w
  | .cap i :: w => capOp q i * boxOp q T w
  | .box b s :: w => sh s (T b) * boxOp q T w

/-- **The marked strand word of a word with boxes** is the word with the boxes holding their strand words. -/
lemma sWordEval_substW (q : kˣ) (σ : BoxSpec) : ∀ w,
    (sWordEval q (substW σ w) : Module.End k (ModelSpace k)) = boxOp q (fun b => sWordEval q (σ.word b)) w
  | [] => by simp [substW, boxOp, sWordEval]
  | g :: w => by
    rw [substW, sWordEval_append, sWordEval_substW q σ w]
    cases g with
    | cup i => simp [piece, boxOp, sWordEval, SGen.op]
    | cap i => simp [piece, boxOp, sWordEval, SGen.op]
    | box b s => rw [sWordEval_piece_box, boxOp]

/-- Changing what a box holds does not matter when the box does not occur. -/
lemma boxOp_update_not_mem (q : kˣ) (T : ℕ → Module.End k (ModelSpace k)) (b : ℕ)
    (X : Module.End k (ModelSpace k)) : ∀ w, b ∉ boxesW w → boxOp q (Function.update T b X) w = boxOp q T w
  | [] => fun _ => rfl
  | .cup i :: w => fun h => by simp only [boxOp, boxOp_update_not_mem q T b X w (by simpa [boxesW] using h)]
  | .cap i :: w => fun h => by simp only [boxOp, boxOp_update_not_mem q T b X w (by simpa [boxesW] using h)]
  | .box c s :: w => fun h => by
    simp only [boxesW, List.mem_cons, not_or] at h
    simp only [boxOp, boxOp_update_not_mem q T b X w h.2, Function.update_of_ne (Ne.symm h.1)]

/-- **Additivity in a box that occurs once.** -/
lemma boxOp_update_add (q : kˣ) (T : ℕ → Module.End k (ModelSpace k)) (b : ℕ)
    (X Y : Module.End k (ModelSpace k)) : ∀ w, (boxesW w).Nodup → b ∈ boxesW w →
      boxOp q (Function.update T b (X + Y)) w =
        boxOp q (Function.update T b X) w + boxOp q (Function.update T b Y) w
  | [], _, h => by simp [boxesW] at h
  | .cup i :: w, hn, h => by
    simp only [boxOp, boxOp_update_add q T b X Y w (by simpa [boxesW] using hn) (by simpa [boxesW] using h),
      mul_add]
  | .cap i :: w, hn, h => by
    simp only [boxOp, boxOp_update_add q T b X Y w (by simpa [boxesW] using hn) (by simpa [boxesW] using h),
      mul_add]
  | .box c s :: w, hn, h => by
    simp only [boxesW, List.nodup_cons, List.mem_cons] at hn h
    by_cases hc : c = b
    · subst hc
      simp only [boxOp, Function.update_self, boxOp_update_not_mem q T c _ w hn.1, sh_add, add_mul]
    · have hb : b ∈ boxesW w := h.resolve_left (Ne.symm hc)
      simp only [boxOp, Function.update_of_ne hc, boxOp_update_add q T b X Y w hn.2 hb, mul_add]

/-- **Homogeneity in a box that occurs once.** -/
lemma boxOp_update_smul (q : kˣ) (T : ℕ → Module.End k (ModelSpace k)) (b : ℕ) (c : k)
    (X : Module.End k (ModelSpace k)) : ∀ w, (boxesW w).Nodup → b ∈ boxesW w →
      boxOp q (Function.update T b (c • X)) w = c • boxOp q (Function.update T b X) w
  | [], _, h => by simp [boxesW] at h
  | .cup i :: w, hn, h => by
    simp only [boxOp, boxOp_update_smul q T b c X w (by simpa [boxesW] using hn) (by simpa [boxesW] using h),
      mul_smul_comm]
  | .cap i :: w, hn, h => by
    simp only [boxOp, boxOp_update_smul q T b c X w (by simpa [boxesW] using hn) (by simpa [boxesW] using h),
      mul_smul_comm]
  | .box d s :: w, hn, h => by
    simp only [boxesW, List.nodup_cons, List.mem_cons] at hn h
    by_cases hd : d = b
    · subst hd
      simp only [boxOp, Function.update_self, boxOp_update_not_mem q T d _ w hn.1, sh_smul, smul_mul_assoc]
    · have hb : b ∈ boxesW w := h.resolve_left (Ne.symm hd)
      simp only [boxOp, Function.update_of_ne hd, boxOp_update_smul q T b c X w hn.2 hb, mul_smul_comm]

/-- The operator depends only on what the boxes of the word hold. -/
lemma boxOp_congr (q : kˣ) {T T' : ℕ → Module.End k (ModelSpace k)} : ∀ w, (∀ b ∈ boxesW w, T b = T' b) →
    boxOp q T w = boxOp q T' w
  | [], _ => rfl
  | .cup i :: w, h => by simp only [boxOp, boxOp_congr q w (by simpa [boxesW] using h)]
  | .cap i :: w, h => by simp only [boxOp, boxOp_congr q w (by simpa [boxesW] using h)]
  | .box b s :: w, h => by
    simp only [boxesW, List.mem_cons, forall_eq_or_imp] at h
    simp only [boxOp, h.1, boxOp_congr q w h.2]

/-- **From single words to combinations**: if two words with the same boxes, each once, have the same closed value
whenever every box holds one admissible strand word, they have the same closed value when every box holds a
combination of admissible strand words. -/
theorem closedVal_boxOp_eq_of_words (q : kˣ) {w₁ w₂ : List BGen} (hn₁ : (boxesW w₁).Nodup)
    (hn₂ : (boxesW w₂).Nodup) (hB : ∀ b, b ∈ boxesW w₁ ↔ b ∈ boxesW w₂) (Good : ℕ → List SGen → Prop)
    (H : ∀ D : ℕ → List SGen, (∀ b ∈ boxesW w₁, Good b (D b)) →
      closedVal (boxOp q (fun b => (sWordEval q (D b) : Module.End k (ModelSpace k))) w₁) =
        closedVal (boxOp q (fun b => sWordEval q (D b)) w₂))
    (P : ℕ → SPoly k) (hP : ∀ b ∈ boxesW w₁, ∀ x ∈ P b, Good b x.2) :
    closedVal (boxOp q (fun b => SPoly.eval q (P b)) w₁) = closedVal (boxOp q (fun b => SPoly.eval q (P b)) w₂) := by
  classical
  -- induction on the boxes still holding combinations
  suffices key : ∀ (S : List ℕ) (T : ℕ → Module.End k (ModelSpace k)), S.Nodup → (∀ b ∈ S, b ∈ boxesW w₁) →
      (∀ b ∈ boxesW w₁, b ∉ S → ∃ D, Good b D ∧ T b = sWordEval q D) →
      (∀ b ∈ S, T b = SPoly.eval q (P b)) → closedVal (boxOp q T w₁) = closedVal (boxOp q T w₂) by
    have := key (boxesW w₁) (fun b => SPoly.eval q (P b)) hn₁ (fun b hb => hb) (fun b hb hn => absurd hb hn)
      (fun b _ => rfl)
    exact this
  intro S
  induction S with
  | nil =>
    intro T _ _ hT _
    choose! D hD hDT using hT
    have e₁ : boxOp q T w₁ = boxOp q (fun b => sWordEval q (D b)) w₁ :=
      boxOp_congr q w₁ fun b hb => hDT b hb (List.not_mem_nil)
    have e₂ : boxOp q T w₂ = boxOp q (fun b => sWordEval q (D b)) w₂ :=
      boxOp_congr q w₂ fun b hb => hDT b ((hB b).2 hb) (List.not_mem_nil)
    rw [e₁, e₂]
    exact H D fun b hb => hD b hb (List.not_mem_nil)
  | cons b S ih =>
    intro T hSn hS hT hTS
    have hbS : b ∉ S := (List.nodup_cons.1 hSn).1
    have hSn' : S.Nodup := (List.nodup_cons.1 hSn).2
    have hb₁ : b ∈ boxesW w₁ := hS b (List.mem_cons_self)
    have hb₂ : b ∈ boxesW w₂ := (hB b).1 hb₁
    have hT' : T = Function.update T b (SPoly.eval q (P b)) := by
      funext c; by_cases hc : c = b
      · subst hc; simp [hTS c List.mem_cons_self]
      · simp [hc]
    -- expand the combination held by `b`, term by term
    have step : ∀ Q : SPoly k, (∀ x ∈ Q, Good b x.2) →
        closedVal (boxOp q (Function.update T b (SPoly.eval q Q)) w₁) =
          closedVal (boxOp q (Function.update T b (SPoly.eval q Q)) w₂) := by
      intro Q hQ
      induction Q with
      | nil =>
        have z : ∀ w, (boxesW w).Nodup → b ∈ boxesW w →
            boxOp q (Function.update T b (SPoly.eval q ([] : SPoly k))) w = 0 := by
          intro w hn hbw
          have := boxOp_update_smul q T b 0 0 w hn hbw
          simpa [SPoly.eval] using this
        rw [z w₁ hn₁ hb₁, z w₂ hn₂ hb₂]
      | cons x Q ihQ =>
        have hx : SPoly.eval q (x :: Q) = x.1 • sWordEval q x.2 + SPoly.eval q Q := by simp [SPoly.eval]
        rw [hx, boxOp_update_add q T b _ _ w₁ hn₁ hb₁, boxOp_update_add q T b _ _ w₂ hn₂ hb₂,
          boxOp_update_smul q T b _ _ w₁ hn₁ hb₁, boxOp_update_smul q T b _ _ w₂ hn₂ hb₂,
          closedVal_add, closedVal_add, closedVal_smul, closedVal_smul,
          ihQ fun y hy => hQ y (List.mem_cons_of_mem _ hy)]
        congr 2
        refine ih (Function.update T b (sWordEval q x.2)) hSn' (fun c hc => hS c (List.mem_cons_of_mem _ hc))
          (fun c hc hcS => ?_) (fun c hc => ?_)
        · by_cases hcb : c = b
          · subst hcb; exact ⟨x.2, hQ x List.mem_cons_self, by simp⟩
          · obtain ⟨D, hD, hDT⟩ := hT c hc (by simp [hcb, hcS])
            exact ⟨D, hD, by simp [hcb, hDT]⟩
        · by_cases hcb : c = b
          · subst hcb; exact absurd hc hbS
          · simp [hcb, hTS c (List.mem_cons_of_mem _ hc)]
    rw [hT']
    exact step (P b) (hP b hb₁)

end Lightlike.TemperleyLieb
