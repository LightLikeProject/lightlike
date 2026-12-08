import Mathlib
import Lightlike.TemperleyLieb.StrandBoxes

/-!
# Words with boxes holding operators, and linearity in each box

`boxOp q T w` is the operator of a word with boxes when the box `b` holds the operator `T b`, translated to its
strands. With strand words in the boxes it is the operator of the marked strand word (`sWordEval_substW`), since
the marks are the identity. When a box occurs once, the operator is linear in what the box holds
(`boxOp_update_add`, `boxOp_update_smul`), and does not depend on boxes that do not occur (`boxOp_update_not_mem`).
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

end Lightlike.TemperleyLieb
