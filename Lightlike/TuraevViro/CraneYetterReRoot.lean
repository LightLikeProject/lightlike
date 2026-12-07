import Lightlike.TuraevViro.CraneYetterGlueTree
import Lightlike.TemperleyLieb.WordTrace

/-!
# Re-rooting a glued pair of networks

A network `c` opened at its slot `m'` and glued, between any words `A` and `B`, into the slot `m` of a network `p` is the
same closed network as `p` opened at `m` and glued, between `B` and `A`, into the slot `m'` of `c`
(`NodeKind.closedVal_word_reroot`): both closed values are the Markov trace of the product of the two opened networks
with `A` and `B`, by cyclicity across numbers of strands (`mtr_mul_comm_word`). Every slot word of `c` moves from inside
the opened band of `c` to the top level of the closed word, with no condition on the kinds, the slots or the words `A`,
`B`. For a glued tree (`GlueTree.closedVal_glueWord_reroot`): the closed word at a node equals the closed word of a kid,
with the node's opened glued word in the kid's slot, between its projectors and leg crossings.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

namespace NodeKind

/-- **Re-rooting at a glued slot**: the network `c` opened at `m'` in the slot `m` of `p` between `A` and `B` is the
network `p` opened at `m` in the slot `m'` of `c` between `B` and `A`, for all kinds, fitting widths and square words
`A`, `B`. -/
theorem closedVal_word_reroot (κp κc : NodeKind) (Jp Jc : Finset (Fin 5) → ℕ) (θ : ℝ)
    (Dp Dc : Fin 5 → Module.End ℂ (ModelSpace ℂ)) (m m' : Fin 5)
    (hDp : ∀ m'', m'' ≠ m → IsTLWord (qE θ) (κp.srcW Jp m'') (κp.tgtW Jp m'') (Dp m''))
    (hDc : ∀ m'', m'' ≠ m' → IsTLWord (qE θ) (κc.srcW Jc m'') (κc.tgtW Jc m'') (Dc m''))
    (h1 : κc.tgtW Jc m' = κp.srcW Jp m) (h2 : κc.srcW Jc m' = κp.tgtW Jp m)
    {A B : Module.End ℂ (ModelSpace ℂ)} (hA : IsTLWord (qE θ) (κp.tgtW Jp m) (κp.tgtW Jp m) A)
    (hB : IsTLWord (qE θ) (κp.srcW Jp m) (κp.srcW Jp m) B) :
    closedVal (κp.word Jp θ (Function.update Dp m (A * κc.openW Jc θ Dc m' * B))) =
      closedVal (κc.word Jc θ (Function.update Dc m' (B * κp.openW Jp θ Dp m * A))) := by
  have hOc := κc.isTLWord_openW Jc θ Dc m' hDc
  rw [h1, h2] at hOc
  have hOp := κp.isTLWord_openW Jp θ Dp m hDp
  have hZ : IsTLWord (qE θ) (κp.srcW Jp m) (κp.tgtW Jp m) (A * κc.openW Jc θ Dc m' * B) := (hA.mul hOc).mul hB
  have hZ' : IsTLWord (qE θ) (κc.srcW Jc m') (κc.tgtW Jc m') (B * κp.openW Jp θ Dp m * A) := by
    rw [h1, h2]; exact (hB.mul hOp).mul hA
  rw [κp.closedVal_word_eq_mtr Jp θ Dp m hDp hZ, κc.closedVal_word_eq_mtr Jc θ Dc m' hDc hZ', h2]
  have key := mtr_mul_comm_word (qE θ) (hOp.mul hA) (hOc.mul hB)
  simp only [mul_assoc] at key ⊢
  exact key

end NodeKind

namespace GlueTree

variable {N : ℕ} (G : GlueTree N)

/-- **Re-rooting a glued tree at a kid**: the closed glued word at the node `n` is the closed word of its kid `c`
(glued at `m'` into the slot `m`), with the slot `m'` holding the opened glued word of `n` between the projector and
leg crossing of the start legs and those of the end legs. -/
theorem closedVal_glueWord_reroot (hfit : G.Fits) (hT : ∀ n, Net15jAdmissible (G.J n) (G.I n)) (θ : ℝ) (d : ℕ)
    (n : Fin N) (m : Fin 5) {c : Fin N} {m' : Fin 5} {xl xu : Bool} (hk : G.kid n m = some (c, m', xl, xu)) :
    closedVal ((G.kind n).word (G.J n) θ (G.glueD θ (d + 1) n)) =
      closedVal ((G.kind c).word (G.J c) θ (Function.update (G.glueD θ d c) m'
        (legCross θ false xl (G.src n m) * Qab (qE θ) (G.src n m).1 (G.src n m).2 *
          (G.kind n).openW (G.J n) θ (G.glueD θ (d + 1) n) m *
            (Qab (qE θ) (G.tgt n m).1 (G.tgt n m).2 * legCross θ true xu (G.src c m'))))) := by
  obtain ⟨h1, h2⟩ := hfit n m c m' xl xu hk
  have hval : G.glueD θ (d + 1) n m = Qab (qE θ) (G.tgt n m).1 (G.tgt n m).2 * legCross θ true xu (G.src c m') *
      (G.kind c).openW (G.J c) θ (G.glueD θ d c) m' *
        (legCross θ false xl (G.src n m) * Qab (qE θ) (G.src n m).1 (G.src n m).2) := by
    simp only [glueD, hk, mul_assoc]
  have hQu := isTLWord_Qab (k := ℂ) (qE θ) (G.tgt n m).1 (G.tgt n m).2
  have hQl := isTLWord_Qab (k := ℂ) (qE θ) (G.src n m).1 (G.src n m).2
  have hXu := isTLWord_legCross θ true xu (G.src c m')
  have hXl := isTLWord_legCross θ false xl (G.src n m)
  have e3 : (G.src c m').1 + (G.src c m').2 = (G.tgt n m).1 + (G.tgt n m).2 := h2
  rw [e3] at hXu
  have hA : IsTLWord (qE θ) ((G.kind n).tgtW (G.J n) m) ((G.kind n).tgtW (G.J n) m)
      (Qab (qE θ) (G.tgt n m).1 (G.tgt n m).2 * legCross θ true xu (G.src c m')) := hQu.mul hXu
  have hB : IsTLWord (qE θ) ((G.kind n).srcW (G.J n) m) ((G.kind n).srcW (G.J n) m)
      (legCross θ false xl (G.src n m) * Qab (qE θ) (G.src n m).1 (G.src n m).2) := hXl.mul hQl
  have hW := G.isTLWord_glueD hfit hT θ
  conv_lhs => rw [← Function.update_eq_self m (G.glueD θ (d + 1) n), hval]
  exact NodeKind.closedVal_word_reroot (G.kind n) (G.kind c) (G.J n) (G.J c) θ _ _ m m'
    (fun m'' _ => hW (d + 1) n m'') (fun m'' _ => hW d c m'') h1 h2 hA hB

end GlueTree

end Lightlike.TV
