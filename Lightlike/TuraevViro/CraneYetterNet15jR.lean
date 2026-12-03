import Lightlike.TuraevViro.CraneYetterNet15jQ
import Lightlike.TuraevViro.WordContinuity

/-!
# The vertical reflection of the slotted 15j word

The vertical reflection of the slotted word `net15jDQ`: its factors in the reversed order, each reflected (a cap becomes
the cup at the same place, a cup the cap, the crossing of two blocks the crossing of the exchanged blocks), the operator
in each slot going from the upper legs of the slot to its lower legs (`Blk15.evalR`, `net15jDR`). The slots keep their
positions and their pairs of legs.

A product of factors that fits on `w` strands, reversed and reflected, fits on the strands it leaves and gives back `w`
(`chainFitsR_reverse`). So the reflected word splits at every slot like the word itself (`net15jDR_split`), with the
reversed suffix of the slot closing and the reversed prefix creating, is a word with continuous entries, and opens at
every slot into a word from the lower to the upper legs of the slot (`net15jOpenAtR`). That is the direction in which a
network glues into the slot of another one whose slot has the same pairs of legs: the two 4-simplices through a
tetrahedron see it with the same lower and upper pairs, so one of them enters reflected.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

namespace Blk15

variable (J : Finset (Fin 5) → ℕ)

/-- The number of strands after a reflected factor, from the number `w` before it. -/
def outWR : Blk15 → ℕ → ℕ
  | cap _ i, w => w + 2 * i
  | cup _ i, w => w - 2 * i
  | cross _ _ _, w => w
  | slot m, w => w - upW J m + lowW J m

/-- A reflected factor fits on `w` strands. -/
def FitsR : Blk15 → ℕ → Prop
  | cap l _, w => l ≤ w
  | cup l i, w => l + 2 * i ≤ w
  | cross s m n, w => s + m + n ≤ w
  | slot m, w => slotPos J m + upW J m ≤ w

/-- The operator of a reflected factor at `q` with the crossing coefficient `c`, with `D m` (from the upper to the
lower legs) in the slot `m̂` at its position. -/
noncomputable def evalR (q : kˣ) (c : k) (D : Fin 5 → Module.End k (ModelSpace k)) :
    Blk15 → Module.End k (ModelSpace k)
  | cap l i => nestCup q l i
  | cup l i => nestCap q l i
  | cross s m n => bundleX c (modelE q) s n m
  | slot m => sh (slotPos J m) (D m)

end Blk15

section chainR

variable (J : Finset (Fin 5) → ℕ)

/-- The number of strands after a product of reflected factors (the last factor acts first). -/
def chainWR : List Blk15 → ℕ → ℕ
  | [], w => w
  | b :: L, w => b.outWR J (chainWR L w)

/-- Every reflected factor of a product fits on the strands left by the factors after it. -/
def ChainFitsR : List Blk15 → ℕ → Prop
  | [], _ => True
  | b :: L, w => ChainFitsR L w ∧ b.FitsR J (chainWR J L w)

/-- The strands after a concatenation of reflected products. -/
lemma chainWR_append (L₁ L₂ : List Blk15) (w : ℕ) : chainWR J (L₁ ++ L₂) w = chainWR J L₁ (chainWR J L₂ w) := by
  induction L₁ with
  | nil => rfl
  | cons b L ih => simp only [List.cons_append, chainWR, ih]

/-- A concatenation of reflected products fits iff both parts fit in turn. -/
lemma chainFitsR_append (L₁ L₂ : List Blk15) (w : ℕ) :
    ChainFitsR J (L₁ ++ L₂) w ↔ ChainFitsR J L₂ w ∧ ChainFitsR J L₁ (chainWR J L₂ w) := by
  induction L₁ with
  | nil => simp [ChainFitsR]
  | cons b L ih => simp only [List.cons_append, ChainFitsR, ih, chainWR_append, and_assoc]

/-- **A fitting product, reversed and reflected, fits on the strands it leaves and gives back the strands it started
from.** -/
theorem chainFitsR_reverse : ∀ (L : List Blk15) (w : ℕ), ChainFits J L w →
    ChainFitsR J L.reverse (chainW J L w) ∧ chainWR J L.reverse (chainW J L w) = w
  | [], w, _ => ⟨trivial, rfl⟩
  | b :: L, w, h => by
    obtain ⟨hL, hb⟩ := h
    obtain ⟨ih1, ih2⟩ := chainFitsR_reverse L w hL
    have hback : b.outWR J (b.outW J (chainW J L w)) = chainW J L w := by
      cases b <;> simp only [Blk15.outW, Blk15.outWR, Blk15.Fits] at hb ⊢ <;> (try simp only [Blk15.lowW, Blk15.upW] at *) <;> omega
    have hfits : b.FitsR J (b.outW J (chainW J L w)) := by
      cases b <;> simp only [Blk15.outW, Blk15.FitsR, Blk15.Fits] at hb ⊢ <;> (try simp only [Blk15.lowW, Blk15.upW] at *) <;> omega
    rw [List.reverse_cons, chainFitsR_append, chainWR_append]
    simp only [chainW]
    refine ⟨⟨⟨trivial, hfits⟩, ?_⟩, ?_⟩
    · simp only [chainWR, hback]; exact ih1
    · simp only [chainWR, hback]; exact ih2

/-- **A fitting product of reflected factors is a word**, for every crossing coefficient, given that the operators in
its slots are words from their upper legs to their lower legs. -/
theorem isTLWord_chainR (q : kˣ) (c : k) (D : Fin 5 → Module.End k (ModelSpace k)) {L : List Blk15} {w : ℕ}
    (hL : ChainFitsR J L w)
    (hD : ∀ m, Blk15.slot m ∈ L → IsTLWord q (Blk15.upW J m) (Blk15.lowW J m) (D m)) :
    IsTLWord q w (chainWR J L w) ((L.map (Blk15.evalR J q c D)).prod) := by
  induction L with
  | nil => simpa [chainWR] using IsTLWord.one (q := q) w
  | cons b L ih =>
    obtain ⟨hL, hb⟩ := hL
    have ih' := ih hL (fun m hm => hD m (List.mem_cons_of_mem _ hm))
    rw [List.map_cons, List.prod_cons]
    refine IsTLWord.mul ?_ ih'
    cases b with
    | cap l i => exact isTLWord_nestCup q hb i
    | cup l i =>
      simp only [Blk15.FitsR] at hb
      exact IsTLWord.cast_counts (isTLWord_nestCap q (l := l) (m := chainWR J L w - 2 * i) (by omega) i) (by omega) rfl
    | cross s m n => exact isTLWord_bundleX_coef q c (by simp only [Blk15.FitsR] at hb; omega)
    | slot m =>
      simp only [Blk15.FitsR] at hb
      have h := ((hD m List.mem_cons_self).sh (slotPos J m)).widen (chainWR J L w - slotPos J m - Blk15.upW J m)
      exact IsTLWord.cast_counts h (by omega) (by simp only [chainWR, Blk15.outWR]; omega)

/-- **A fitting product of reflected factors is entrywise continuous** in the angle, for the coefficient `a` or `a⁻¹`. -/
theorem entryCont_chainR (inv : Bool) (θ₀ : ℝ) (D : ℝ → Fin 5 → Module.End ℂ (ModelSpace ℂ)) {L : List Blk15}
    {w : ℕ} (hL : ChainFitsR J L w)
    (hD : ∀ m, Blk15.slot m ∈ L → ∀ w', EntryCont (Blk15.upW J m + w') (Blk15.lowW J m + w') (fun θ => D θ m) θ₀) :
    ∀ w', EntryCont (w + w') (chainWR J L w + w')
      (fun θ => (L.map (Blk15.evalR J (qE θ) (crossCoef inv θ) (D θ))).prod) θ₀ := by
  induction L with
  | nil => intro w'; simpa [chainWR] using EntryCont.one (w + w') θ₀
  | cons b L ih =>
    obtain ⟨hL, hb⟩ := hL
    intro w'
    have ih' := ih hL (fun m hm => hD m (List.mem_cons_of_mem _ hm)) w'
    simp only [List.map_cons, List.prod_cons]
    refine EntryCont.mul ?_ ih'
    cases b with
    | cap l i =>
      have h := entryCont_nestCup (c := chainWR J L w + w') (l := l) (by simp only [Blk15.FitsR] at hb; omega) θ₀ i
      exact h.cast_counts rfl (by simp only [chainWR, Blk15.outWR]; omega)
    | cup l i =>
      simp only [Blk15.FitsR] at hb
      have h := entryCont_nestCap (l := l) θ₀ i (chainWR J L w + w') (by omega)
      exact h.cast_counts rfl (by simp only [chainWR, Blk15.outWR]; omega)
    | cross s m n =>
      simp only [Blk15.FitsR] at hb
      cases inv
      · have h := entryCont_bundleX (N := chainWR J L w + w') θ₀ s n m (by omega)
        refine (h.congr fun θ => ?_).cast_counts rfl (by simp only [chainWR, Blk15.outWR])
        have he : eA (aHalf θ) = (modelE (qE θ) : ℕ → Module.End ℂ (ModelSpace ℂ)) := by
          funext j; simp only [eA, aHalf_sq]
        simp only [Blk15.evalR, crossCoef, Bool.false_eq_true, ↓reduceIte, he]
      · have h := entryCont_bundleX_inv (N := chainWR J L w + w') θ₀ s n m (by omega)
        refine (h.congr fun θ => ?_).cast_counts rfl (by simp only [chainWR, Blk15.outWR])
        simp only [Blk15.evalR, crossCoef, ↓reduceIte]
    | slot m =>
      simp only [Blk15.FitsR] at hb
      have h := (hD m List.mem_cons_self (chainWR J L w - slotPos J m - Blk15.upW J m + w')).sh (slotPos J m)
      exact h.cast_counts (by omega) (by simp only [chainWR, Blk15.outWR]; omega)

end chainR

section reflected

variable (J : Finset (Fin 5) → ℕ)

/-- **The vertical reflection of the slotted 15j word** at `q` with the crossing coefficient `c`: the factors of
`net15jShape` in the reversed order, each reflected, with `D m` (from the upper to the lower legs) in the slot `m̂`. -/
noncomputable def net15jDR (q : kˣ) (c : k) (D : Fin 5 → Module.End k (ModelSpace k)) : Module.End k (ModelSpace k) :=
  ((net15jShape J).reverse.map (Blk15.evalR J q c D)).prod

/-- The product of the reflected factors closing the slot `m̂` (the reversed suffix). -/
noncomputable def net15jPreOpR (q : kˣ) (c : k) (D : Fin 5 → Module.End k (ModelSpace k)) (m : Fin 5) :
    Module.End k (ModelSpace k) :=
  ((net15jSuf J m).reverse.map (Blk15.evalR J q c D)).prod

/-- The product of the reflected factors creating the slot `m̂` (the reversed prefix). -/
noncomputable def net15jSufOpR (q : kˣ) (c : k) (D : Fin 5 → Module.End k (ModelSpace k)) (m : Fin 5) :
    Module.End k (ModelSpace k) :=
  ((net15jPre J m).reverse.map (Blk15.evalR J q c D)).prod

/-- **The reflected word split at any slot**: the reversed suffix closes, the reversed prefix creates. -/
theorem net15jDR_split (m : Fin 5) (q : kˣ) (c : k) (D : Fin 5 → Module.End k (ModelSpace k))
    (X : Module.End k (ModelSpace k)) :
    net15jDR J q c (Function.update D m X) =
      net15jPreOpR J q c D m * sh (slotPos J m) X * net15jSufOpR J q c D m := by
  obtain ⟨h1, h2⟩ := not_mem_pre_suf J m
  have hL := net15jShape_eq_pre_suf J m
  have e : ∀ L : List Blk15, some m ∉ L.map Blk15.slotOf →
      L.reverse.map (Blk15.evalR J q c (Function.update D m X)) = L.reverse.map (Blk15.evalR J q c D) := fun L hL' =>
    List.map_congr_left fun b hb => by
      cases b with
      | slot m' =>
        simp only [Blk15.evalR, Function.update_of_ne (ne_of_mem_of_not_mem hL' (List.mem_reverse.1 hb))]
      | _ => rfl
  rw [net15jDR, hL, List.reverse_append, List.reverse_cons, List.map_append, List.map_append, List.prod_append,
    List.prod_append, e _ h1, e _ h2, net15jPreOpR, net15jSufOpR]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Blk15.evalR, Function.update_self,
    mul_assoc]

/-- The widths of the reflected split: the reversed suffix closes `slotPos m + lowW m + pad` strands, the reversed
prefix creates `slotPos m + upW m + pad`. -/
lemma net15jR_fits (m : Fin 5) :
    ChainFitsR J (net15jSuf J m).reverse (slotPos J m + Blk15.lowW J m + net15jPad J m) ∧
      chainWR J (net15jSuf J m).reverse (slotPos J m + Blk15.lowW J m + net15jPad J m) = 0 ∧
      ChainFitsR J (net15jPre J m).reverse 0 ∧
      chainWR J (net15jPre J m).reverse 0 = slotPos J m + Blk15.upW J m + net15jPad J m := by
  obtain ⟨-, hf2, hw2, hf1, hw1, -, -⟩ := net15jD_split (k := ℚ) J m
  have r2 := chainFitsR_reverse J (net15jSuf J m) 0 hf2
  have r1 := chainFitsR_reverse J (net15jPre J m) _ hf1
  rw [hw2] at r2
  rw [hw1] at r1
  exact ⟨r2.1, r2.2, r1.1, r1.2⟩

/-- The reflected prefix of a slot is a word closing its strands. -/
theorem isTLWord_net15jPreOpR (q : kˣ) (c : k) (D : Fin 5 → Module.End k (ModelSpace k)) (m : Fin 5)
    (hD : ∀ m', m' ≠ m → IsTLWord q (Blk15.upW J m') (Blk15.lowW J m') (D m')) :
    IsTLWord q (slotPos J m + Blk15.lowW J m + net15jPad J m) 0 (net15jPreOpR J q c D m) := by
  obtain ⟨hf, hw, -, -⟩ := net15jR_fits J m
  obtain ⟨-, h2⟩ := not_mem_pre_suf J m
  have h := isTLWord_chainR J q c D hf (fun m' hm' =>
    hD m' (ne_of_mem_of_not_mem h2 (List.mem_reverse.1 hm')))
  rwa [hw] at h

/-- The reflected suffix of a slot is a word creating its strands. -/
theorem isTLWord_net15jSufOpR (q : kˣ) (c : k) (D : Fin 5 → Module.End k (ModelSpace k)) (m : Fin 5)
    (hD : ∀ m', m' ≠ m → IsTLWord q (Blk15.upW J m') (Blk15.lowW J m') (D m')) :
    IsTLWord q 0 (slotPos J m + Blk15.upW J m + net15jPad J m) (net15jSufOpR J q c D m) := by
  obtain ⟨-, -, hf, hw⟩ := net15jR_fits J m
  obtain ⟨h1, -⟩ := not_mem_pre_suf J m
  have h := isTLWord_chainR J q c D hf (fun m' hm' =>
    hD m' (ne_of_mem_of_not_mem h1 (List.mem_reverse.1 hm')))
  rwa [hw] at h

/-- The reflected prefix has continuous entries, for the coefficient `a` or `a⁻¹`. -/
theorem entryCont_net15jPreOpR (inv : Bool) (θ₀ : ℝ) (m : Fin 5) {D : ℝ → Fin 5 → Module.End ℂ (ModelSpace ℂ)}
    (hDc : ∀ m', m' ≠ m → ∀ w, EntryCont (Blk15.upW J m' + w) (Blk15.lowW J m' + w) (fun θ => D θ m') θ₀) (w : ℕ) :
    EntryCont (slotPos J m + Blk15.lowW J m + net15jPad J m + w) w
      (fun θ => net15jPreOpR J (qE θ) (crossCoef inv θ) (D θ) m) θ₀ := by
  obtain ⟨hf, hw, -, -⟩ := net15jR_fits J m
  obtain ⟨-, h2⟩ := not_mem_pre_suf J m
  have h := entryCont_chainR J inv θ₀ D hf (fun m' hm' =>
    hDc m' (ne_of_mem_of_not_mem h2 (List.mem_reverse.1 hm'))) w
  rwa [hw, zero_add] at h

/-- The reflected suffix has continuous entries, for the coefficient `a` or `a⁻¹`. -/
theorem entryCont_net15jSufOpR (inv : Bool) (θ₀ : ℝ) (m : Fin 5) {D : ℝ → Fin 5 → Module.End ℂ (ModelSpace ℂ)}
    (hDc : ∀ m', m' ≠ m → ∀ w, EntryCont (Blk15.upW J m' + w) (Blk15.lowW J m' + w) (fun θ => D θ m') θ₀) (w : ℕ) :
    EntryCont w (slotPos J m + Blk15.upW J m + net15jPad J m + w)
      (fun θ => net15jSufOpR J (qE θ) (crossCoef inv θ) (D θ) m) θ₀ := by
  obtain ⟨-, -, hf, hw⟩ := net15jR_fits J m
  obtain ⟨h1, -⟩ := not_mem_pre_suf J m
  have h := entryCont_chainR J inv θ₀ D hf (fun m' hm' =>
    hDc m' (ne_of_mem_of_not_mem h1 (List.mem_reverse.1 hm'))) w
  rwa [hw, zero_add] at h

/-- **The reflected word opened at the slot `m̂`**: a word from the lower legs of the slot to its upper legs. -/
noncomputable def net15jOpenAtR (a : kˣ) (c : k) (D : Fin 5 → Module.End k (ModelSpace k)) (m : Fin 5) :
    Module.End k (ModelSpace k) :=
  midBandOpRect a (slotPos J m) (Blk15.upW J m) (Blk15.lowW J m) (net15jPad J m) (net15jPreOpR J (a ^ 2) c D m)
    (net15jSufOpR J (a ^ 2) c D m)

/-- The reflected opened word is a word from the lower legs of the slot to its upper legs. -/
theorem isTLWord_net15jOpenAtR (a : kˣ) (c : k) (D : Fin 5 → Module.End k (ModelSpace k)) (m : Fin 5)
    (hD : ∀ m', m' ≠ m → IsTLWord (a ^ 2) (Blk15.upW J m') (Blk15.lowW J m') (D m')) :
    IsTLWord (a ^ 2) (Blk15.lowW J m) (Blk15.upW J m) (net15jOpenAtR J a c D m) :=
  midBandOpRect_word a (isTLWord_net15jPreOpR J (a ^ 2) c D m hD) (isTLWord_net15jSufOpR J (a ^ 2) c D m hD)

/-- The reflected opened word has continuous entries, for the coefficient `a` or `a⁻¹`. -/
theorem entryCont_net15jOpenAtR (inv : Bool) (θ₀ : ℝ) (m : Fin 5) {D : ℝ → Fin 5 → Module.End ℂ (ModelSpace ℂ)}
    (hDc : ∀ m', m' ≠ m → ∀ w, EntryCont (Blk15.upW J m' + w) (Blk15.lowW J m' + w) (fun θ => D θ m') θ₀) (w : ℕ) :
    EntryCont (Blk15.lowW J m + w) (Blk15.upW J m + w)
      (fun θ => net15jOpenAtR J (aHalf θ) (crossCoef inv θ) (D θ) m) θ₀ := by
  have hA := entryCont_net15jPreOpR J inv θ₀ m hDc
  have hB := entryCont_net15jSufOpR J inv θ₀ m hDc
  refine (entryCont_midBandOpRect (T := fun θ => net15jPreOpR J (qE θ) (crossCoef inv θ) (D θ) m)
    (B := fun θ => net15jSufOpR J (qE θ) (crossCoef inv θ) (D θ) m) hA hB w).congr fun θ => ?_
  simp only [net15jOpenAtR, aHalf_sq]

/-- **The closed reflected word is a trace against its opened word**, at every slot. -/
theorem closedVal_net15jDR_eq_mtr_openAtR (a : kˣ) (c : k) (D : Fin 5 → Module.End k (ModelSpace k)) (m : Fin 5)
    (hD : ∀ m', m' ≠ m → IsTLWord (a ^ 2) (Blk15.upW J m') (Blk15.lowW J m') (D m'))
    (hn : 1 ≤ Blk15.upW J m) (hm : 1 ≤ Blk15.lowW J m) {Z : Module.End k (ModelSpace k)}
    (hZ : IsTLWord (a ^ 2) (Blk15.upW J m) (Blk15.lowW J m) Z) :
    closedVal (net15jDR J (a ^ 2) c (Function.update D m Z)) =
      mtr (a ^ 2) (Blk15.upW J m) (net15jOpenAtR J a c D m * Z) := by
  rw [net15jDR_split J m]
  exact closedVal_mid_band_eq_mtr_rect a hn hm (isTLWord_net15jPreOpR J (a ^ 2) c D m hD)
    (isTLWord_net15jSufOpR J (a ^ 2) c D m hD) hZ

end reflected

section adjSh

open scoped Classical
open Finsupp

/-- The image of a vector under gluing the head `σ`, read at `τ`: the value at the tail of `τ` when `τ` has the head
`σ`, else `0`. -/
lemma lmapDomain_pre_apply (s : ℕ) (σ τ : ℕ → Bool) (w : ModelSpace k) :
    Finsupp.lmapDomain k k (pre s σ) w τ = if pre s σ (tl s τ) = τ then w (tl s τ) else 0 := by
  rw [Finsupp.lmapDomain_apply]
  split_ifs with h
  · conv_lhs => rw [← h]
    exact Finsupp.mapDomain_apply_of_injective (pre_injective s σ) w (tl s τ)
  · rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨ρ, rfl⟩
    exact h (by rw [tl_pre])

/-- **Translation keeps transposition**: if `T'` is the transpose of `T` up to `c`, the translates are too. -/
lemma Adj.sh {T T' : Module.End k (ModelSpace k)} {c : k} (h : Adj T T' c) (s : ℕ) :
    Adj (Lightlike.TemperleyLieb.sh s T) (Lightlike.TemperleyLieb.sh s T') c := by
  have key : ∀ σ τ : ℕ → Bool, pairB (Lightlike.TemperleyLieb.sh s T (single σ 1)) (single τ 1) =
      c * pairB (single σ 1) (Lightlike.TemperleyLieb.sh s T' (single τ 1)) := by
    intro σ τ
    rw [pairB_comm, pairB_single_left, one_mul, pairB_single_left, one_mul, sh_single, sh_single, one_smul,
      one_smul, lmapDomain_pre_apply, lmapDomain_pre_apply]
    have hh := h (single (tl s σ) 1) (single (tl s τ) 1)
    rw [pairB_comm, pairB_single_left, one_mul, pairB_single_left, one_mul] at hh
    by_cases hst : pre s σ (tl s τ) = τ
    · have hts : pre s τ (tl s σ) = σ := by
        funext j; have := congrFun hst j; simp only [pre, tl] at this ⊢; split_ifs with hj
        · rw [← this]; simp only [hj, ↓reduceIte]
        · congr 1; omega
      simp only [hst, hts, ↓reduceIte]; exact hh
    · have hts : ¬ pre s τ (tl s σ) = σ := by
        intro hts; apply hst
        funext j; have := congrFun hts j; simp only [pre, tl] at this ⊢; split_ifs with hj
        · rw [← this]; simp only [hj, ↓reduceIte]
        · congr 1; omega
      simp only [hst, hts, ↓reduceIte, mul_zero]
  intro x y
  induction x using Finsupp.induction_linear with
  | zero => simp [pairB_zero_left]
  | add x x' hx hx' => rw [map_add, pairB_add_left, hx, hx', pairB_add_left]; ring
  | single σ a =>
    induction y using Finsupp.induction_linear with
    | zero => simp [pairB, map_zero]
    | add y y' hy hy' => rw [map_add, pairB_add_right, pairB_add_right, hy, hy']; ring
    | single τ b =>
      rw [show (single σ a : ModelSpace k) = a • single σ 1 by simp,
        show (single τ b : ModelSpace k) = b • single τ 1 by simp, map_smul, map_smul, pairB_smul_left,
        pairB_smul_right, pairB_smul_left, pairB_smul_right, key]
      ring

end adjSh

section adjChain

variable (J : Finset (Fin 5) → ℕ)

/-- The transposition scalar of a factor: `(-q)^{-i}` for a cap, `(-q)^i` for a cup, `1` for a crossing, `d m` for the
slot `m̂`. -/
noncomputable def Blk15.adjScal (q : kˣ) (d : Fin 5 → k) : Blk15 → k
  | .cap _ i => ((-(q : k)) ^ i)⁻¹
  | .cup _ i => (-(q : k)) ^ i
  | .cross _ _ _ => 1
  | .slot m => d m

/-- **A factor is transposed to its reflection**, at `q = a²` with a crossing coefficient `c` satisfying the
Temperley–Lieb relation of `a`, given the transposition of the operator in its slot. -/
lemma adj_evalQ_evalR (a : kˣ) {c : k} (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a))
    (D D' : Fin 5 → Module.End k (ModelSpace k)) (d : Fin 5 → k) (hD : ∀ m, Adj (D m) (D' m) (d m)) (b : Blk15) :
    Adj (Blk15.evalQ J (a ^ 2) c D b) (Blk15.evalR J (a ^ 2) c D' b) (b.adjScal (a ^ 2) d) := by
  have hq : (-(((a ^ 2 : kˣ) : k))) ≠ 0 := neg_ne_zero.mpr (Units.ne_zero _)
  have he : (modelE (a ^ 2) : ℕ → Module.End k (ModelSpace k)) = eA a := rfl
  cases b with
  | cap l i =>
    have h : Adj (nestCup (a ^ 2) l i : Module.End k (ModelSpace k)) (nestCap (a ^ 2) l i) ((-((a ^ 2 : kˣ) : k)) ^ i) :=
      fun x y => pairB_nestCup (a ^ 2) l i x y
    exact h.symm (pow_ne_zero _ hq)
  | cup l i => exact fun x y => pairB_nestCup (a ^ 2) l i x y
  | cross s m n =>
    simp only [Blk15.evalQ, Blk15.evalR, Blk15.adjScal, he]
    exact adj_bundleX_gen hTL s m n
  | slot m => exact Adj.sh (hD m) (slotPos J m)

/-- The transposition scalar of a product of factors. -/
noncomputable def chainAdjScal (q : kˣ) (d : Fin 5 → k) : List Blk15 → k
  | [] => 1
  | b :: L => b.adjScal q d * chainAdjScal q d L

/-- **A product of factors is transposed to the reversed product of their reflections.** -/
theorem adj_chainQ_chainR (a : kˣ) {c : k} (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a))
    (D D' : Fin 5 → Module.End k (ModelSpace k)) (d : Fin 5 → k) (hD : ∀ m, Adj (D m) (D' m) (d m)) :
    ∀ L : List Blk15, Adj ((L.map (Blk15.evalQ J (a ^ 2) c D)).prod) ((L.reverse.map (Blk15.evalR J (a ^ 2) c D')).prod)
      (chainAdjScal (a ^ 2) d L)
  | [] => by simpa [chainAdjScal] using Adj.one
  | b :: L => by
    rw [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.prod_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, chainAdjScal]
    exact (adj_evalQ_evalR J a hTL D D' d hD b).mul (adj_chainQ_chainR a hTL D D' d hD L)

/-- **The closed value of the slotted word is that of its vertical reflection**, times the transposition scalar. -/
theorem closedVal_net15jDQ_eq_R (a : kˣ) {c : k} (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a))
    (D D' : Fin 5 → Module.End k (ModelSpace k)) (d : Fin 5 → k) (hD : ∀ m, Adj (D m) (D' m) (d m)) :
    closedVal (net15jDQ J (a ^ 2) c D) = chainAdjScal (a ^ 2) d (net15jShape J) * closedVal (net15jDR J (a ^ 2) c D') := by
  have h := adj_chainQ_chainR J a hTL D D' d hD (net15jShape J) (vac k) (vac k)
  simp only [closedVal, net15jDQ, net15jDR]
  rw [← pairB_vac, h, pairB_comm, pairB_vac]

end adjChain

section dumbScal

variable (J : Finset (Fin 5) → ℕ)

/-- **The transposition scalar of the 15j shape with channel dumbbells is `1`**: the powers of `-q` of its caps and
cups and of its dumbbells (`(-q)^{j_m - i_m}`, half the change of strands in the slot) cancel, the network being
closed. -/
theorem chainAdjScal_dumb (q : kˣ) (i j : Fin 5 → ℕ)
    (he : ∀ m, (slotLow J m).1 + (slotLow J m).2 - 2 * i m = (slotUp J m).1 + (slotUp J m).2 - 2 * j m)
    (hi : ∀ m, 2 * i m ≤ (slotLow J m).1 + (slotLow J m).2) (hj : ∀ m, 2 * j m ≤ (slotUp J m).1 + (slotUp J m).2) :
    chainAdjScal q (fun m => (-(q : k)) ^ j m * ((-(q : k)) ^ i m)⁻¹) (net15jShape J) = 1 := by
  have hx : (-(q : k)) ≠ 0 := neg_ne_zero.mpr (Units.ne_zero _)
  have e0 : J {1, 2, 4} + J {2, 3, 4} - 2 * i 0 = J {1, 2, 3} + J {1, 3, 4} - 2 * j 0 := he 0
  have i0 : 2 * i 0 ≤ J {1, 2, 4} + J {2, 3, 4} := hi 0
  have j0 : 2 * j 0 ≤ J {1, 2, 3} + J {1, 3, 4} := hj 0
  have e1 : J {2, 3, 4} + J {0, 2, 4} - 2 * i 1 = J {0, 3, 4} + J {0, 2, 3} - 2 * j 1 := he 1
  have i1 : 2 * i 1 ≤ J {2, 3, 4} + J {0, 2, 4} := hi 1
  have j1 : 2 * j 1 ≤ J {0, 3, 4} + J {0, 2, 3} := hj 1
  have e2 : J {0, 1, 4} + J {1, 3, 4} - 2 * i 2 = J {0, 1, 3} + J {0, 3, 4} - 2 * j 2 := he 2
  have i2 : 2 * i 2 ≤ J {0, 1, 4} + J {1, 3, 4} := hi 2
  have j2 : 2 * j 2 ≤ J {0, 1, 3} + J {0, 3, 4} := hj 2
  have e3 : J {1, 2, 4} + J {0, 1, 4} - 2 * i 3 = J {0, 2, 4} + J {0, 1, 2} - 2 * j 3 := he 3
  have i3 : 2 * i 3 ≤ J {1, 2, 4} + J {0, 1, 4} := hi 3
  have j3 : 2 * j 3 ≤ J {0, 2, 4} + J {0, 1, 2} := hj 3
  have e4 : J {0, 1, 3} + J {1, 2, 3} - 2 * i 4 = J {0, 1, 2} + J {0, 2, 3} - 2 * j 4 := he 4
  have i4 : 2 * i 4 ≤ J {0, 1, 3} + J {1, 2, 3} := hi 4
  have j4 : 2 * j 4 ≤ J {0, 1, 2} + J {0, 2, 3} := hj 4
  simp only [net15jShape, chainAdjScal, Blk15.adjScal, mul_one]
  simp only [← zpow_natCast, ← zpow_neg, ← zpow_add₀ hx, one_mul]
  convert zpow_zero (-(q : k)) using 2
  omega

end dumbScal

section dumbRefl

variable (J : Finset (Fin 5) → ℕ)

/-- A channel dumbbell is transposed to the dumbbell of the same channels with the legs exchanged, up to
`(-q)^j (-q)^{-i}`. -/
lemma adj_chanDumb (q : kˣ) (m : Fin 5) (i j : ℕ) :
    Adj (Vop q (slotUp J m).1 (slotUp J m).2 j * Wop q (slotLow J m).1 (slotLow J m).2 i : Module.End k (ModelSpace k))
      (Vop q (slotLow J m).1 (slotLow J m).2 i * Wop q (slotUp J m).1 (slotUp J m).2 j)
      ((-(q : k)) ^ j * ((-(q : k)) ^ i)⁻¹) := by
  have hq : (-(q : k)) ≠ 0 := neg_ne_zero.mpr (Units.ne_zero _)
  have hV := adj_sh_Vop (k := k) q 0 (slotUp J m).1 (slotUp J m).2 j
  have hVl := adj_sh_Vop (k := k) q 0 (slotLow J m).1 (slotLow J m).2 i
  simp only [sh_zero_left] at hV hVl
  exact hV.mul (hVl.symm (pow_ne_zero _ hq))

/-- **The 15j network with channel dumbbells has the closed value of its vertical reflection** with the dumbbells of
the same channels, legs exchanged, at `q = a²` and a crossing coefficient satisfying the Temperley–Lieb relation of
`a`. -/
theorem closedVal_net15jDQ_chan_eq_R (a : kˣ) {c : k} (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a))
    (i j : Fin 5 → ℕ)
    (he : ∀ m, (slotLow J m).1 + (slotLow J m).2 - 2 * i m = (slotUp J m).1 + (slotUp J m).2 - 2 * j m)
    (hi : ∀ m, 2 * i m ≤ (slotLow J m).1 + (slotLow J m).2) (hj : ∀ m, 2 * j m ≤ (slotUp J m).1 + (slotUp J m).2) :
    closedVal (net15jDQ J (a ^ 2) c (fun m => Vop (a ^ 2) (slotUp J m).1 (slotUp J m).2 (j m) *
        Wop (a ^ 2) (slotLow J m).1 (slotLow J m).2 (i m))) =
      closedVal (net15jDR J (a ^ 2) c (fun m => Vop (a ^ 2) (slotLow J m).1 (slotLow J m).2 (i m) *
        Wop (a ^ 2) (slotUp J m).1 (slotUp J m).2 (j m))) := by
  rw [closedVal_net15jDQ_eq_R J a hTL _ _ _ (fun m => adj_chanDumb J (a ^ 2) m (i m) (j m)),
    chainAdjScal_dumb J (a ^ 2) i j he hi hj, one_mul]

end dumbRefl

section rootR

variable (J : Finset (Fin 5) → ℕ)

/-- The two sides of the reflected word at the slot `m̂`, as words and continuous families. -/
theorem net15jDR_split_root (inv : Bool) (θ₀ : ℝ) (m : Fin 5) {D : ℝ → Fin 5 → Module.End ℂ (ModelSpace ℂ)}
    (hD : ∀ θ m', m' ≠ m → IsTLWord (qE θ) (Blk15.upW J m') (Blk15.lowW J m') (D θ m'))
    (hDc : ∀ m', m' ≠ m → ∀ w, EntryCont (Blk15.upW J m' + w) (Blk15.lowW J m' + w) (fun θ => D θ m') θ₀) :
    ∃ A B : ℝ → Module.End ℂ (ModelSpace ℂ), ∃ t : ℕ,
      (∀ θ X, net15jDR J (qE θ) (crossCoef inv θ) (Function.update (D θ) m X) = A θ * sh (slotPos J m) X * B θ) ∧
      (∀ θ, IsTLWord (qE θ) (slotPos J m + Blk15.lowW J m + t) 0 (A θ)) ∧
      (∀ θ, IsTLWord (qE θ) 0 (slotPos J m + Blk15.upW J m + t) (B θ)) ∧
      (∀ w, EntryCont (slotPos J m + Blk15.lowW J m + t + w) w A θ₀) ∧
      (∀ w, EntryCont w (slotPos J m + Blk15.upW J m + t + w) B θ₀) :=
  ⟨fun θ => net15jPreOpR J (qE θ) (crossCoef inv θ) (D θ) m, fun θ => net15jSufOpR J (qE θ) (crossCoef inv θ) (D θ) m,
    net15jPad J m, fun _ X => net15jDR_split J m _ _ _ X,
    fun θ => isTLWord_net15jPreOpR J _ _ _ m (hD θ), fun θ => isTLWord_net15jSufOpR J _ _ _ m (hD θ),
    entryCont_net15jPreOpR J inv θ₀ m hDc, entryCont_net15jSufOpR J inv θ₀ m hDc⟩

/-- **Fusion in place at the upper legs of a slot of the reflected word** (where the slot operator starts), for the
coefficient `a` or `a⁻¹` and every leg colour. -/
theorem closedVal_net15jDR_slot_Qup_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (inv : Bool)
    (m : Fin 5) {D : ℝ → Fin 5 → Module.End ℂ (ModelSpace ℂ)}
    (hD : ∀ θ m', m' ≠ m → IsTLWord (qE θ) (Blk15.upW J m') (Blk15.lowW J m') (D θ m'))
    (hDc : ∀ m', m' ≠ m → ∀ w, EntryCont (Blk15.upW J m' + w) (Blk15.lowW J m' + w) (fun θ => D θ m') θ₀)
    (hc' : (slotUp J m).1 ≤ r - 2) (hd' : (slotUp J m).2 ≤ r - 2) {Z : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hZ : ∀ θ, IsTLWord (qE θ) (Blk15.upW J m) (Blk15.lowW J m) (Z θ))
    (hZc : ∀ w, EntryCont (Blk15.upW J m + w) (Blk15.lowW J m + w) Z θ₀) :
    closedVal (net15jDR J (qE θ₀) (crossCoef inv θ₀)
        (Function.update (D θ₀) m (Z θ₀ * Qab (qE θ₀) (slotUp J m).1 (slotUp J m).2))) =
      ∑ i ∈ chanR r (slotUp J m).1 (slotUp J m).2, (kapRec (qE θ₀) (slotUp J m).1 (slotUp J m).2 i)⁻¹ *
        closedVal (net15jDR J (qE θ₀) (crossCoef inv θ₀) (Function.update (D θ₀) m
          (Z θ₀ * (Vop (qE θ₀) (slotUp J m).1 (slotUp J m).2 i * Wop (qE θ₀) (slotUp J m).1 (slotUp J m).2 i)))) := by
  obtain ⟨A, B, t, heq, hA, hB, hAc, hBc⟩ := net15jDR_split_root J inv θ₀ m hD hDc
  by_cases h0 : (slotUp J m).1 = 0 ∨ (slotUp J m).2 = 0
  · have key := closedVal_mid_band_Qab_zero_leg hθ₀ hr (s := slotPos J m) h0 hc' hd'
      (T := A θ₀ * sh (slotPos J m) (Z θ₀)) (B := B θ₀)
    simp only [heq, sh_mul, mul_assoc] at key ⊢
    exact key
  · have hT : ∀ θ, IsTLWord (qE θ) (slotPos J m + ((slotUp J m).1 + (slotUp J m).2) + t) 0
        (A θ * sh (slotPos J m) (Z θ)) := fun θ =>
      (hA θ).mul (IsTLWord.cast_counts (((hZ θ).sh (slotPos J m)).widen t) (by simp only [Blk15.upW]; omega)
        (by omega))
    have hTc : ∀ w, EntryCont (slotPos J m + ((slotUp J m).1 + (slotUp J m).2) + t + w) w
        (fun θ => A θ * sh (slotPos J m) (Z θ)) θ₀ := fun w =>
      (hAc w).mul (((hZc (t + w)).sh (slotPos J m)).cast_counts (by simp only [Blk15.upW]; omega) (by omega))
    have key := closedVal_mid_band_Qab_root hθ₀ hr (s := slotPos J m) (t := t) (by omega) (by omega) hc' hd' hT hB
      hTc hBc
    simp only [heq, sh_mul, mul_assoc] at key ⊢
    exact key

/-- **Fusion in place at the lower legs of a slot of the reflected word** (where the slot operator ends), for the
coefficient `a` or `a⁻¹` and every leg colour. -/
theorem closedVal_net15jDR_slot_Qlow_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (inv : Bool)
    (m : Fin 5) {D : ℝ → Fin 5 → Module.End ℂ (ModelSpace ℂ)}
    (hD : ∀ θ m', m' ≠ m → IsTLWord (qE θ) (Blk15.upW J m') (Blk15.lowW J m') (D θ m'))
    (hDc : ∀ m', m' ≠ m → ∀ w, EntryCont (Blk15.upW J m' + w) (Blk15.lowW J m' + w) (fun θ => D θ m') θ₀)
    (ha' : (slotLow J m).1 ≤ r - 2) (hb' : (slotLow J m).2 ≤ r - 2) {Z : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hZ : ∀ θ, IsTLWord (qE θ) (Blk15.upW J m) (Blk15.lowW J m) (Z θ))
    (hZc : ∀ w, EntryCont (Blk15.upW J m + w) (Blk15.lowW J m + w) Z θ₀) :
    closedVal (net15jDR J (qE θ₀) (crossCoef inv θ₀)
        (Function.update (D θ₀) m (Qab (qE θ₀) (slotLow J m).1 (slotLow J m).2 * Z θ₀))) =
      ∑ j ∈ chanR r (slotLow J m).1 (slotLow J m).2, (kapRec (qE θ₀) (slotLow J m).1 (slotLow J m).2 j)⁻¹ *
        closedVal (net15jDR J (qE θ₀) (crossCoef inv θ₀) (Function.update (D θ₀) m
          (Vop (qE θ₀) (slotLow J m).1 (slotLow J m).2 j * Wop (qE θ₀) (slotLow J m).1 (slotLow J m).2 j * Z θ₀))) := by
  obtain ⟨A, B, t, heq, hA, hB, hAc, hBc⟩ := net15jDR_split_root J inv θ₀ m hD hDc
  by_cases h0 : (slotLow J m).1 = 0 ∨ (slotLow J m).2 = 0
  · have key := closedVal_mid_band_Qab_zero_leg hθ₀ hr (s := slotPos J m) h0 ha' hb'
      (T := A θ₀) (B := sh (slotPos J m) (Z θ₀) * B θ₀)
    simp only [heq, sh_mul, mul_assoc] at key ⊢
    exact key
  · have hB' : ∀ θ, IsTLWord (qE θ) 0 (slotPos J m + ((slotLow J m).1 + (slotLow J m).2) + t)
        (sh (slotPos J m) (Z θ) * B θ) := fun θ =>
      (IsTLWord.cast_counts (((hZ θ).sh (slotPos J m)).widen t) (by omega) (by simp only [Blk15.lowW]; omega)).mul
        (hB θ)
    have hBc' : ∀ w, EntryCont w (slotPos J m + ((slotLow J m).1 + (slotLow J m).2) + t + w)
        (fun θ => sh (slotPos J m) (Z θ) * B θ) θ₀ := fun w =>
      (((hZc (t + w)).sh (slotPos J m)).cast_counts (by omega) (by simp only [Blk15.lowW]; omega)).mul (hBc w)
    have key := closedVal_mid_band_Qab_root hθ₀ hr (s := slotPos J m) (t := t) (by omega) (by omega) ha' hb' hA hB'
      hAc hBc'
    simp only [heq, sh_mul, mul_assoc] at key ⊢
    exact key

/-- **Gluing at any slot of the reflected word**, for the coefficient `a` or `a⁻¹` and every leg colour: the slot goes
from the upper legs `(c, d)` to the lower legs `(a, b)`. -/
theorem closedVal_net15jDR_slot_glue_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (inv : Bool)
    (m : Fin 5) {D : ℝ → Fin 5 → Module.End ℂ (ModelSpace ℂ)}
    (hD : ∀ θ m', m' ≠ m → IsTLWord (qE θ) (Blk15.upW J m') (Blk15.lowW J m') (D θ m'))
    (hDc : ∀ m', m' ≠ m → ∀ w, EntryCont (Blk15.upW J m' + w) (Blk15.lowW J m' + w) (fun θ => D θ m') θ₀)
    (ha' : (slotLow J m).1 ≤ r - 2) (hb' : (slotLow J m).2 ≤ r - 2)
    (hc' : (slotUp J m).1 ≤ r - 2) (hd' : (slotUp J m).2 ≤ r - 2) {X : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hX : ∀ θ, IsTLWord (qE θ) (Blk15.upW J m) (Blk15.lowW J m) (X θ))
    (hXc : ∀ w, EntryCont (Blk15.upW J m + w) (Blk15.lowW J m + w) X θ₀) (x : ℕ → ℂ)
    (hS : ∀ i ∈ chanR r (slotUp J m).1 (slotUp J m).2, ∀ j ∈ chanR r (slotLow J m).1 (slotLow J m).2,
      Wop (qE θ₀) (slotLow J m).1 (slotLow J m).2 j * X θ₀ * Vop (qE θ₀) (slotUp J m).1 (slotUp J m).2 i =
        if (slotUp J m).1 + (slotUp J m).2 - 2 * i = (slotLow J m).1 + (slotLow J m).2 - 2 * j then
          x i • jwAt (qE θ₀) 0 ((slotUp J m).1 + (slotUp J m).2 - 2 * i) else 0) :
    closedVal (net15jDR J (qE θ₀) (crossCoef inv θ₀) (Function.update (D θ₀) m
        (Qab (qE θ₀) (slotLow J m).1 (slotLow J m).2 * X θ₀ * Qab (qE θ₀) (slotUp J m).1 (slotUp J m).2))) =
      ∑ i ∈ chanR r (slotUp J m).1 (slotUp J m).2, ∑ j ∈ chanR r (slotLow J m).1 (slotLow J m).2,
        if (slotUp J m).1 + (slotUp J m).2 - 2 * i = (slotLow J m).1 + (slotLow J m).2 - 2 * j then
          (kapRec (qE θ₀) (slotLow J m).1 (slotLow J m).2 j)⁻¹ * (kapRec (qE θ₀) (slotUp J m).1 (slotUp J m).2 i)⁻¹ *
            x i * closedVal (net15jDR J (qE θ₀) (crossCoef inv θ₀) (Function.update (D θ₀) m
              (Vop (qE θ₀) (slotLow J m).1 (slotLow J m).2 j * Wop (qE θ₀) (slotUp J m).1 (slotUp J m).2 i)))
        else 0 := by
  have hdc : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  obtain ⟨A, B, t, heq, -⟩ := net15jDR_split_root J inv θ₀ m hD hDc
  refine cut_of_fusion_fun (qE θ₀) _ _ _ _ _ _ ?_
    (fun Y => closedVal (net15jDR J (qE θ₀) (crossCoef inv θ₀) (Function.update (D θ₀) m Y))) ?_ (X θ₀) x ?_ ?_ hS
  · intro j hj t ht
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    exact hdc t (by omega)
  · intro z Y
    simp only [heq, sh_smul, mul_smul_comm, smul_mul_assoc, closedVal_smul]
  · exact closedVal_net15jDR_slot_Qup_root J hθ₀ hr inv m hD hDc hc' hd'
      (Z := fun θ => Qab (qE θ) (slotLow J m).1 (slotLow J m).2 * X θ)
      (fun θ => (isTLWord_of_mem (Qab_mem _ _ _)).mul (hX θ))
      (fun w => (entryCont_Qab (N := Blk15.lowW J m + w) (by simp only [Blk15.lowW]; omega) θ₀
        (fun j hj => hdc j (by have := max_le ha' hb'; omega))).mul (hXc w))
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    have hia : i ≤ (slotUp J m).1 := by have := min_le_left (slotUp J m).1 (slotUp J m).2; omega
    have hib : i ≤ (slotUp J m).2 := by have := min_le_right (slotUp J m).1 (slotUp J m).2; omega
    exact closedVal_net15jDR_slot_Qlow_root J hθ₀ hr inv m hD hDc ha' hb'
      (Z := fun θ => X θ * (Vop (qE θ) (slotUp J m).1 (slotUp J m).2 i * Wop (qE θ) (slotUp J m).1 (slotUp J m).2 i))
      (fun θ => (hX θ).mul (isTLWord_Vop_mul_Wop (qE θ) hia hib))
      (fun w => (hXc w).mul (entryCont_Vop_mul_Wop θ₀ (N := r - 1) hia hib (by omega) (by omega) (by omega) hdc w))

/-- **The reflected opened word represents the reflected network**: its channel between a dual vertex of the upper
legs and a vertex of the lower legs is the reflected network with that channel's reflected dumbbell in the slot. -/
theorem mtr_Wop_net15jOpenAtR_Vop (a : kˣ) (c : k) (D : Fin 5 → Module.End k (ModelSpace k)) (m : Fin 5)
    (hD : ∀ m', m' ≠ m → IsTLWord (a ^ 2) (Blk15.upW J m') (Blk15.lowW J m') (D m'))
    {x y u v i j : ℕ} (hlow : Blk15.lowW J m = x + y) (hup : Blk15.upW J m = u + v) (hn : 1 ≤ u + v)
    (hm : 1 ≤ x + y) (hix : i ≤ x) (hiy : i ≤ y) (hju : j ≤ u) (hjv : j ≤ v) (he : x + y - 2 * i = u + v - 2 * j) :
    mtr (a ^ 2) (x + y - 2 * i) (Wop (a ^ 2) u v j * net15jOpenAtR J a c D m * Vop (a ^ 2) x y i) =
      closedVal (net15jDR J (a ^ 2) c (Function.update D m (Vop (a ^ 2) x y i * Wop (a ^ 2) u v j))) := by
  have hO := isTLWord_net15jOpenAtR J a c D m hD
  rw [hup, hlow] at hO
  have hV := isTLWord_sh_Vop (k := k) (a ^ 2) (p := 0) (m := x + y - 2 * i) hix hiy (by omega)
  have hW := isTLWord_sh_Wop (k := k) (a ^ 2) (p := 0) (m := u + v - 2 * j) hju hjv (by omega)
  rw [Lightlike.TemperleyLieb.sh_zero_left] at hV hW
  have hV' : IsTLWord (a ^ 2) (x + y - 2 * i) (x + y) (Vop (a ^ 2) x y i) := hV.cast_counts rfl (by omega)
  have hW' : IsTLWord (a ^ 2) (u + v) (x + y - 2 * i) (Wop (a ^ 2) u v j) := hW.cast_counts (by omega) he.symm
  have hZ : IsTLWord (a ^ 2) (Blk15.upW J m) (Blk15.lowW J m) (Vop (a ^ 2) x y i * Wop (a ^ 2) u v j) := by
    rw [hup, hlow]; exact hV'.mul hW'
  rw [closedVal_net15jDR_eq_mtr_openAtR J a c D m hD (by omega) (by omega) hZ, hup]
  calc mtr (a ^ 2) (x + y - 2 * i) (Wop (a ^ 2) u v j * net15jOpenAtR J a c D m * Vop (a ^ 2) x y i)
      = mtr (a ^ 2) (x + y) (Vop (a ^ 2) x y i * (Wop (a ^ 2) u v j * net15jOpenAtR J a c D m)) :=
        mtr_mul_comm_word (a ^ 2) (hW'.mul hO) hV'
    _ = mtr (a ^ 2) (x + y) (Vop (a ^ 2) x y i * Wop (a ^ 2) u v j * net15jOpenAtR J a c D m) := by rw [mul_assoc]
    _ = mtr (a ^ 2) (u + v) (net15jOpenAtR J a c D m * (Vop (a ^ 2) x y i * Wop (a ^ 2) u v j)) :=
        mtr_mul_comm_word (a ^ 2) (hV'.mul hW') hO

end rootR

end Lightlike.TV
