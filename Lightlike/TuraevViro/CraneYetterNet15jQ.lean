import Lightlike.TuraevViro.GlobalJoinCut
import Lightlike.TuraevViro.Star33InvertedCut

/-!
# The slotted 15j word with any crossing coefficient

The slotted 15j word `net15jD a J D` is the product of its factors (`net15jD_eq_shape`), and the crossing coefficient
`a` enters only through its two band crossings; the rest depends on `q = a²`. Here the factors are evaluated at any `q`
and any crossing coefficient `c` (`Blk15.evalQ`, `net15jDQ`), with `net15jD a = net15jDQ (a²) a` as the special case
(`net15jD_eq_net15jDQ`). At `c = a⁻¹` this is the mirror image of the network at the same `q`, whose closed value is the
complex conjugate (`conj_closedVal_net15j_eq_mirror`): the network of a 4-simplex of the other orientation, glued into a
word at a common `q`.

A fitting product of factors is a word for every coefficient (`isTLWord_chainQ`), with continuous entries in the angle
for the coefficients `a` and `a⁻¹` at `a = e^{iθ/2}` (`entryCont_chainQ`), and the word splits at every slot
(`net15jDQ_split`, `net15jDQ_split_root`) as in the case `c = a`.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

section evalQ

variable (J : Finset (Fin 5) → ℕ)

/-- The operator of a factor at `q` with the crossing coefficient `c`, with `D m` in the slot `m̂` at its position. -/
noncomputable def Blk15.evalQ (q : kˣ) (c : k) (D : Fin 5 → Module.End k (ModelSpace k)) :
    Blk15 → Module.End k (ModelSpace k)
  | .cap l i => nestCap q l i
  | .cup l i => nestCup q l i
  | .cross s m n => bundleX c (modelE q) s m n
  | .slot m => sh (slotPos J m) (D m)

/-- The factors at `q = a²` with the coefficient `a` are those of `Blk15.eval`. -/
lemma Blk15.eval_eq_evalQ (a : kˣ) (D : Fin 5 → Module.End k (ModelSpace k)) (b : Blk15) :
    Blk15.eval J a D b = Blk15.evalQ J (a ^ 2) (a : k) D b := by
  cases b <;> rfl

/-- **The slotted 15j word at `q` with the crossing coefficient `c`.** -/
noncomputable def net15jDQ (q : kˣ) (c : k) (D : Fin 5 → Module.End k (ModelSpace k)) : Module.End k (ModelSpace k) :=
  ((net15jShape J).map (Blk15.evalQ J q c D)).prod

/-- The slotted word `net15jD a` is the case `q = a²`, `c = a`. -/
theorem net15jD_eq_net15jDQ (a : kˣ) (D : Fin 5 → Module.End k (ModelSpace k)) :
    net15jD a J D = net15jDQ J (a ^ 2) (a : k) D := by
  rw [net15jD_eq_shape, net15jDQ]
  congr 1

/-- **A fitting product of factors is a word** for every crossing coefficient. -/
theorem isTLWord_chainQ (q : kˣ) (c : k) (D : Fin 5 → Module.End k (ModelSpace k)) {L : List Blk15} {w : ℕ}
    (hL : ChainFits J L w)
    (hD : ∀ m, Blk15.slot m ∈ L → IsTLWord q (Blk15.lowW J m) (Blk15.upW J m) (D m)) :
    IsTLWord q w (chainW J L w) ((L.map (Blk15.evalQ J q c D)).prod) := by
  induction L with
  | nil => simpa [chainW] using IsTLWord.one (q := q) w
  | cons b L ih =>
    obtain ⟨hL, hb⟩ := hL
    have ih' := ih hL (fun m hm => hD m (List.mem_cons_of_mem _ hm))
    rw [List.map_cons, List.prod_cons]
    refine IsTLWord.mul ?_ ih'
    cases b with
    | cap l i =>
      simp only [Blk15.Fits] at hb
      exact IsTLWord.cast_counts (isTLWord_nestCap q (l := l) (m := chainW J L w - 2 * i) (by omega) i) (by omega) rfl
    | cup l i => exact isTLWord_nestCup q hb i
    | cross s m n => exact isTLWord_bundleX_coef q c hb
    | slot m =>
      simp only [Blk15.Fits] at hb
      have h := ((hD m List.mem_cons_self).sh (slotPos J m)).widen (chainW J L w - slotPos J m - Blk15.lowW J m)
      exact IsTLWord.cast_counts h (by omega) (by simp only [chainW, Blk15.outW]; omega)

/-- The crossing coefficient `a` or `a⁻¹` at `a = e^{iθ/2}`. -/
noncomputable def crossCoef (inv : Bool) (θ : ℝ) : ℂ := if inv then (((aHalf θ)⁻¹ : ℂˣ) : ℂ) else ((aHalf θ : ℂˣ) : ℂ)

/-- **A fitting product of factors is entrywise continuous** in the angle, for the crossing coefficient `a` or `a⁻¹`. -/
theorem entryCont_chainQ (inv : Bool) (θ₀ : ℝ) (D : ℝ → Fin 5 → Module.End ℂ (ModelSpace ℂ)) {L : List Blk15}
    {w : ℕ} (hL : ChainFits J L w)
    (hD : ∀ m, Blk15.slot m ∈ L → ∀ w', EntryCont (Blk15.lowW J m + w') (Blk15.upW J m + w') (fun θ => D θ m) θ₀) :
    ∀ w', EntryCont (w + w') (chainW J L w + w')
      (fun θ => (L.map (Blk15.evalQ J (qE θ) (crossCoef inv θ) (D θ))).prod) θ₀ := by
  induction L with
  | nil => intro w'; simpa [chainW] using EntryCont.one (w + w') θ₀
  | cons b L ih =>
    obtain ⟨hL, hb⟩ := hL
    intro w'
    have ih' := ih hL (fun m hm => hD m (List.mem_cons_of_mem _ hm)) w'
    simp only [List.map_cons, List.prod_cons]
    refine EntryCont.mul ?_ ih'
    cases b with
    | cap l i =>
      simp only [Blk15.Fits] at hb
      have h := entryCont_nestCap (l := l) θ₀ i (chainW J L w + w') (by omega)
      exact h.cast_counts rfl (by simp only [chainW, Blk15.outW]; omega)
    | cup l i =>
      have h := entryCont_nestCup (c := chainW J L w + w') (l := l) (by simp only [Blk15.Fits] at hb; omega) θ₀ i
      exact h.cast_counts rfl (by simp only [chainW, Blk15.outW]; omega)
    | cross s m n =>
      simp only [Blk15.Fits] at hb
      cases inv
      · have h := entryCont_bundleX (N := chainW J L w + w') θ₀ s m n (by omega)
        refine (h.congr fun θ => ?_).cast_counts rfl (by simp only [chainW, Blk15.outW])
        have he : eA (aHalf θ) = (modelE (qE θ) : ℕ → Module.End ℂ (ModelSpace ℂ)) := by
          funext j; simp only [eA, aHalf_sq]
        simp only [Blk15.evalQ, crossCoef, Bool.false_eq_true, ↓reduceIte, he]
      · have h := entryCont_bundleX_inv (N := chainW J L w + w') θ₀ s m n (by omega)
        refine (h.congr fun θ => ?_).cast_counts rfl (by simp only [chainW, Blk15.outW])
        simp only [Blk15.evalQ, crossCoef, ↓reduceIte]
    | slot m =>
      simp only [Blk15.Fits] at hb
      have h := (hD m List.mem_cons_self (chainW J L w - slotPos J m - Blk15.lowW J m + w')).sh (slotPos J m)
      exact h.cast_counts (by omega) (by simp only [chainW, Blk15.outW]; omega)

end evalQ

section splitQ

variable (J : Finset (Fin 5) → ℕ)

/-- **The slotted word split at any slot**, for every crossing coefficient. -/
theorem net15jDQ_split (m : Fin 5) (q : kˣ) (c : k) (D : Fin 5 → Module.End k (ModelSpace k))
    (X : Module.End k (ModelSpace k)) :
    net15jDQ J q c (Function.update D m X) = ((net15jPre J m).map (Blk15.evalQ J q c D)).prod * sh (slotPos J m) X *
      ((net15jSuf J m).map (Blk15.evalQ J q c D)).prod := by
  obtain ⟨h1, h2⟩ := not_mem_pre_suf J m
  have hL := net15jShape_eq_pre_suf J m
  have e : ∀ L : List Blk15, some m ∉ L.map Blk15.slotOf →
      L.map (Blk15.evalQ J q c (Function.update D m X)) = L.map (Blk15.evalQ J q c D) := fun L hL' =>
    List.map_congr_left fun b hb => by
      cases b with
      | slot m' => simp only [Blk15.evalQ, Function.update_of_ne (ne_of_mem_of_not_mem hL' hb)]
      | _ => rfl
  rw [net15jDQ, hL, List.map_append, List.map_cons, List.prod_append, List.prod_cons, e _ h1, e _ h2, ← mul_assoc]
  simp only [Blk15.evalQ, Function.update_self]

/-- The product of the factors before the slot `m̂`, at `q` with the crossing coefficient `c`. -/
noncomputable def net15jPreOpQ (q : kˣ) (c : k) (D : Fin 5 → Module.End k (ModelSpace k)) (m : Fin 5) :
    Module.End k (ModelSpace k) :=
  ((net15jPre J m).map (Blk15.evalQ J q c D)).prod

/-- The product of the factors after the slot `m̂`, at `q` with the crossing coefficient `c`. -/
noncomputable def net15jSufOpQ (q : kˣ) (c : k) (D : Fin 5 → Module.End k (ModelSpace k)) (m : Fin 5) :
    Module.End k (ModelSpace k) :=
  ((net15jSuf J m).map (Blk15.evalQ J q c D)).prod

/-- The prefix of a slot is a word closing its strands, for every crossing coefficient. -/
theorem isTLWord_net15jPreOpQ (q : kˣ) (c : k) (D : Fin 5 → Module.End k (ModelSpace k)) (m : Fin 5)
    (hD : ∀ m', m' ≠ m → IsTLWord q (Blk15.lowW J m') (Blk15.upW J m') (D m')) :
    IsTLWord q (slotPos J m + Blk15.upW J m + net15jPad J m) 0 (net15jPreOpQ J q c D m) := by
  obtain ⟨-, -, -, hf1, hw1, h1, -⟩ := net15jD_split (k := k) J m
  have h := isTLWord_chainQ J q c D hf1 (fun m' hm' => hD m' (h1 m' hm'))
  rwa [hw1] at h

/-- The suffix of a slot is a word creating its strands, for every crossing coefficient. -/
theorem isTLWord_net15jSufOpQ (q : kˣ) (c : k) (D : Fin 5 → Module.End k (ModelSpace k)) (m : Fin 5)
    (hD : ∀ m', m' ≠ m → IsTLWord q (Blk15.lowW J m') (Blk15.upW J m') (D m')) :
    IsTLWord q 0 (slotPos J m + Blk15.lowW J m + net15jPad J m) (net15jSufOpQ J q c D m) := by
  obtain ⟨-, hf2, hw2, -, -, -, h2⟩ := net15jD_split (k := k) J m
  have h := isTLWord_chainQ J q c D hf2 (fun m' hm' => hD m' (h2 m' hm'))
  rwa [hw2] at h

/-- The prefix of a slot has continuous entries, for the coefficient `a` or `a⁻¹`. -/
theorem entryCont_net15jPreOpQ (inv : Bool) (θ₀ : ℝ) (m : Fin 5) {D : ℝ → Fin 5 → Module.End ℂ (ModelSpace ℂ)}
    (hDc : ∀ m', m' ≠ m → ∀ w, EntryCont (Blk15.lowW J m' + w) (Blk15.upW J m' + w) (fun θ => D θ m') θ₀) (w : ℕ) :
    EntryCont (slotPos J m + Blk15.upW J m + net15jPad J m + w) w
      (fun θ => net15jPreOpQ J (qE θ) (crossCoef inv θ) (D θ) m) θ₀ := by
  obtain ⟨-, -, -, hf1, hw1, h1, -⟩ := net15jD_split (k := ℂ) J m
  have h := entryCont_chainQ J inv θ₀ D hf1 (fun m' hm' => hDc m' (h1 m' hm')) w
  rwa [hw1, zero_add] at h

/-- The suffix of a slot has continuous entries, for the coefficient `a` or `a⁻¹`. -/
theorem entryCont_net15jSufOpQ (inv : Bool) (θ₀ : ℝ) (m : Fin 5) {D : ℝ → Fin 5 → Module.End ℂ (ModelSpace ℂ)}
    (hDc : ∀ m', m' ≠ m → ∀ w, EntryCont (Blk15.lowW J m' + w) (Blk15.upW J m' + w) (fun θ => D θ m') θ₀) (w : ℕ) :
    EntryCont w (slotPos J m + Blk15.lowW J m + net15jPad J m + w)
      (fun θ => net15jSufOpQ J (qE θ) (crossCoef inv θ) (D θ) m) θ₀ := by
  obtain ⟨-, hf2, hw2, -, -, -, h2⟩ := net15jD_split (k := ℂ) J m
  have h := entryCont_chainQ J inv θ₀ D hf2 (fun m' hm' => hDc m' (h2 m' hm')) w
  rwa [hw2, zero_add] at h

/-- **The slotted word opened at the slot `m̂`**, at `q = a²` with the crossing coefficient `c` (the band operator of
the slot). -/
noncomputable def net15jOpenAtQ (a : kˣ) (c : k) (D : Fin 5 → Module.End k (ModelSpace k)) (m : Fin 5) :
    Module.End k (ModelSpace k) :=
  midBandOpRect a (slotPos J m) (Blk15.lowW J m) (Blk15.upW J m) (net15jPad J m) (net15jPreOpQ J (a ^ 2) c D m)
    (net15jSufOpQ J (a ^ 2) c D m)

/-- The opened word is a word from the upper legs of the slot to its lower legs. -/
theorem isTLWord_net15jOpenAtQ (a : kˣ) (c : k) (D : Fin 5 → Module.End k (ModelSpace k)) (m : Fin 5)
    (hD : ∀ m', m' ≠ m → IsTLWord (a ^ 2) (Blk15.lowW J m') (Blk15.upW J m') (D m')) :
    IsTLWord (a ^ 2) (Blk15.upW J m) (Blk15.lowW J m) (net15jOpenAtQ J a c D m) :=
  midBandOpRect_word a (isTLWord_net15jPreOpQ J (a ^ 2) c D m hD) (isTLWord_net15jSufOpQ J (a ^ 2) c D m hD)

/-- The opened word is entrywise continuous in the angle, for the coefficient `a` or `a⁻¹`. -/
theorem entryCont_net15jOpenAtQ (inv : Bool) (θ₀ : ℝ) (m : Fin 5) {D : ℝ → Fin 5 → Module.End ℂ (ModelSpace ℂ)}
    (hDc : ∀ m', m' ≠ m → ∀ w, EntryCont (Blk15.lowW J m' + w) (Blk15.upW J m' + w) (fun θ => D θ m') θ₀) (w : ℕ) :
    EntryCont (Blk15.upW J m + w) (Blk15.lowW J m + w)
      (fun θ => net15jOpenAtQ J (aHalf θ) (crossCoef inv θ) (D θ) m) θ₀ := by
  have hA := entryCont_net15jPreOpQ J inv θ₀ m hDc
  have hB := entryCont_net15jSufOpQ J inv θ₀ m hDc
  refine (entryCont_midBandOpRect (T := fun θ => net15jPreOpQ J (qE θ) (crossCoef inv θ) (D θ) m)
    (B := fun θ => net15jSufOpQ J (qE θ) (crossCoef inv θ) (D θ) m) hA hB w).congr fun θ => ?_
  simp only [net15jOpenAtQ, aHalf_sq]

/-- **The closed word is a trace against the opened word**, at every slot and for every crossing coefficient. -/
theorem closedVal_net15jDQ_eq_mtr_openAtQ (a : kˣ) (c : k) (D : Fin 5 → Module.End k (ModelSpace k)) (m : Fin 5)
    (hD : ∀ m', m' ≠ m → IsTLWord (a ^ 2) (Blk15.lowW J m') (Blk15.upW J m') (D m'))
    (hn : 1 ≤ Blk15.lowW J m) (hm : 1 ≤ Blk15.upW J m) {Z : Module.End k (ModelSpace k)}
    (hZ : IsTLWord (a ^ 2) (Blk15.lowW J m) (Blk15.upW J m) Z) :
    closedVal (net15jDQ J (a ^ 2) c (Function.update D m Z)) =
      mtr (a ^ 2) (Blk15.lowW J m) (net15jOpenAtQ J a c D m * Z) := by
  rw [net15jDQ_split J m]
  exact closedVal_mid_band_eq_mtr_rect a hn hm (isTLWord_net15jPreOpQ J (a ^ 2) c D m hD)
    (isTLWord_net15jSufOpQ J (a ^ 2) c D m hD) hZ

end splitQ

end Lightlike.TV
