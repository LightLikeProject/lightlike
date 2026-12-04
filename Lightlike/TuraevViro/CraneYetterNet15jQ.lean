import Lightlike.TuraevViro.GlobalJoinCut
import Lightlike.TuraevViro.Star33InvertedCut
import Lightlike.TuraevViro.MidBandZeroLeg
import Lightlike.TemperleyLieb.Reflection
import Lightlike.TemperleyLieb.CrossingInverse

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

section rootQ

variable (J : Finset (Fin 5) → ℕ)

/-- The prefix and suffix of the slotted word at the slot `m̂`, for the coefficient `a` or `a⁻¹`, as words and
continuous families. -/
theorem net15jDQ_split_root (inv : Bool) (θ₀ : ℝ) (m : Fin 5) {D : ℝ → Fin 5 → Module.End ℂ (ModelSpace ℂ)}
    (hD : ∀ θ m', m' ≠ m → IsTLWord (qE θ) (Blk15.lowW J m') (Blk15.upW J m') (D θ m'))
    (hDc : ∀ m', m' ≠ m → ∀ w, EntryCont (Blk15.lowW J m' + w) (Blk15.upW J m' + w) (fun θ => D θ m') θ₀) :
    ∃ A B : ℝ → Module.End ℂ (ModelSpace ℂ), ∃ t : ℕ,
      (∀ θ X, net15jDQ J (qE θ) (crossCoef inv θ) (Function.update (D θ) m X) = A θ * sh (slotPos J m) X * B θ) ∧
      (∀ θ, IsTLWord (qE θ) (slotPos J m + Blk15.upW J m + t) 0 (A θ)) ∧
      (∀ θ, IsTLWord (qE θ) 0 (slotPos J m + Blk15.lowW J m + t) (B θ)) ∧
      (∀ w, EntryCont (slotPos J m + Blk15.upW J m + t + w) w A θ₀) ∧
      (∀ w, EntryCont w (slotPos J m + Blk15.lowW J m + t + w) B θ₀) :=
  ⟨fun θ => net15jPreOpQ J (qE θ) (crossCoef inv θ) (D θ) m, fun θ => net15jSufOpQ J (qE θ) (crossCoef inv θ) (D θ) m,
    net15jPad J m, fun _ X => net15jDQ_split J m _ _ _ X,
    fun θ => isTLWord_net15jPreOpQ J _ _ _ m (hD θ), fun θ => isTLWord_net15jSufOpQ J _ _ _ m (hD θ),
    entryCont_net15jPreOpQ J inv θ₀ m hDc, entryCont_net15jSufOpQ J inv θ₀ m hDc⟩

/-- **Fusion in place at the lower legs of any slot**, for the coefficient `a` or `a⁻¹` and every leg colour. -/
theorem closedVal_net15jDQ_slot_Qab_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (inv : Bool)
    (m : Fin 5) {D : ℝ → Fin 5 → Module.End ℂ (ModelSpace ℂ)}
    (hD : ∀ θ m', m' ≠ m → IsTLWord (qE θ) (Blk15.lowW J m') (Blk15.upW J m') (D θ m'))
    (hDc : ∀ m', m' ≠ m → ∀ w, EntryCont (Blk15.lowW J m' + w) (Blk15.upW J m' + w) (fun θ => D θ m') θ₀)
    (ha' : (slotLow J m).1 ≤ r - 2) (hb' : (slotLow J m).2 ≤ r - 2) {Z : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hZ : ∀ θ, IsTLWord (qE θ) (Blk15.lowW J m) (Blk15.upW J m) (Z θ))
    (hZc : ∀ w, EntryCont (Blk15.lowW J m + w) (Blk15.upW J m + w) Z θ₀) :
    closedVal (net15jDQ J (qE θ₀) (crossCoef inv θ₀)
        (Function.update (D θ₀) m (Z θ₀ * Qab (qE θ₀) (slotLow J m).1 (slotLow J m).2))) =
      ∑ i ∈ chanR r (slotLow J m).1 (slotLow J m).2, (kapRec (qE θ₀) (slotLow J m).1 (slotLow J m).2 i)⁻¹ *
        closedVal (net15jDQ J (qE θ₀) (crossCoef inv θ₀) (Function.update (D θ₀) m
          (Z θ₀ * (Vop (qE θ₀) (slotLow J m).1 (slotLow J m).2 i * Wop (qE θ₀) (slotLow J m).1 (slotLow J m).2 i)))) := by
  obtain ⟨A, B, t, heq, hA, hB, hAc, hBc⟩ := net15jDQ_split_root J inv θ₀ m hD hDc
  by_cases h0 : (slotLow J m).1 = 0 ∨ (slotLow J m).2 = 0
  · have key := closedVal_mid_band_Qab_zero_leg hθ₀ hr (s := slotPos J m) h0 ha' hb'
      (T := A θ₀ * sh (slotPos J m) (Z θ₀)) (B := B θ₀)
    simp only [heq, sh_mul, mul_assoc] at key ⊢
    exact key
  · have hT : ∀ θ, IsTLWord (qE θ) (slotPos J m + ((slotLow J m).1 + (slotLow J m).2) + t) 0
        (A θ * sh (slotPos J m) (Z θ)) := fun θ =>
      (hA θ).mul (IsTLWord.cast_counts (((hZ θ).sh (slotPos J m)).widen t) (by simp only [Blk15.lowW]; omega)
        (by omega))
    have hTc : ∀ w, EntryCont (slotPos J m + ((slotLow J m).1 + (slotLow J m).2) + t + w) w
        (fun θ => A θ * sh (slotPos J m) (Z θ)) θ₀ := fun w =>
      (hAc w).mul (((hZc (t + w)).sh (slotPos J m)).cast_counts (by simp only [Blk15.lowW]; omega) (by omega))
    have key := closedVal_mid_band_Qab_root hθ₀ hr (s := slotPos J m) (t := t) (by omega) (by omega) ha' hb' hT hB
      hTc hBc
    simp only [heq, sh_mul, mul_assoc] at key ⊢
    exact key

/-- **Fusion in place at the upper legs of any slot**, for the coefficient `a` or `a⁻¹` and every leg colour. -/
theorem closedVal_net15jDQ_slot_Qcd_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (inv : Bool)
    (m : Fin 5) {D : ℝ → Fin 5 → Module.End ℂ (ModelSpace ℂ)}
    (hD : ∀ θ m', m' ≠ m → IsTLWord (qE θ) (Blk15.lowW J m') (Blk15.upW J m') (D θ m'))
    (hDc : ∀ m', m' ≠ m → ∀ w, EntryCont (Blk15.lowW J m' + w) (Blk15.upW J m' + w) (fun θ => D θ m') θ₀)
    (hc' : (slotUp J m).1 ≤ r - 2) (hd' : (slotUp J m).2 ≤ r - 2) {Z : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hZ : ∀ θ, IsTLWord (qE θ) (Blk15.lowW J m) (Blk15.upW J m) (Z θ))
    (hZc : ∀ w, EntryCont (Blk15.lowW J m + w) (Blk15.upW J m + w) Z θ₀) :
    closedVal (net15jDQ J (qE θ₀) (crossCoef inv θ₀)
        (Function.update (D θ₀) m (Qab (qE θ₀) (slotUp J m).1 (slotUp J m).2 * Z θ₀))) =
      ∑ j ∈ chanR r (slotUp J m).1 (slotUp J m).2, (kapRec (qE θ₀) (slotUp J m).1 (slotUp J m).2 j)⁻¹ *
        closedVal (net15jDQ J (qE θ₀) (crossCoef inv θ₀) (Function.update (D θ₀) m
          (Vop (qE θ₀) (slotUp J m).1 (slotUp J m).2 j * Wop (qE θ₀) (slotUp J m).1 (slotUp J m).2 j * Z θ₀))) := by
  obtain ⟨A, B, t, heq, hA, hB, hAc, hBc⟩ := net15jDQ_split_root J inv θ₀ m hD hDc
  by_cases h0 : (slotUp J m).1 = 0 ∨ (slotUp J m).2 = 0
  · have key := closedVal_mid_band_Qab_zero_leg hθ₀ hr (s := slotPos J m) h0 hc' hd'
      (T := A θ₀) (B := sh (slotPos J m) (Z θ₀) * B θ₀)
    simp only [heq, sh_mul, mul_assoc] at key ⊢
    exact key
  · have hB' : ∀ θ, IsTLWord (qE θ) 0 (slotPos J m + ((slotUp J m).1 + (slotUp J m).2) + t)
        (sh (slotPos J m) (Z θ) * B θ) := fun θ =>
      (IsTLWord.cast_counts (((hZ θ).sh (slotPos J m)).widen t) (by omega) (by simp only [Blk15.upW]; omega)).mul
        (hB θ)
    have hBc' : ∀ w, EntryCont w (slotPos J m + ((slotUp J m).1 + (slotUp J m).2) + t + w)
        (fun θ => sh (slotPos J m) (Z θ) * B θ) θ₀ := fun w =>
      (((hZc (t + w)).sh (slotPos J m)).cast_counts (by omega) (by simp only [Blk15.upW]; omega)).mul (hBc w)
    have key := closedVal_mid_band_Qab_root hθ₀ hr (s := slotPos J m) (t := t) (by omega) (by omega) hc' hd' hA hB'
      hAc hBc'
    simp only [heq, sh_mul, mul_assoc] at key ⊢
    exact key

end rootQ

section glueQ

variable (J : Finset (Fin 5) → ℕ)

/-- **Gluing at any slot, for the coefficient `a` or `a⁻¹` and every leg colour**, at the root of unity. -/
theorem closedVal_net15jDQ_slot_glue_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (inv : Bool)
    (m : Fin 5) {D : ℝ → Fin 5 → Module.End ℂ (ModelSpace ℂ)}
    (hD : ∀ θ m', m' ≠ m → IsTLWord (qE θ) (Blk15.lowW J m') (Blk15.upW J m') (D θ m'))
    (hDc : ∀ m', m' ≠ m → ∀ w, EntryCont (Blk15.lowW J m' + w) (Blk15.upW J m' + w) (fun θ => D θ m') θ₀)
    (ha' : (slotLow J m).1 ≤ r - 2) (hb' : (slotLow J m).2 ≤ r - 2)
    (hc' : (slotUp J m).1 ≤ r - 2) (hd' : (slotUp J m).2 ≤ r - 2) {X : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hX : ∀ θ, IsTLWord (qE θ) (Blk15.lowW J m) (Blk15.upW J m) (X θ))
    (hXc : ∀ w, EntryCont (Blk15.lowW J m + w) (Blk15.upW J m + w) X θ₀) (x : ℕ → ℂ)
    (hS : ∀ i ∈ chanR r (slotLow J m).1 (slotLow J m).2, ∀ j ∈ chanR r (slotUp J m).1 (slotUp J m).2,
      Wop (qE θ₀) (slotUp J m).1 (slotUp J m).2 j * X θ₀ * Vop (qE θ₀) (slotLow J m).1 (slotLow J m).2 i =
        if (slotLow J m).1 + (slotLow J m).2 - 2 * i = (slotUp J m).1 + (slotUp J m).2 - 2 * j then
          x i • jwAt (qE θ₀) 0 ((slotLow J m).1 + (slotLow J m).2 - 2 * i) else 0) :
    closedVal (net15jDQ J (qE θ₀) (crossCoef inv θ₀) (Function.update (D θ₀) m
        (Qab (qE θ₀) (slotUp J m).1 (slotUp J m).2 * X θ₀ * Qab (qE θ₀) (slotLow J m).1 (slotLow J m).2))) =
      ∑ i ∈ chanR r (slotLow J m).1 (slotLow J m).2, ∑ j ∈ chanR r (slotUp J m).1 (slotUp J m).2,
        if (slotLow J m).1 + (slotLow J m).2 - 2 * i = (slotUp J m).1 + (slotUp J m).2 - 2 * j then
          (kapRec (qE θ₀) (slotUp J m).1 (slotUp J m).2 j)⁻¹ * (kapRec (qE θ₀) (slotLow J m).1 (slotLow J m).2 i)⁻¹ *
            x i * closedVal (net15jDQ J (qE θ₀) (crossCoef inv θ₀) (Function.update (D θ₀) m
              (Vop (qE θ₀) (slotUp J m).1 (slotUp J m).2 j * Wop (qE θ₀) (slotLow J m).1 (slotLow J m).2 i)))
        else 0 := by
  have hdc : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  obtain ⟨A, B, t, heq, -⟩ := net15jDQ_split_root J inv θ₀ m hD hDc
  refine cut_of_fusion_fun (qE θ₀) _ _ _ _ _ _ ?_
    (fun Y => closedVal (net15jDQ J (qE θ₀) (crossCoef inv θ₀) (Function.update (D θ₀) m Y))) ?_ (X θ₀) x ?_ ?_ hS
  · intro j hj t ht
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    exact hdc t (by omega)
  · intro z Y
    simp only [heq, sh_smul, mul_smul_comm, smul_mul_assoc, closedVal_smul]
  · exact closedVal_net15jDQ_slot_Qab_root J hθ₀ hr inv m hD hDc ha' hb'
      (Z := fun θ => Qab (qE θ) (slotUp J m).1 (slotUp J m).2 * X θ)
      (fun θ => (isTLWord_of_mem (Qab_mem _ _ _)).mul (hX θ))
      (fun w => (entryCont_Qab (N := Blk15.upW J m + w) (by simp only [Blk15.upW]; omega) θ₀
        (fun j hj => hdc j (by have := max_le hc' hd'; omega))).mul (hXc w))
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    have hia : i ≤ (slotLow J m).1 := by have := min_le_left (slotLow J m).1 (slotLow J m).2; omega
    have hib : i ≤ (slotLow J m).2 := by have := min_le_right (slotLow J m).1 (slotLow J m).2; omega
    exact closedVal_net15jDQ_slot_Qcd_root J hθ₀ hr inv m hD hDc hc' hd'
      (Z := fun θ => X θ * (Vop (qE θ) (slotLow J m).1 (slotLow J m).2 i * Wop (qE θ) (slotLow J m).1 (slotLow J m).2 i))
      (fun θ => (hX θ).mul (isTLWord_Vop_mul_Wop (qE θ) hia hib))
      (fun w => (hXc w).mul (entryCont_Vop_mul_Wop θ₀ (N := r - 1) hia hib (by omega) (by omega) (by omega) hdc w))

/-- **The opened word represents the network**, for every crossing coefficient: the channel of the opened word between a
dual vertex of the lower legs and a vertex of the upper legs is the closed word with that channel's dumbbell in the
slot. -/
theorem mtr_Wop_net15jOpenAtQ_Vop (a : kˣ) (c : k) (D : Fin 5 → Module.End k (ModelSpace k)) (m : Fin 5)
    (hD : ∀ m', m' ≠ m → IsTLWord (a ^ 2) (Blk15.lowW J m') (Blk15.upW J m') (D m'))
    {x y u v i j : ℕ} (hup : Blk15.upW J m = x + y) (hlow : Blk15.lowW J m = u + v) (hn : 1 ≤ u + v)
    (hm : 1 ≤ x + y) (hix : i ≤ x) (hiy : i ≤ y) (hju : j ≤ u) (hjv : j ≤ v) (he : x + y - 2 * i = u + v - 2 * j) :
    mtr (a ^ 2) (x + y - 2 * i) (Wop (a ^ 2) u v j * net15jOpenAtQ J a c D m * Vop (a ^ 2) x y i) =
      closedVal (net15jDQ J (a ^ 2) c (Function.update D m (Vop (a ^ 2) x y i * Wop (a ^ 2) u v j))) := by
  have hO := isTLWord_net15jOpenAtQ J a c D m hD
  rw [hup, hlow] at hO
  have hV := isTLWord_sh_Vop (k := k) (a ^ 2) (p := 0) (m := x + y - 2 * i) hix hiy (by omega)
  have hW := isTLWord_sh_Wop (k := k) (a ^ 2) (p := 0) (m := u + v - 2 * j) hju hjv (by omega)
  rw [Lightlike.TemperleyLieb.sh_zero_left] at hV hW
  have hV' : IsTLWord (a ^ 2) (x + y - 2 * i) (x + y) (Vop (a ^ 2) x y i) := hV.cast_counts rfl (by omega)
  have hW' : IsTLWord (a ^ 2) (u + v) (x + y - 2 * i) (Wop (a ^ 2) u v j) := hW.cast_counts (by omega) he.symm
  have hZ : IsTLWord (a ^ 2) (Blk15.lowW J m) (Blk15.upW J m) (Vop (a ^ 2) x y i * Wop (a ^ 2) u v j) := by
    rw [hup, hlow]; exact hV'.mul hW'
  rw [closedVal_net15jDQ_eq_mtr_openAtQ J a c D m hD (by omega) (by omega) hZ, hlow]
  calc mtr (a ^ 2) (x + y - 2 * i) (Wop (a ^ 2) u v j * net15jOpenAtQ J a c D m * Vop (a ^ 2) x y i)
      = mtr (a ^ 2) (x + y) (Vop (a ^ 2) x y i * (Wop (a ^ 2) u v j * net15jOpenAtQ J a c D m)) :=
        mtr_mul_comm_word (a ^ 2) (hW'.mul hO) hV'
    _ = mtr (a ^ 2) (x + y) (Vop (a ^ 2) x y i * Wop (a ^ 2) u v j * net15jOpenAtQ J a c D m) := by rw [mul_assoc]
    _ = mtr (a ^ 2) (u + v) (net15jOpenAtQ J a c D m * (Vop (a ^ 2) x y i * Wop (a ^ 2) u v j)) :=
        mtr_mul_comm_word (a ^ 2) (hV'.mul hW') hO

end glueQ

section crossAdj

/-! ### The transpose of a bundle crossing, for every crossing coefficient -/

variable {a : kˣ} {c : k}

/-- An elementary crossing is its own transpose, for every coefficient. -/
lemma isSelfAdj_cross_gen (m : ℕ) : IsSelfAdj (cross c (eA a) m : Module.End k (ModelSpace k)) := by
  unfold cross eA
  exact (IsSelfAdj.one.smul _).add ((isSelfAdj_modelE _ m).smul _)

/-- The elementary crossings of a strand crossing a block, in the reversed order, for every coefficient. -/
noncomputable def strandRg (a : kˣ) (c : k) (s : ℕ) : ℕ → Module.End k (ModelSpace k)
  | 0 => 1
  | m + 1 => cross c (eA a) (s + m) * strandRg a c s m

/-- A strand crossing a block is transposed to the reversed crossings, for every coefficient. -/
lemma adj_strandT_gen (s : ℕ) :
    ∀ m, Adj (strandT c (eA a) s m : Module.End k (ModelSpace k)) (strandRg a c s m) 1
  | 0 => by simpa [strandT, strandRg] using Adj.one
  | m + 1 => by
    simpa [strandT, strandRg] using (adj_strandT_gen s m).mul (isSelfAdj_cross_gen (a := a) (c := c) (s + m)).adj

/-- A one-strand block crossing is the reversed strand crossing, for every coefficient. -/
lemma bundleX_one_left_gen (t : ℕ) :
    ∀ m, (bundleX c (eA a) t 1 m : Module.End k (ModelSpace k)) = strandRg a c t m
  | 0 => by simp [bundleX, strandRg]
  | m + 1 => by simp [bundleX, strandRg, strandT, bundleX_one_left_gen t m]

/-- **The crossed block splits**, for every coefficient: `X(s; x + y, m) = X(s; x, m) · X(s + x; y, m)`. -/
lemma bundleX_split_gen (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a)) (s x : ℕ) :
    ∀ y m, (bundleX c (eA a) s (x + y) m : Module.End k (ModelSpace k)) =
      bundleX c (eA a) s x m * bundleX c (eA a) (s + x) y m
  | 0, m => by simp [bundleX_zero_block_gen]
  | y + 1, m => by
    rw [show x + (y + 1) = x + y + 1 by ring, bundleX_split_last hTL s (x + y) m, bundleX_split_gen hTL s x y m,
      bundleX_split_last hTL (s + x) y m, show s + (x + y) = s + x + y by ring, mul_assoc]

/-- **The transpose of a bundle crossing is the crossing of the exchanged blocks**, for every coefficient. -/
theorem adj_bundleX_gen (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a)) (s m : ℕ) :
    ∀ n, Adj (bundleX c (eA a) s m n : Module.End k (ModelSpace k)) (bundleX c (eA a) s n m) 1
  | 0 => by simpa [bundleX, bundleX_zero_block_gen] using Adj.one
  | n + 1 => by
    have h := (adj_strandT_gen (a := a) (c := c) (s + n) m).mul (adj_bundleX_gen hTL s m n)
    rw [one_mul, ← bundleX_one_left_gen, ← bundleX_split_gen hTL s n 1 m] at h
    simpa [bundleX] using h

end crossAdj

end Lightlike.TV
