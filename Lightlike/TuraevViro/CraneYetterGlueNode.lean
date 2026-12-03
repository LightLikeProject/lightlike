import Lightlike.TuraevViro.CraneYetterNet15jR

/-!
# The networks of a glued family: plain or reflected, with the crossing coefficient `a` or `a⁻¹`

A node of a glued family is a 15j network of a colouring `J`, at `q = a²` with the crossing coefficient `a` or `a⁻¹`
(`inv`, the mirror image), and either as it is or vertically reflected (`refl`). The slots of a plain network go from
their lower to their upper legs, those of a reflected one from the upper to the lower legs; `slotSrc`, `slotTgt` are the
leg pairs where a slot starts and ends, `srcW`, `tgtW` their widths. Every statement about the networks is made once for
the four kinds (`nodeWord`, `nodeOpen` from the end of a slot to its start, `nodeDumb`; the word and continuity of the
opened word, the closed word as a trace against it, the gluing at a slot, the Schur coefficient of the opened word), by
cases on the kind.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

/-- The kind of a node: the mirror image (`inv`, crossing coefficient `a⁻¹`) and the vertical reflection (`refl`). -/
structure NodeKind where
  /-- The crossing coefficient is `a⁻¹` (the mirror image). -/
  inv : Bool
  /-- The network is vertically reflected. -/
  refl : Bool

namespace NodeKind

variable (κ : NodeKind) (J : Finset (Fin 5) → ℕ)

/-- The legs where a slot starts: the lower legs of a plain network, the upper legs of a reflected one. -/
def slotSrc (m : Fin 5) : ℕ × ℕ := if κ.refl then slotUp J m else slotLow J m

/-- The legs where a slot ends. -/
def slotTgt (m : Fin 5) : ℕ × ℕ := if κ.refl then slotLow J m else slotUp J m

/-- The width where a slot starts. -/
def srcW (m : Fin 5) : ℕ := (κ.slotSrc J m).1 + (κ.slotSrc J m).2

/-- The width where a slot ends. -/
def tgtW (m : Fin 5) : ℕ := (κ.slotTgt J m).1 + (κ.slotTgt J m).2

/-- **The network of a node** at the angle `θ`, with `D m` in its slots. -/
noncomputable def word (θ : ℝ) (D : Fin 5 → Module.End ℂ (ModelSpace ℂ)) : Module.End ℂ (ModelSpace ℂ) :=
  if κ.refl then net15jDR J (qE θ) (crossCoef κ.inv θ) D else net15jDQ J (qE θ) (crossCoef κ.inv θ) D

/-- **The network of a node opened at its slot `m̂`**, from the end of the slot to its start. -/
noncomputable def openW (θ : ℝ) (D : Fin 5 → Module.End ℂ (ModelSpace ℂ)) (m : Fin 5) : Module.End ℂ (ModelSpace ℂ) :=
  if κ.refl then net15jOpenAtR J (aHalf θ) (crossCoef κ.inv θ) D m
  else net15jOpenAtQ J (aHalf θ) (crossCoef κ.inv θ) D m

/-- The dumbbell of the channel `e` in the slot `m̂`: the vertex of the end legs after the dual vertex of the start
legs. -/
noncomputable def dumb (θ : ℝ) (m : Fin 5) (i j : ℕ) : Module.End ℂ (ModelSpace ℂ) :=
  Vop (qE θ) (κ.slotTgt J m).1 (κ.slotTgt J m).2 j * Wop (qE θ) (κ.slotSrc J m).1 (κ.slotSrc J m).2 i

/-- The start width by the kind. -/
lemma srcW_eq : κ.srcW J = fun m => if κ.refl then Blk15.upW J m else Blk15.lowW J m := by
  funext m; unfold srcW slotSrc Blk15.upW Blk15.lowW; split_ifs <;> rfl

/-- The end width by the kind. -/
lemma tgtW_eq : κ.tgtW J = fun m => if κ.refl then Blk15.lowW J m else Blk15.upW J m := by
  funext m; unfold tgtW slotTgt Blk15.upW Blk15.lowW; split_ifs <;> rfl

/-- The coefficient of a node satisfies the Temperley–Lieb relation of `a = e^{iθ/2}`. -/
lemma isTL_crossCoef (inv : Bool) (θ : ℝ) :
    IsTL (-(crossCoef inv θ ^ 2 + (crossCoef inv θ)⁻¹ ^ 2)) (eA (k := ℂ) (aHalf θ)) := by
  cases inv
  · simpa [crossCoef] using isTL_eA (k := ℂ) (aHalf θ)
  · simpa [crossCoef] using isTL_eA_inv (k := ℂ) (aHalf θ)

/-- **The opened network is a word** from the end of the slot to its start. -/
theorem isTLWord_openW (θ : ℝ) (D : Fin 5 → Module.End ℂ (ModelSpace ℂ)) (m : Fin 5)
    (hD : ∀ m', m' ≠ m → IsTLWord (qE θ) (κ.srcW J m') (κ.tgtW J m') (D m')) :
    IsTLWord (qE θ) (κ.tgtW J m) (κ.srcW J m) (κ.openW J θ D m) := by
  simp only [srcW_eq, tgtW_eq] at hD ⊢
  unfold openW
  split_ifs with h
  · simp only [h, ↓reduceIte] at hD
    have := isTLWord_net15jOpenAtR J (aHalf θ) (crossCoef κ.inv θ) D m (fun m' hm' => by rw [aHalf_sq]; exact hD m' hm')
    rwa [aHalf_sq] at this
  · simp only [h, ↓reduceIte, Bool.false_eq_true] at hD
    have := isTLWord_net15jOpenAtQ J (aHalf θ) (crossCoef κ.inv θ) D m (fun m' hm' => by rw [aHalf_sq]; exact hD m' hm')
    rwa [aHalf_sq] at this

/-- **The opened network has continuous entries** at every angle, on every window. -/
theorem entryCont_openW (θ₀ : ℝ) (m : Fin 5) {D : ℝ → Fin 5 → Module.End ℂ (ModelSpace ℂ)}
    (hDc : ∀ m', m' ≠ m → ∀ w, EntryCont (κ.srcW J m' + w) (κ.tgtW J m' + w) (fun θ => D θ m') θ₀) (w : ℕ) :
    EntryCont (κ.tgtW J m + w) (κ.srcW J m + w) (fun θ => κ.openW J θ (D θ) m) θ₀ := by
  simp only [srcW_eq, tgtW_eq] at hDc ⊢
  unfold openW
  split_ifs with h
  · simp only [h, ↓reduceIte] at hDc
    exact (entryCont_net15jOpenAtR J κ.inv θ₀ m hDc w).congr fun θ => by simp
  · simp only [h, ↓reduceIte, Bool.false_eq_true] at hDc
    exact (entryCont_net15jOpenAtQ J κ.inv θ₀ m hDc w).congr fun θ => by simp

/-- **The closed network is a trace against the opened network**, at every slot. -/
theorem closedVal_word_eq_mtr (θ : ℝ) (D : Fin 5 → Module.End ℂ (ModelSpace ℂ)) (m : Fin 5)
    (hD : ∀ m', m' ≠ m → IsTLWord (qE θ) (κ.srcW J m') (κ.tgtW J m') (D m'))
    (hs : 1 ≤ κ.srcW J m) (ht : 1 ≤ κ.tgtW J m) {Z : Module.End ℂ (ModelSpace ℂ)}
    (hZ : IsTLWord (qE θ) (κ.srcW J m) (κ.tgtW J m) Z) :
    closedVal (κ.word J θ (Function.update D m Z)) = mtr (qE θ) (κ.srcW J m) (κ.openW J θ D m * Z) := by
  simp only [srcW_eq, tgtW_eq] at hD hs ht hZ ⊢
  unfold word openW
  split_ifs with h
  · simp only [h, ↓reduceIte] at hD hs ht hZ ⊢
    rw [← aHalf_sq] at hD hZ ⊢
    exact closedVal_net15jDR_eq_mtr_openAtR J (aHalf θ) (crossCoef κ.inv θ) D m hD hs ht hZ
  · simp only [h, ↓reduceIte, Bool.false_eq_true] at hD hs ht hZ ⊢
    rw [← aHalf_sq] at hD hZ ⊢
    exact closedVal_net15jDQ_eq_mtr_openAtQ J (aHalf θ) (crossCoef κ.inv θ) D m hD hs ht hZ

/-- **Gluing at any slot of a node**, at the root of unity, for every leg colour: `Q(end) X Q(start)` in the slot is the
double sum over the common channels within the level of `κ⁻¹ κ⁻¹ x_i` times the node with the channel's dumbbell. -/
theorem word_slot_glue_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (m : Fin 5)
    {D : ℝ → Fin 5 → Module.End ℂ (ModelSpace ℂ)}
    (hD : ∀ θ m', m' ≠ m → IsTLWord (qE θ) (κ.srcW J m') (κ.tgtW J m') (D θ m'))
    (hDc : ∀ m', m' ≠ m → ∀ w, EntryCont (κ.srcW J m' + w) (κ.tgtW J m' + w) (fun θ => D θ m') θ₀)
    (hJ : ∀ s, J s ≤ r - 2) {X : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hX : ∀ θ, IsTLWord (qE θ) (κ.srcW J m) (κ.tgtW J m) (X θ))
    (hXc : ∀ w, EntryCont (κ.srcW J m + w) (κ.tgtW J m + w) X θ₀) (x : ℕ → ℂ)
    (hS : ∀ i ∈ chanR r (κ.slotSrc J m).1 (κ.slotSrc J m).2, ∀ j ∈ chanR r (κ.slotTgt J m).1 (κ.slotTgt J m).2,
      Wop (qE θ₀) (κ.slotTgt J m).1 (κ.slotTgt J m).2 j * X θ₀ * Vop (qE θ₀) (κ.slotSrc J m).1 (κ.slotSrc J m).2 i =
        if (κ.slotSrc J m).1 + (κ.slotSrc J m).2 - 2 * i = (κ.slotTgt J m).1 + (κ.slotTgt J m).2 - 2 * j then
          x i • jwAt (qE θ₀) 0 ((κ.slotSrc J m).1 + (κ.slotSrc J m).2 - 2 * i) else 0) :
    closedVal (κ.word J θ₀ (Function.update (D θ₀) m
        (Qab (qE θ₀) (κ.slotTgt J m).1 (κ.slotTgt J m).2 * X θ₀ * Qab (qE θ₀) (κ.slotSrc J m).1 (κ.slotSrc J m).2))) =
      ∑ i ∈ chanR r (κ.slotSrc J m).1 (κ.slotSrc J m).2, ∑ j ∈ chanR r (κ.slotTgt J m).1 (κ.slotTgt J m).2,
        if (κ.slotSrc J m).1 + (κ.slotSrc J m).2 - 2 * i = (κ.slotTgt J m).1 + (κ.slotTgt J m).2 - 2 * j then
          (kapRec (qE θ₀) (κ.slotTgt J m).1 (κ.slotTgt J m).2 j)⁻¹ *
            (kapRec (qE θ₀) (κ.slotSrc J m).1 (κ.slotSrc J m).2 i)⁻¹ *
            x i * closedVal (κ.word J θ₀ (Function.update (D θ₀) m (κ.dumb J θ₀ m i j)))
        else 0 := by
  obtain ⟨l1, l2, u1, u2⟩ := slot_legs_le J hJ m
  simp only [srcW_eq, tgtW_eq] at hD hDc hX hXc
  unfold word dumb
  simp only [slotSrc, slotTgt] at hS ⊢
  split_ifs with h
  · simp only [h, ↓reduceIte] at hD hDc hX hXc hS
    exact closedVal_net15jDR_slot_glue_root J hθ₀ hr κ.inv m hD hDc l1 l2 u1 u2 hX hXc x hS
  · simp only [h, ↓reduceIte, Bool.false_eq_true] at hD hDc hX hXc hS
    exact closedVal_net15jDQ_slot_glue_root J hθ₀ hr κ.inv m hD hDc l1 l2 u1 u2 hX hXc x hS

/-- **The opened network represents the network**: its channel between a dual vertex of the start legs and a vertex of
the end legs is the node with the dumbbell of that channel in the slot. -/
theorem mtr_Wop_openW_Vop (θ : ℝ) (D : Fin 5 → Module.End ℂ (ModelSpace ℂ)) (m : Fin 5)
    (hD : ∀ m', m' ≠ m → IsTLWord (qE θ) (κ.srcW J m') (κ.tgtW J m') (D m'))
    {i j : ℕ} (hs : 1 ≤ κ.srcW J m) (ht : 1 ≤ κ.tgtW J m)
    (hix : i ≤ (κ.slotTgt J m).1) (hiy : i ≤ (κ.slotTgt J m).2) (hju : j ≤ (κ.slotSrc J m).1)
    (hjv : j ≤ (κ.slotSrc J m).2)
    (he : (κ.slotTgt J m).1 + (κ.slotTgt J m).2 - 2 * i = (κ.slotSrc J m).1 + (κ.slotSrc J m).2 - 2 * j) :
    mtr (qE θ) ((κ.slotTgt J m).1 + (κ.slotTgt J m).2 - 2 * i)
        (Wop (qE θ) (κ.slotSrc J m).1 (κ.slotSrc J m).2 j * κ.openW J θ D m *
          Vop (qE θ) (κ.slotTgt J m).1 (κ.slotTgt J m).2 i) =
      closedVal (κ.word J θ (Function.update D m (κ.dumb J θ m j i))) := by
  simp only [srcW_eq, tgtW_eq] at hD hs ht
  unfold word openW dumb
  simp only [slotSrc, slotTgt] at hix hiy hju hjv he ⊢
  split_ifs with h
  · simp only [h, ↓reduceIte] at hD hs ht hix hiy hju hjv he
    rw [← aHalf_sq] at hD ⊢
    exact mtr_Wop_net15jOpenAtR_Vop J (aHalf θ) (crossCoef κ.inv θ) D m hD rfl rfl hs ht hix hiy hju hjv he
  · simp only [h, ↓reduceIte, Bool.false_eq_true] at hD hs ht hix hiy hju hjv he
    rw [← aHalf_sq] at hD ⊢
    exact mtr_Wop_net15jOpenAtQ_Vop J (aHalf θ) (crossCoef κ.inv θ) D m hD rfl rfl hs ht hix hiy hju hjv he

/-- A dumbbell on matching channels within its legs is a word of its slot. -/
lemma isTLWord_dumb (θ : ℝ) (m : Fin 5) {i j : ℕ} (hi : i ≤ (κ.slotSrc J m).1) (hi' : i ≤ (κ.slotSrc J m).2)
    (hj : j ≤ (κ.slotTgt J m).1) (hj' : j ≤ (κ.slotTgt J m).2)
    (he : (κ.slotSrc J m).1 + (κ.slotSrc J m).2 - 2 * i = (κ.slotTgt J m).1 + (κ.slotTgt J m).2 - 2 * j) :
    IsTLWord (qE θ) (κ.srcW J m) (κ.tgtW J m) (κ.dumb J θ m i j) := by
  have hV := isTLWord_sh_Vop (k := ℂ) (qE θ) (p := 0) (x := (κ.slotTgt J m).1) (y := (κ.slotTgt J m).2) (f := j)
    (m := (κ.slotTgt J m).1 + (κ.slotTgt J m).2 - 2 * j) hj hj' (by omega)
  have hW := isTLWord_sh_Wop (k := ℂ) (qE θ) (p := 0) (x := (κ.slotSrc J m).1) (y := (κ.slotSrc J m).2) (f := i)
    (m := (κ.slotSrc J m).1 + (κ.slotSrc J m).2 - 2 * i) hi hi' (by omega)
  rw [sh_zero_left] at hV hW
  unfold dumb srcW tgtW
  exact (hV.cast_counts rfl (by omega)).mul (hW.cast_counts (by omega) he)

/-- A dumbbell on matching channels within the level has continuous entries, on every window. -/
lemma entryCont_dumb {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (hJ : ∀ s, J s ≤ r - 2) (m : Fin 5)
    {i j : ℕ} (hi : i ≤ (κ.slotSrc J m).1) (hi' : i ≤ (κ.slotSrc J m).2) (hj : j ≤ (κ.slotTgt J m).1)
    (hj' : j ≤ (κ.slotTgt J m).2)
    (he : (κ.slotSrc J m).1 + (κ.slotSrc J m).2 - 2 * i = (κ.slotTgt J m).1 + (κ.slotTgt J m).2 - 2 * j)
    (hlev : (κ.slotSrc J m).1 + (κ.slotSrc J m).2 - 2 * i ≤ r - 2) (w : ℕ) :
    EntryCont (κ.srcW J m + w) (κ.tgtW J m + w) (fun θ => κ.dumb J θ m i j) θ₀ := by
  have hlegs : (κ.slotSrc J m).1 ≤ r - 2 ∧ (κ.slotSrc J m).2 ≤ r - 2 ∧ (κ.slotTgt J m).1 ≤ r - 2 ∧
      (κ.slotTgt J m).2 ≤ r - 2 := by
    obtain ⟨l1, l2, u1, u2⟩ := slot_legs_le J hJ m
    unfold slotSrc slotTgt; split_ifs <;> exact ⟨by assumption, by assumption, by assumption, by assumption⟩
  obtain ⟨s1, s2, t1, t2⟩ := hlegs
  have hd : ∀ t, t < r - 1 → chebD (loopVal (qE θ₀)) t ≠ 0 := fun t ht => hθ₀.chebD_ne hr (by omega)
  have hV := entryCont_sh_Vop (p := 0) (x := (κ.slotTgt J m).1) (y := (κ.slotTgt J m).2) (f := j)
    (m := (κ.slotSrc J m).1 + (κ.slotSrc J m).2 - 2 * i + w) (N := r - 1) θ₀ hj hj' (by omega) (by omega)
    (by omega) (by omega) hd
  have hW := entryCont_sh_Wop (p := 0) (x := (κ.slotSrc J m).1) (y := (κ.slotSrc J m).2) (f := i)
    (m := (κ.slotSrc J m).1 + (κ.slotSrc J m).2 - 2 * i + w) (N := r - 1) θ₀ hi hi' (by omega) (by omega)
    (by omega) (by omega) hd
  have e1 : (κ.slotSrc J m).1 + (κ.slotSrc J m).2 - 2 * i + w + 2 * j = κ.tgtW J m + w := by unfold tgtW; omega
  have e2 : (κ.slotSrc J m).1 + (κ.slotSrc J m).2 - 2 * i + w + 2 * i = κ.srcW J m + w := by unfold srcW; omega
  rw [e1] at hV
  rw [e2] at hW
  exact (hV.mul hW).congr fun θ => by simp only [sh_zero_left, dumb]

end NodeKind

end Lightlike.TV
