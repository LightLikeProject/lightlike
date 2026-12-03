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

section anyWidth

variable {k : Type*} [Field k]

/-- `closedVal_mid_band_eq_mtr_rect` with the band position and width `s + n ≥ 1` in place of `n, m ≥ 1`. -/
theorem closedVal_mid_band_eq_mtr_rect_pos (a : kˣ) {s n m t : ℕ} (hn : 1 ≤ s + n)
    {T B Z : Module.End k (ModelSpace k)} (hT : IsTLWord (a ^ 2) (s + m + t) 0 T)
    (hB : IsTLWord (a ^ 2) 0 (s + n + t) B) (hZ : IsTLWord (a ^ 2) n m Z) :
    closedVal (T * sh s Z * B) = mtr (a ^ 2) n (midBandOpRect a s n m t T B * Z) := by
  set q := a ^ 2 with hq
  have hZs : IsTLWord q (s + n + t) (s + m + t) (sh s Z) := ((hZ.sh s).widen t).cast_counts (by omega) (by omega)
  have e1 : closedVal (T * sh s Z * B) = mtr q 0 (T * sh s Z * B) := by simp [mtr, nestCap, nestCup]
  rw [e1, mtr_mul_comm_word q (hT.mul hZs) hB, mtr_add_nest q (s + n) t]
  have hZs' : IsTLWord q (s + n) (s + m) (sh s Z) := (hZ.sh s).cast_counts (by omega) (by omega)
  have hcup : sh s Z * nestCup q (s + n) t = nestCup q (s + m) t * sh s Z := by
    rw [show (nestCup q (s + n) t : Module.End k (ModelSpace k)) = sh (s + n) (nestCup q 0 t) by
        rw [sh_nestCup, zero_add],
      show (nestCup q (s + m) t : Module.End k (ModelSpace k)) = sh (s + m) (nestCup q 0 t) by
        rw [sh_nestCup, zero_add]]
    exact hZs'.comm_sh _
  have e2 : nestCap q (s + n) t * (B * (T * sh s Z)) * nestCup q (s + n) t =
      nestCap q (s + n) t * (B * T) * nestCup q (s + m) t * sh s Z := by
    simp only [mul_assoc]
    rw [hcup]
  rw [e2, sh_word_eq_bundleX_conj a s hZ]
  set Y := nestCap q (s + n) t * (B * T) * nestCup q (s + m) t with hY
  have hYw : IsTLWord q (s + m) (s + n) Y := by
    have hu1 := isTLWord_nestCup (k := k) q (l := s + m) (m := s + m) le_rfl t
    have hc1 := isTLWord_nestCap (k := k) q (l := s + n) (m := s + n) le_rfl t
    have hBT := (hB.mul hT).widen t
    exact (hc1.mul (hBT.cast_counts (by omega) (by omega))).mul hu1
  have hβ : bundleX (a : k) (eA a) 0 s n ∈ CSub q (s + n - 1) := bundleX_eA_mem a (a : k) 0 s n (by omega)
  have hβ'w : IsTLWord q (s + m) (s + m) (bundleX ((a : k)⁻¹) (eA a) 0 m s) :=
    isTLWord_of_mem (bundleX_eA_mem a ((a : k)⁻¹) 0 m s (by omega))
  have hZw : IsTLWord q (s + n) (s + m) Z := (hZ.widen s).cast_counts (by omega) (by omega)
  have hX : Y * bundleX ((a : k)⁻¹) (eA a) 0 m s * Z ∈ CSub q (s + n - 1) :=
    ((hYw.mul hβ'w).mul hZw).mem_CSub
  rw [show Y * (bundleX ((a : k)⁻¹) (eA a) 0 m s * Z * bundleX (a : k) (eA a) 0 s n) =
      Y * bundleX ((a : k)⁻¹) (eA a) 0 m s * Z * bundleX (a : k) (eA a) 0 s n by simp only [mul_assoc],
    mtr_mul_comm q (by omega) hX hβ]
  have e3 := mtr_add_nest q n s (bundleX (a : k) (eA a) 0 s n * (Y * bundleX ((a : k)⁻¹) (eA a) 0 m s * Z))
  rw [add_comm n s] at e3
  rw [e3]
  congr 1
  have hcz : Z * nestCup q n s = nestCup q m s * Z := by
    rw [show (nestCup q n s : Module.End k (ModelSpace k)) = sh n (nestCup q 0 s) by rw [sh_nestCup, zero_add],
      show (nestCup q m s : Module.End k (ModelSpace k)) = sh m (nestCup q 0 s) by rw [sh_nestCup, zero_add]]
    exact hZ.comm_sh _
  unfold midBandOpRect
  rw [← hq, ← hY]
  simp only [mul_assoc]
  rw [hcz]

/-- **A closed network is a trace on a band between legs of any widths**: `closedVal_mid_band_eq_mtr_rect` without the
widths `n, m ≥ 1`. At the position `s = 0` the band operator is its middle part; elsewhere `s + n ≥ 1`. -/
theorem closedVal_mid_band_eq_mtr_rect_any (a : kˣ) {s n m t : ℕ}
    {T B Z : Module.End k (ModelSpace k)} (hT : IsTLWord (a ^ 2) (s + m + t) 0 T)
    (hB : IsTLWord (a ^ 2) 0 (s + n + t) B) (hZ : IsTLWord (a ^ 2) n m Z) :
    closedVal (T * sh s Z * B) = mtr (a ^ 2) n (midBandOpRect a s n m t T B * Z) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rcases Nat.eq_zero_or_pos s with hs | hs
    · subst hs hn
      set q := a ^ 2 with hq
      have hZs : IsTLWord q (0 + 0 + t) (0 + m + t) (sh 0 Z) :=
        ((hZ.sh 0).widen t).cast_counts (by omega) (by omega)
      have e1 : closedVal (T * sh 0 Z * B) = mtr q 0 (T * sh 0 Z * B) := by simp [mtr, nestCap, nestCup]
      rw [e1, mtr_mul_comm_word q (hT.mul hZs) hB, mtr_add_nest q (0 + 0) t]
      have hZs' : IsTLWord q (0 + 0) (0 + m) (sh 0 Z) := (hZ.sh 0).cast_counts (by omega) (by omega)
      have hcup : sh 0 Z * nestCup q (0 + 0) t = nestCup q (0 + m) t * sh 0 Z := by
        rw [show (nestCup q (0 + 0) t : Module.End k (ModelSpace k)) = sh (0 + 0) (nestCup q 0 t) by
            rw [sh_nestCup],
          show (nestCup q (0 + m) t : Module.End k (ModelSpace k)) = sh (0 + m) (nestCup q 0 t) by
            rw [sh_nestCup]; simp only [zero_add]]
        exact hZs'.comm_sh _
      have e2 : nestCap q (0 + 0) t * (B * (T * sh 0 Z)) * nestCup q (0 + 0) t =
          nestCap q (0 + 0) t * (B * T) * nestCup q (0 + m) t * sh 0 Z := by
        simp only [mul_assoc]
        rw [hcup]
      rw [e2]
      unfold midBandOpRect
      rw [← hq, bundleX_zero_block_gen (a := a) (a : k) 0 0]
      simp only [sh_zero_left, zero_add, nestCap, nestCup, bundleX, one_mul, mul_one]
    · exact closedVal_mid_band_eq_mtr_rect_pos a (by omega) hT hB hZ
  · exact closedVal_mid_band_eq_mtr_rect_pos a (by omega) hT hB hZ

end anyWidth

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

/-- **The closed network is a trace against the opened network**, at every slot, for legs of any widths. -/
theorem closedVal_word_eq_mtr (θ : ℝ) (D : Fin 5 → Module.End ℂ (ModelSpace ℂ)) (m : Fin 5)
    (hD : ∀ m', m' ≠ m → IsTLWord (qE θ) (κ.srcW J m') (κ.tgtW J m') (D m')) {Z : Module.End ℂ (ModelSpace ℂ)}
    (hZ : IsTLWord (qE θ) (κ.srcW J m) (κ.tgtW J m) Z) :
    closedVal (κ.word J θ (Function.update D m Z)) = mtr (qE θ) (κ.srcW J m) (κ.openW J θ D m * Z) := by
  simp only [srcW_eq, tgtW_eq] at hD hZ ⊢
  unfold word openW
  split_ifs with h
  · simp only [h, ↓reduceIte] at hD hZ ⊢
    rw [← aHalf_sq] at hD hZ ⊢
    rw [net15jDR_split J m]
    exact closedVal_mid_band_eq_mtr_rect_any (aHalf θ) (isTLWord_net15jPreOpR J _ _ D m hD)
      (isTLWord_net15jSufOpR J _ _ D m hD) hZ
  · simp only [h, ↓reduceIte, Bool.false_eq_true] at hD hZ ⊢
    rw [← aHalf_sq] at hD hZ ⊢
    rw [net15jDQ_split J m]
    exact closedVal_mid_band_eq_mtr_rect_any (aHalf θ) (isTLWord_net15jPreOpQ J _ _ D m hD)
      (isTLWord_net15jSufOpQ J _ _ D m hD) hZ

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
the end legs is the node with the dumbbell of that channel in the slot, for legs of any widths. -/
theorem mtr_Wop_openW_Vop (θ : ℝ) (D : Fin 5 → Module.End ℂ (ModelSpace ℂ)) (m : Fin 5)
    (hD : ∀ m', m' ≠ m → IsTLWord (qE θ) (κ.srcW J m') (κ.tgtW J m') (D m'))
    {i j : ℕ} (hix : i ≤ (κ.slotTgt J m).1) (hiy : i ≤ (κ.slotTgt J m).2) (hju : j ≤ (κ.slotSrc J m).1)
    (hjv : j ≤ (κ.slotSrc J m).2)
    (he : (κ.slotTgt J m).1 + (κ.slotTgt J m).2 - 2 * i = (κ.slotSrc J m).1 + (κ.slotSrc J m).2 - 2 * j) :
    mtr (qE θ) ((κ.slotTgt J m).1 + (κ.slotTgt J m).2 - 2 * i)
        (Wop (qE θ) (κ.slotSrc J m).1 (κ.slotSrc J m).2 j * κ.openW J θ D m *
          Vop (qE θ) (κ.slotTgt J m).1 (κ.slotTgt J m).2 i) =
      closedVal (κ.word J θ (Function.update D m (κ.dumb J θ m j i))) := by
  have hO := κ.isTLWord_openW J θ D m hD
  have hV := isTLWord_sh_Vop (k := ℂ) (qE θ) (p := 0) (x := (κ.slotTgt J m).1) (y := (κ.slotTgt J m).2) (f := i)
    (m := (κ.slotTgt J m).1 + (κ.slotTgt J m).2 - 2 * i) hix hiy (by omega)
  have hW := isTLWord_sh_Wop (k := ℂ) (qE θ) (p := 0) (x := (κ.slotSrc J m).1) (y := (κ.slotSrc J m).2) (f := j)
    (m := (κ.slotSrc J m).1 + (κ.slotSrc J m).2 - 2 * j) hju hjv (by omega)
  rw [sh_zero_left] at hV hW
  have hV' : IsTLWord (qE θ) ((κ.slotTgt J m).1 + (κ.slotTgt J m).2 - 2 * i) (κ.tgtW J m)
      (Vop (qE θ) (κ.slotTgt J m).1 (κ.slotTgt J m).2 i) := hV.cast_counts rfl (by unfold tgtW; omega)
  have hW' : IsTLWord (qE θ) (κ.srcW J m) ((κ.slotTgt J m).1 + (κ.slotTgt J m).2 - 2 * i)
      (Wop (qE θ) (κ.slotSrc J m).1 (κ.slotSrc J m).2 j) := hW.cast_counts (by unfold srcW; omega) he.symm
  rw [κ.closedVal_word_eq_mtr J θ D m hD (by unfold dumb; exact hV'.mul hW')]
  unfold dumb
  calc mtr (qE θ) ((κ.slotTgt J m).1 + (κ.slotTgt J m).2 - 2 * i)
        (Wop (qE θ) (κ.slotSrc J m).1 (κ.slotSrc J m).2 j * κ.openW J θ D m *
          Vop (qE θ) (κ.slotTgt J m).1 (κ.slotTgt J m).2 i)
      = mtr (qE θ) (κ.tgtW J m) (Vop (qE θ) (κ.slotTgt J m).1 (κ.slotTgt J m).2 i *
          (Wop (qE θ) (κ.slotSrc J m).1 (κ.slotSrc J m).2 j * κ.openW J θ D m)) :=
        mtr_mul_comm_word (qE θ) (hW'.mul hO) hV'
    _ = mtr (qE θ) (κ.tgtW J m) (Vop (qE θ) (κ.slotTgt J m).1 (κ.slotTgt J m).2 i *
          Wop (qE θ) (κ.slotSrc J m).1 (κ.slotSrc J m).2 j * κ.openW J θ D m) := by rw [mul_assoc]
    _ = mtr (qE θ) (κ.srcW J m) (κ.openW J θ D m * (Vop (qE θ) (κ.slotTgt J m).1 (κ.slotTgt J m).2 i *
          Wop (qE θ) (κ.slotSrc J m).1 (κ.slotSrc J m).2 j)) :=
        mtr_mul_comm_word (qE θ) (hV'.mul hW') hO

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
