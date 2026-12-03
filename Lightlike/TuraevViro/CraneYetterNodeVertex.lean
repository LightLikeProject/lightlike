import Lightlike.TuraevViro.CraneYetterGlueNode
import Lightlike.TuraevViro.ModelFlip
import Lightlike.TuraevViro.CraneYetterNet15jZeroColour

/-!
# The value of a node of a glued family: the Crane–Yetter vertex

The 15j network with the Temperley–Lieb parameter `q` and the crossing coefficient `c` apart (`net15jQ`) is the
parametric slotted word with its dumbbells (`net15jQ_eq_net15jDQ`), so a node with the dumbbells of its colouring has the
value of the 15j network of that colouring, for each kind of node (`NodeKind.closedVal_word_colDumb`). For the reversed
colouring at `θ₀ = -π/r` this is the Crane–Yetter vertex, complex conjugated for the mirror image
(`NodeKind.closedVal_word_colDumb_rev`); in the labels of a coloured complex it is `cyVertexAt` with the orientation
setting the crossing coefficient (`NodeKind.closedVal_word_colDumb_cyVertexAt`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

/-- The dumbbells of a colouring at the Temperley–Lieb parameter `q`: the bottom vertex fusing the lower legs of the
slot `m̂` into the band of colour `I m`, then the top vertex splitting it into the upper legs. -/
noncomputable def dumbQ (q : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (m : Fin 5) : Module.End k (ModelSpace k) :=
  Vop q (slotUp J m).1 (slotUp J m).2 (arms15 (slotUp J m).1 (slotUp J m).2 (I m)) *
    Wop q (slotLow J m).1 (slotLow J m).2 (arms15 (slotLow J m).1 (slotLow J m).2 (I m))

/-- **The 15j network with any crossing coefficient is the parametric slotted word with its dumbbells**: each top vertex
moved down to its bottom vertex (`net15j_eq_net15jD` for every `q` and `c`). -/
theorem net15jQ_eq_net15jDQ (q : kˣ) (c : k) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (hT : Net15jAdmissible J I) :
    net15jQ q c J I = net15jDQ J q c (dumbQ q J I) := by
  obtain ⟨h4, h2, h4', h2', h1, h0', h3, h1', h0, h3'⟩ := hT
  obtain ⟨e4, -, -⟩ := h4.arms; obtain ⟨e2, x2, y2⟩ := h2.arms; obtain ⟨e1, -, -⟩ := h1.arms
  obtain ⟨e0, x0, y0⟩ := h0'.arms; obtain ⟨e3, x3, y3⟩ := h3.arms
  have e4' := h4'.arms.1; have e2' := h2'.arms.1; have e1' := h1'.arms.1; have e0' := h0.arms.1
  have e3' := h3'.arms.1
  simp only [dumbQ, net15jQ, net15jDQ, net15jShape, Blk15.evalQ, slotPos, slotUp, slotLow, arms15, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, sh_mul, mul_assoc]
  -- the second layer: the top vertex of `2̂` passes the bottom vertex of `4̂`; the first layer: the top vertex of `3̂`
  -- passes the bottom vertices of `1̂` and `0̂`, the top vertex of `0̂` the bottom vertex of `1̂`
  rw [pass_Vop q (p := J {0, 1, 2}) (s := J {0, 1, 2} + I 2 + J {0, 3, 4} + J {0, 1, 3}) x2 y2 (by omega),
    pass_Vop q (p := J {0, 2, 4}) (s := J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0) x3 y3 (by omega),
    pass_Vop q (p := J {0, 2, 4}) (s := J {0, 2, 4} + I 3 + J {0, 1, 4}) x3 y3 (by omega),
    pass_Vop q (p := 2 * J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4})
      (s := J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0 + 2 * ((J {0, 2, 4} + J {0, 1, 2} - I 3) / 2)) x0 y0 (by omega)]
  rw [show J {0, 1, 2} + I 2 + J {0, 3, 4} + J {0, 1, 3} + 2 * ((J {0, 1, 3} + J {0, 3, 4} - I 2) / 2) =
      J {0, 1, 2} + 2 * J {0, 1, 3} + 2 * J {0, 3, 4} by omega,
    show J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0 + 2 * ((J {0, 2, 4} + J {0, 1, 2} - I 3) / 2) +
        2 * ((J {1, 2, 3} + J {1, 3, 4} - I 0) / 2) =
      2 * J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} by omega,
    show J {0, 2, 4} + I 3 + J {0, 1, 4} + 2 * ((J {0, 2, 4} + J {0, 1, 2} - I 3) / 2) =
      2 * J {0, 2, 4} + J {0, 1, 2} + J {0, 1, 4} by omega]
  rfl

namespace NodeKind

variable (κ : NodeKind) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- The dumbbells of the colouring in the slots of a node: the channel of the tetrahedron colour at both ends. -/
noncomputable def colDumb (θ : ℝ) (m : Fin 5) : Module.End ℂ (ModelSpace ℂ) :=
  κ.dumb J θ m (arms15 (κ.slotSrc J m).1 (κ.slotSrc J m).2 (I m)) (arms15 (κ.slotTgt J m).1 (κ.slotTgt J m).2 (I m))

/-- **A node with the dumbbells of its colouring is the 15j network of the colouring**, with the crossing coefficient of
the node, plain or reflected. -/
theorem closedVal_word_colDumb (hT : Net15jAdmissible J I) (θ : ℝ) :
    closedVal (κ.word J θ (κ.colDumb J I θ)) = closedVal (net15jQ (qE θ) (crossCoef κ.inv θ) J I) := by
  rw [net15jQ_eq_net15jDQ _ _ J I hT]
  unfold word
  split_ifs with h
  · have hTL := isTL_crossCoef κ.inv θ
    have key := closedVal_net15jDQ_chan_eq_R J (aHalf θ) hTL (fun m => arms15 (slotLow J m).1 (slotLow J m).2 (I m))
      (fun m => arms15 (slotUp J m).1 (slotUp J m).2 (I m))
      (fun m => by
        obtain ⟨hl, hu⟩ := slot_triads J I hT m
        have := hl.arms; have := hu.arms; unfold arms15; omega)
      (fun m => by obtain ⟨hl, -⟩ := slot_triads J I hT m; have := hl.arms; unfold arms15; omega)
      (fun m => by obtain ⟨-, hu⟩ := slot_triads J I hT m; have := hu.arms; unfold arms15; omega)
    rw [aHalf_sq] at key
    unfold dumbQ
    rw [key]
    congr 2
    funext m
    simp only [colDumb, dumb, slotSrc, slotTgt, h, ↓reduceIte]
  · congr 2
    funext m
    simp only [colDumb, dumb, dumbQ, slotSrc, slotTgt, h, ↓reduceIte, Bool.false_eq_true]

end NodeKind

/-- `a = e^{iθ/2}` lies on the unit circle. -/
lemma normSq_aHalf (θ : ℝ) : Complex.normSq ((aHalf θ : ℂˣ) : ℂ) = 1 := by
  rw [aHalf, coe_qE, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num

namespace NodeKind

variable (κ : NodeKind)

/-- **A node of the reversed colouring with its dumbbells is the Crane–Yetter vertex** at `θ₀ = -π/r`: the vertex
`cyVertexLoc r J I` for the crossing coefficient `a`, its complex conjugate for the mirror image `a⁻¹`, plain or
reflected, for every colouring within the level whose reversed colouring has its ten vertex triads admissible. -/
theorem closedVal_word_colDumb_rev {r : ℕ} (hr : 2 ≤ r) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)
    (hT : Net15jAdmissible J I) (hJ : ∀ s, revJ J s ≤ r - 2) (hI : ∀ m, revI I m ≤ r - 2)
    (q3b : qAdm r (revJ J {1, 2, 4}) (revJ J {0, 1, 4}) (revI I 3))
    (q0b : qAdm r (revJ J {1, 2, 4}) (revJ J {2, 3, 4}) (revI I 0))
    (q1b : qAdm r (revJ J {2, 3, 4}) (revJ J {0, 2, 4}) (revI I 1))
    (q3t : qAdm r (revJ J {0, 2, 4}) (revJ J {0, 1, 2}) (revI I 3))
    (q0t : qAdm r (revJ J {1, 2, 3}) (revJ J {1, 3, 4}) (revI I 0))
    (q1t : qAdm r (revJ J {0, 3, 4}) (revJ J {0, 2, 3}) (revI I 1))
    (q2b : qAdm r (revJ J {0, 1, 4}) (revJ J {1, 3, 4}) (revI I 2))
    (q2t : qAdm r (revJ J {0, 1, 3}) (revJ J {0, 3, 4}) (revI I 2))
    (q4b : qAdm r (revJ J {0, 1, 3}) (revJ J {1, 2, 3}) (revI I 4))
    (q4t : qAdm r (revJ J {0, 1, 2}) (revJ J {0, 2, 3}) (revI I 4)) :
    closedVal (κ.word (revJ J) (-(Real.pi / r)) (κ.colDumb (revJ J) (revI I) (-(Real.pi / r)))) =
      if κ.inv then starRingEnd ℂ (cyVertexLoc r J I) else cyVertexLoc r J I := by
  have tr : ∀ {a b c : ℕ}, qAdm r a b c → IsTriad a b c := fun h => by unfold qAdm Lightlike.Pentagon.Tri at h; unfold IsTriad; omega
  have hT' : Net15jAdmissible (revJ J) (revI I) :=
    ⟨tr q4t, tr q2t, tr q4b, tr q2b, tr q1t, tr q0t, tr q3t, tr q1b, tr q0b, tr q3b⟩
  have hv := closedVal_net15j_rev_root' hr J I hT hJ hI q3b q0b q1b q3t q0t q1t q2b q2t q4b q4t
  rw [κ.closedVal_word_colDumb (revJ J) (revI I) hT']
  obtain ⟨inv, refl⟩ := κ
  cases inv
  · simp only [crossCoef, Bool.false_eq_true, ↓reduceIte]
    rw [← aHalf_sq, ← net15j_eq_net15jQ, hv]
  · simp only [crossCoef, ↓reduceIte]
    rw [← hv, conj_closedVal_net15j_eq_mirror (normSq_aHalf _) _ _ (tr q3b) (tr q0b) (tr q1b) (tr q3t) (tr q0t)
      (tr q1t) (tr q2b) (tr q2t) (tr q4b) (tr q4t), aHalf_sq, Units.val_inv_eq_inv_val]

end NodeKind

section vertex

open Finset

variable {V : Type*} [LinearOrder V]

/-- The triangle colours of a 4-simplex `s` of a coloured complex in the local labels of its sorted vertices. -/
def vertJ (col : Finset V → ℕ) (s : Finset V) (h : #s = 5) : Finset (Fin 5) → ℕ :=
  fun F => col (F.map (s.orderEmbOfFin h).toEmbedding)

/-- The tetrahedron colours of a 4-simplex `s`: the tetrahedron `m̂` omits the vertex `m` of the sorted vertices. -/
def vertI (col : Finset V → ℕ) (s : Finset V) (h : #s = 5) : Fin 5 → ℕ :=
  fun m => col (s.erase (s.orderEmbOfFin h m))

/-- **The vertex of a 4-simplex of a coloured complex is a node**: the node of the reversed local colouring with its
dumbbells, at `θ₀ = -π/r`, with the crossing coefficient `a⁻¹` exactly when the orientation `o` is not `1`, plain or
reflected, is `cyVertexAt r col s o`. -/
theorem NodeKind.closedVal_word_colDumb_cyVertexAt (κ : NodeKind) {r : ℕ} (hr : 2 ≤ r) (col : Finset V → ℕ)
    (s : Finset V) (h : #s = 5) (o : ℤ) (hinv : κ.inv = true ↔ o ≠ 1)
    (hT : Net15jAdmissible (vertJ col s h) (vertI col s h))
    (hJ : ∀ F, revJ (vertJ col s h) F ≤ r - 2) (hI : ∀ m, revI (vertI col s h) m ≤ r - 2)
    (q3b : qAdm r (revJ (vertJ col s h) {1, 2, 4}) (revJ (vertJ col s h) {0, 1, 4}) (revI (vertI col s h) 3))
    (q0b : qAdm r (revJ (vertJ col s h) {1, 2, 4}) (revJ (vertJ col s h) {2, 3, 4}) (revI (vertI col s h) 0))
    (q1b : qAdm r (revJ (vertJ col s h) {2, 3, 4}) (revJ (vertJ col s h) {0, 2, 4}) (revI (vertI col s h) 1))
    (q3t : qAdm r (revJ (vertJ col s h) {0, 2, 4}) (revJ (vertJ col s h) {0, 1, 2}) (revI (vertI col s h) 3))
    (q0t : qAdm r (revJ (vertJ col s h) {1, 2, 3}) (revJ (vertJ col s h) {1, 3, 4}) (revI (vertI col s h) 0))
    (q1t : qAdm r (revJ (vertJ col s h) {0, 3, 4}) (revJ (vertJ col s h) {0, 2, 3}) (revI (vertI col s h) 1))
    (q2b : qAdm r (revJ (vertJ col s h) {0, 1, 4}) (revJ (vertJ col s h) {1, 3, 4}) (revI (vertI col s h) 2))
    (q2t : qAdm r (revJ (vertJ col s h) {0, 1, 3}) (revJ (vertJ col s h) {0, 3, 4}) (revI (vertI col s h) 2))
    (q4b : qAdm r (revJ (vertJ col s h) {0, 1, 3}) (revJ (vertJ col s h) {1, 2, 3}) (revI (vertI col s h) 4))
    (q4t : qAdm r (revJ (vertJ col s h) {0, 1, 2}) (revJ (vertJ col s h) {0, 2, 3}) (revI (vertI col s h) 4)) :
    closedVal (κ.word (revJ (vertJ col s h)) (-(Real.pi / r))
        (κ.colDumb (revJ (vertJ col s h)) (revI (vertI col s h)) (-(Real.pi / r)))) = cyVertexAt r col s o := by
  rw [κ.closedVal_word_colDumb_rev hr _ _ hT hJ hI q3b q0b q1b q3t q0t q1t q2b q2t q4b q4t]
  unfold cyVertexAt
  simp only [h, ↓reduceDIte]
  by_cases ho : o = 1
  · have : κ.inv = false := by cases hk : κ.inv <;> simp_all
    simp only [this, ho, Bool.false_eq_true, ↓reduceIte]
    rfl
  · have : κ.inv = true := hinv.2 ho
    simp only [this, ho, ↓reduceIte]
    rfl

end vertex

section slotWeight

/-- **The coefficient of a glued slot is the weight of its tetrahedron** at `θ₀ = -π/r`: for the channels `i` of the
start legs `(a, b)` and `j` of the end legs `(c, d)` with the common colour `e` within the level,
`κ_j⁻¹ κ_i⁻¹ / Δ_e = Δ_e / (θ(a, b, e) θ(c, d, e))`. -/
theorem slotCoef_root_tl {r : ℕ} (hr : 2 ≤ r) {a b c d i j : ℕ} (hia : i ≤ a) (hib : i ≤ b) (hjc : j ≤ c)
    (hjd : j ≤ d) (he : a + b - 2 * i = c + d - 2 * j) (h1 : qAdm r a b (a + b - 2 * i))
    (h2 : qAdm r c d (c + d - 2 * j)) :
    (kapRec (qE (-(Real.pi / r))) c d j)⁻¹ * (kapRec (qE (-(Real.pi / r))) a b i)⁻¹ /
        chebD (loopVal (qE (-(Real.pi / r)))) (a + b - 2 * i) =
      ((tlDelta r (a + b - 2 * i) / (tlTheta r a b (a + b - 2 * i) * tlTheta r c d (a + b - 2 * i)) : ℝ) : ℂ) := by
  have hθ₀ : IsRootAngle r (-(Real.pi / r)) := Or.inr rfl
  have hs : Real.sin (-(Real.pi / r)) ≠ 0 := by rw [Real.sin_neg, neg_ne_zero]; exact sin_pi_div_ne hr
  have h2' : qAdm r c d (a + b - 2 * i) := he ▸ h2
  have he' := h1
  unfold qAdm Lightlike.Pentagon.Tri at he'
  rw [kapRec_root hθ₀ hr hia hib h1, kapRec_root hθ₀ hr hjc hjd h2, ← he, thetaKL_root_tl h1, thetaKL_root_tl h2',
    deltaKL_root_tl, chebD_eq_qb _ (qE_sub_inv_ne_zero hs), ← deltaKL, deltaKL_root_tl]
  have hΔ : (tlDelta r (a + b - 2 * i) : ℂ) ≠ 0 := by
    rw [← deltaKL_root_tl]; exact deltaKL_root_ne hθ₀ hr (by omega)
  rw [inv_div, inv_div]
  push_cast
  field_simp

end slotWeight

/-- **A channel dumbbell is the dumbbell of the colour of the channel**: on matching channels `i` of the start legs and
`j` of the end legs, the dumbbell is the colour dumbbell of any colouring giving the slot the common colour. -/
lemma NodeKind.dumb_eq_colDumb (κ : NodeKind) (J : Finset (Fin 5) → ℕ) {I : Fin 5 → ℕ} (θ : ℝ) (m : Fin 5) {i j : ℕ}
    (hi : 2 * i ≤ (κ.slotSrc J m).1 + (κ.slotSrc J m).2) (hj : 2 * j ≤ (κ.slotTgt J m).1 + (κ.slotTgt J m).2)
    (he : (κ.slotSrc J m).1 + (κ.slotSrc J m).2 - 2 * i = (κ.slotTgt J m).1 + (κ.slotTgt J m).2 - 2 * j)
    (hI : I m = (κ.slotSrc J m).1 + (κ.slotSrc J m).2 - 2 * i) :
    κ.dumb J θ m i j = κ.colDumb J I θ m := by
  unfold NodeKind.colDumb
  rw [hI]
  congr 1 <;> unfold arms15 <;> omega

end Lightlike.TV
