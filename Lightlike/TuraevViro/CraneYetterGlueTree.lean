import Lightlike.TuraevViro.GlobalJoinCut
import Lightlike.TuraevViro.Star33Glued012
import Lightlike.TuraevViro.HopfLinkRoot
import Lightlike.TuraevViro.Star33GlueSchur
import Lightlike.TuraevViro.MidBandZeroLeg

/-!
# The glued word of a tree of 15j networks

A finite family of 15j networks (colourings `J n`, `I n` of the triangles and tetrahedra of a 4-simplex) is glued along
a tree: `kid n m = some (c, m', xl, xu)` puts the network `c`, opened at its slot `m'` (`net15jOpenAt`), into the slot
`m` of the network `n`, between the projector pairs of the legs of the slot, with the lower and the upper leg pairs
crossed (`bundleX`) when `xl`, `xu` say so; the other slots keep their dumbbells. The slot words `glueD G a d n` are
defined by recursion on a depth `d` (at depth `0` every slot carries its dumbbell), and the glued word is the network of
a root with these slot words (`glueWord`).

On a family with admissible colourings whose glued slots match in widths (`GlueFits`), every slot word is a word of the
Temperley–Lieb model from the lower to the upper legs of its slot (`isTLWord_glueD`), entrywise continuous in the angle
at a root of unity (`entryCont_glueD`), so the gluing theorems at a slot (`closedVal_net15jD_slot_glue_root`) apply to
every slot of the glued word.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

/-! ### Fusion and gluing at a slot for every leg colour -/

section gen

variable (J : Finset (Fin 5) → ℕ)

/-- **Fusion in place at the lower legs of any slot, for every leg colour**, at the root of unity: with a leg coloured
`0` the band has one channel and the fusion is exact (`closedVal_mid_band_Qab_zero_leg`). -/
theorem closedVal_net15jD_slot_Qab_root_gen {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (m : Fin 5)
    {D : ℝ → Fin 5 → Module.End ℂ (ModelSpace ℂ)}
    (hD : ∀ θ m', m' ≠ m → IsTLWord (qE θ) (Blk15.lowW J m') (Blk15.upW J m') (D θ m'))
    (hDc : ∀ m', m' ≠ m → ∀ w, EntryCont (Blk15.lowW J m' + w) (Blk15.upW J m' + w) (fun θ => D θ m') θ₀)
    (ha' : (slotLow J m).1 ≤ r - 2) (hb' : (slotLow J m).2 ≤ r - 2) {Z : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hZ : ∀ θ, IsTLWord (qE θ) (Blk15.lowW J m) (Blk15.upW J m) (Z θ))
    (hZc : ∀ w, EntryCont (Blk15.lowW J m + w) (Blk15.upW J m + w) Z θ₀) :
    closedVal (net15jD (aHalf θ₀) J
        (Function.update (D θ₀) m (Z θ₀ * Qab (qE θ₀) (slotLow J m).1 (slotLow J m).2))) =
      ∑ i ∈ chanR r (slotLow J m).1 (slotLow J m).2, (kapRec (qE θ₀) (slotLow J m).1 (slotLow J m).2 i)⁻¹ *
        closedVal (net15jD (aHalf θ₀) J (Function.update (D θ₀) m
          (Z θ₀ * (Vop (qE θ₀) (slotLow J m).1 (slotLow J m).2 i * Wop (qE θ₀) (slotLow J m).1 (slotLow J m).2 i)))) := by
  by_cases h0 : (slotLow J m).1 = 0 ∨ (slotLow J m).2 = 0
  · obtain ⟨A, B, t, -, -, -, heq, -, -, -, -⟩ := net15jD_split_root J θ₀ m hD hDc
    have key := closedVal_mid_band_Qab_zero_leg hθ₀ hr (s := slotPos J m) h0 ha' hb'
      (T := A θ₀ * sh (slotPos J m) (Z θ₀)) (B := B θ₀)
    simp only [heq, sh_mul, mul_assoc] at key ⊢
    exact key
  · exact closedVal_net15jD_slot_Qab_root J hθ₀ hr m hD hDc (by omega) (by omega) ha' hb' hZ hZc

/-- **Fusion in place at the upper legs of any slot, for every leg colour**, at the root of unity. -/
theorem closedVal_net15jD_slot_Qcd_root_gen {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (m : Fin 5)
    {D : ℝ → Fin 5 → Module.End ℂ (ModelSpace ℂ)}
    (hD : ∀ θ m', m' ≠ m → IsTLWord (qE θ) (Blk15.lowW J m') (Blk15.upW J m') (D θ m'))
    (hDc : ∀ m', m' ≠ m → ∀ w, EntryCont (Blk15.lowW J m' + w) (Blk15.upW J m' + w) (fun θ => D θ m') θ₀)
    (hc' : (slotUp J m).1 ≤ r - 2) (hd' : (slotUp J m).2 ≤ r - 2) {Z : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hZ : ∀ θ, IsTLWord (qE θ) (Blk15.lowW J m) (Blk15.upW J m) (Z θ))
    (hZc : ∀ w, EntryCont (Blk15.lowW J m + w) (Blk15.upW J m + w) Z θ₀) :
    closedVal (net15jD (aHalf θ₀) J
        (Function.update (D θ₀) m (Qab (qE θ₀) (slotUp J m).1 (slotUp J m).2 * Z θ₀))) =
      ∑ j ∈ chanR r (slotUp J m).1 (slotUp J m).2, (kapRec (qE θ₀) (slotUp J m).1 (slotUp J m).2 j)⁻¹ *
        closedVal (net15jD (aHalf θ₀) J (Function.update (D θ₀) m
          (Vop (qE θ₀) (slotUp J m).1 (slotUp J m).2 j * Wop (qE θ₀) (slotUp J m).1 (slotUp J m).2 j * Z θ₀))) := by
  by_cases h0 : (slotUp J m).1 = 0 ∨ (slotUp J m).2 = 0
  · obtain ⟨A, B, t, -, -, -, heq, -, -, -, -⟩ := net15jD_split_root J θ₀ m hD hDc
    have key := closedVal_mid_band_Qab_zero_leg hθ₀ hr (s := slotPos J m) h0 hc' hd'
      (T := A θ₀) (B := sh (slotPos J m) (Z θ₀) * B θ₀)
    simp only [heq, sh_mul, mul_assoc] at key ⊢
    exact key
  · exact closedVal_net15jD_slot_Qcd_root J hθ₀ hr m hD hDc (by omega) (by omega) hc' hd' hZ hZc

/-- **Gluing at any slot for every leg colour**, at the root of unity: `closedVal_net15jD_slot_glue_root` without the
hypotheses that the legs are coloured at least `1`. -/
theorem closedVal_net15jD_slot_glue_root_gen {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (m : Fin 5)
    {D : ℝ → Fin 5 → Module.End ℂ (ModelSpace ℂ)}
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
    closedVal (net15jD (aHalf θ₀) J (Function.update (D θ₀) m
        (Qab (qE θ₀) (slotUp J m).1 (slotUp J m).2 * X θ₀ * Qab (qE θ₀) (slotLow J m).1 (slotLow J m).2))) =
      ∑ i ∈ chanR r (slotLow J m).1 (slotLow J m).2, ∑ j ∈ chanR r (slotUp J m).1 (slotUp J m).2,
        if (slotLow J m).1 + (slotLow J m).2 - 2 * i = (slotUp J m).1 + (slotUp J m).2 - 2 * j then
          (kapRec (qE θ₀) (slotUp J m).1 (slotUp J m).2 j)⁻¹ * (kapRec (qE θ₀) (slotLow J m).1 (slotLow J m).2 i)⁻¹ *
            x i * closedVal (net15jD (aHalf θ₀) J (Function.update (D θ₀) m
              (Vop (qE θ₀) (slotUp J m).1 (slotUp J m).2 j * Wop (qE θ₀) (slotLow J m).1 (slotLow J m).2 i)))
        else 0 := by
  have hdc : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  obtain ⟨A, B, t, -, -, -, heq, -⟩ := net15jD_split_root J θ₀ m hD hDc
  refine cut_of_fusion_fun (qE θ₀) _ _ _ _ _ _ ?_
    (fun Y => closedVal (net15jD (aHalf θ₀) J (Function.update (D θ₀) m Y))) ?_ (X θ₀) x ?_ ?_ hS
  · intro j hj t ht
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    exact hdc t (by omega)
  · intro z Y
    simp only [heq, sh_smul, mul_smul_comm, smul_mul_assoc, closedVal_smul]
  · exact closedVal_net15jD_slot_Qab_root_gen J hθ₀ hr m hD hDc ha' hb'
      (Z := fun θ => Qab (qE θ) (slotUp J m).1 (slotUp J m).2 * X θ)
      (fun θ => (isTLWord_of_mem (Qab_mem _ _ _)).mul (hX θ))
      (fun w => (entryCont_Qab (N := Blk15.upW J m + w) (by simp only [Blk15.upW]; omega) θ₀
        (fun j hj => hdc j (by have := max_le hc' hd'; omega))).mul (hXc w))
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    have hia : i ≤ (slotLow J m).1 := by have := min_le_left (slotLow J m).1 (slotLow J m).2; omega
    have hib : i ≤ (slotLow J m).2 := by have := min_le_right (slotLow J m).1 (slotLow J m).2; omega
    exact closedVal_net15jD_slot_Qcd_root_gen J hθ₀ hr m hD hDc hc' hd'
      (Z := fun θ => X θ * (Vop (qE θ) (slotLow J m).1 (slotLow J m).2 i * Wop (qE θ) (slotLow J m).1 (slotLow J m).2 i))
      (fun θ => (hX θ).mul (isTLWord_Vop_mul_Wop (qE θ) hia hib))
      (fun w => (hXc w).mul (entryCont_Vop_mul_Wop θ₀ (N := r - 1) hia hib (by omega) (by omega) (by omega) hdc w))

end gen

/-- **A family of 15j networks glued along a tree** on `N` nodes: the colourings of the nodes and, for each slot, the
network glued into it (opened at which of its slots, with which leg pairs crossed). -/
structure GlueTree (N : ℕ) where
  /-- The colours of the triangles of the 4-simplex of each node. -/
  J : Fin N → Finset (Fin 5) → ℕ
  /-- The colours of the tetrahedra of the 4-simplex of each node. -/
  I : Fin N → Fin 5 → ℕ
  /-- The network glued into a slot: the node, its slot, whether the lower and the upper leg pairs are crossed. -/
  kid : Fin N → Fin 5 → Option (Fin N × Fin 5 × Bool × Bool)

/-- The crossing of a leg pair `(u, v)` of widths `u, v` into `(v, u)` when `x` holds, else the identity. -/
noncomputable def legCross (a : kˣ) (x : Bool) (p : ℕ × ℕ) : Module.End k (ModelSpace k) :=
  if x then bundleX (a : k) (eA a) 0 p.1 p.2 else 1

variable {N : ℕ}

/-- **The slot words of the glued tree** at depth `d`: the dumbbell, or the projected and crossed opened word of the
network glued into the slot. -/
noncomputable def glueD (G : GlueTree N) (a : kˣ) : ℕ → Fin N → Fin 5 → Module.End k (ModelSpace k)
  | 0, n, m => net15jDumb a (G.J n) (G.I n) m
  | d + 1, n, m =>
    match G.kid n m with
    | none => net15jDumb a (G.J n) (G.I n) m
    | some (c, m', xl, xu) =>
      Qab (a ^ 2) (slotUp (G.J n) m).1 (slotUp (G.J n) m).2 * legCross a xu (slotLow (G.J c) m') *
        net15jOpenAt (G.J c) a (glueD G a d c) m' * legCross a xl (slotLow (G.J n) m) *
          Qab (a ^ 2) (slotLow (G.J n) m).1 (slotLow (G.J n) m).2

/-- **The glued word of the tree** at depth `d`, closed at the network `root`. -/
noncomputable def glueWord (G : GlueTree N) (a : kˣ) (d : ℕ) (root : Fin N) : Module.End k (ModelSpace k) :=
  net15jD a (G.J root) (glueD G a d root)

/-- **The glued slots match in widths**: the opened network `c` at `m'` goes from its upper legs to its lower legs,
which must carry as many strands as the lower and the upper legs of the slot `m` of `n`. -/
def GlueFits (G : GlueTree N) : Prop :=
  ∀ n m c m' xl xu, G.kid n m = some (c, m', xl, xu) →
    Blk15.upW (G.J c) m' = Blk15.lowW (G.J n) m ∧ Blk15.lowW (G.J c) m' = Blk15.upW (G.J n) m

/-- The leg crossing is a Temperley–Lieb word on its two legs. -/
lemma isTLWord_legCross (a : kˣ) (x : Bool) (p : ℕ × ℕ) :
    IsTLWord (a ^ 2) (p.1 + p.2) (p.1 + p.2) (legCross (k := k) a x p) := by
  unfold legCross
  cases x
  · exact IsTLWord.one _
  · exact isTLWord_bundleX a (by omega)

/-- **Every slot word of the glued tree is a Temperley–Lieb word** from the lower to the upper legs of its slot. -/
theorem isTLWord_glueD (G : GlueTree N) (hfit : GlueFits G) (a : kˣ) (hT : ∀ n, Net15jAdmissible (G.J n) (G.I n)) :
    ∀ d n m, IsTLWord (a ^ 2) (Blk15.lowW (G.J n) m) (Blk15.upW (G.J n) m) (glueD (k := k) G a d n m) := by
  intro d
  induction d with
  | zero => intro n m; exact isTLWord_net15jDumb (G.J n) (G.I n) a (hT n) m
  | succ d ih =>
    intro n m
    unfold glueD
    split
    · exact isTLWord_net15jDumb (G.J n) (G.I n) a (hT n) m
    · rename_i c m' xl xu hk
      obtain ⟨h1, h2⟩ := hfit n m c m' xl xu hk
      have hO := isTLWord_net15jOpenAt (G.J c) a (glueD G a d c) m' (fun m'' _ => ih c m'')
      have hQu := isTLWord_Qab (k := k) (a ^ 2) (slotUp (G.J n) m).1 (slotUp (G.J n) m).2
      have hQl := isTLWord_Qab (k := k) (a ^ 2) (slotLow (G.J n) m).1 (slotLow (G.J n) m).2
      have hXu := isTLWord_legCross (k := k) a xu (slotLow (G.J c) m')
      have hXl := isTLWord_legCross (k := k) a xl (slotLow (G.J n) m)
      unfold Blk15.lowW Blk15.upW at h1 h2 hO ⊢
      rw [h1] at hO
      rw [h2] at hXu hO
      exact (((hQu.mul hXu).mul hO).mul hXl).mul hQl

/-- The leg crossing has continuous entries in the angle, on every window. -/
lemma entryCont_legCross (θ₀ : ℝ) (x : Bool) (p : ℕ × ℕ) (w : ℕ) :
    EntryCont (p.1 + p.2 + w) (p.1 + p.2 + w) (fun θ => legCross (aHalf θ) x p) θ₀ := by
  cases x
  · exact (EntryCont.one _ θ₀).congr fun θ => by simp [legCross]
  · exact (entryCont_bundleX (N := p.1 + p.2 + w) θ₀ 0 p.1 p.2 (by omega)).congr fun θ => by simp [legCross]

/-- **Every slot word of the glued tree has continuous entries** at a root of unity, on every window. -/
theorem entryCont_glueD (G : GlueTree N) (hfit : GlueFits G) {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (hJ : ∀ n s, G.J n s ≤ r - 2) (hI : ∀ n m, G.I n m ≤ r - 2) (hT : ∀ n, Net15jAdmissible (G.J n) (G.I n)) :
    ∀ d n m w, EntryCont (Blk15.lowW (G.J n) m + w) (Blk15.upW (G.J n) m + w)
      (fun θ => glueD G (aHalf θ) d n m) θ₀ := by
  have hd : ∀ j, j ≤ r - 2 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr hj
  intro d
  induction d with
  | zero => intro n m w; exact entryCont_net15jDumb (G.J n) (G.I n) hθ₀ hr (hJ n) (hI n) (hT n) m w
  | succ d ih =>
    intro n m w
    cases hk : G.kid n m with
    | none =>
      refine (entryCont_net15jDumb (G.J n) (G.I n) hθ₀ hr (hJ n) (hI n) (hT n) m w).congr fun θ => ?_
      simp only [glueD, hk]
    | some val =>
      obtain ⟨c, m', xl, xu⟩ := val
      obtain ⟨h1, h2⟩ := hfit n m c m' xl xu hk
      have hO := entryCont_net15jOpenAt (G.J c) θ₀ m' (D := fun θ => glueD G (aHalf θ) d c)
        (fun θ m'' _ => by rw [← aHalf_sq]; exact isTLWord_glueD G hfit (aHalf θ) hT d c m'') (fun m'' _ w' => ih c m'' w') w
      obtain ⟨l1, l2, u1, u2⟩ := slot_legs_le (G.J n) (hJ n) m
      have hQu := entryCont_Qab (N := Blk15.upW (G.J n) m + w) (a := (slotUp (G.J n) m).1)
        (b := (slotUp (G.J n) m).2) (by unfold Blk15.upW; omega) θ₀
        (fun j hj => hd j (le_trans hj (max_le u1 u2)))
      have hQl := entryCont_Qab (N := Blk15.lowW (G.J n) m + w) (a := (slotLow (G.J n) m).1)
        (b := (slotLow (G.J n) m).2) (by unfold Blk15.lowW; omega) θ₀
        (fun j hj => hd j (le_trans hj (max_le l1 l2)))
      have hXu := entryCont_legCross θ₀ xu (slotLow (G.J c) m') w
      have hXl := entryCont_legCross θ₀ xl (slotLow (G.J n) m) w
      have e1 : (slotLow (G.J c) m').1 + (slotLow (G.J c) m').2 + w = Blk15.upW (G.J n) m + w := by
        rw [← h2]; rfl
      have e2 : (slotLow (G.J n) m).1 + (slotLow (G.J n) m).2 + w = Blk15.lowW (G.J n) m + w := rfl
      rw [e1] at hXu
      rw [e2] at hXl
      rw [h1, h2] at hO
      refine ((((hQu.mul hXu).mul hO).mul hXl).mul hQl).congr fun θ => ?_
      simp only [glueD, hk, aHalf_sq]

/-- The word between the projector pairs of a glued slot: the crossed opened word of the glued network. -/
noncomputable def glueX (G : GlueTree N) (a : kˣ) (d : ℕ) (c : Fin N) (m' : Fin 5) (xl xu : Bool) (n : Fin N)
    (m : Fin 5) : Module.End k (ModelSpace k) :=
  legCross a xu (slotLow (G.J c) m') * net15jOpenAt (G.J c) a (glueD G a d c) m' * legCross a xl (slotLow (G.J n) m)

/-- A glued slot word is the crossed opened word between the projector pairs of the slot. -/
lemma glueD_succ_of_kid (G : GlueTree N) (a : kˣ) (d : ℕ) {n : Fin N} {m : Fin 5} {c : Fin N} {m' : Fin 5}
    {xl xu : Bool} (hk : G.kid n m = some (c, m', xl, xu)) :
    glueD G a (d + 1) n m = Qab (a ^ 2) (slotUp (G.J n) m).1 (slotUp (G.J n) m).2 * glueX G a d c m' xl xu n m *
      Qab (a ^ 2) (slotLow (G.J n) m).1 (slotLow (G.J n) m).2 := by
  simp only [glueD, hk, glueX, mul_assoc]

/-- **Gluing at one slot of the glued tree, at the root of unity of level `r ≥ 3`**, for every leg colour: the closed word with the glued network in the slot
`m` of `n` (any words in the other slots) is the double sum over the common channels within the level of `κ⁻¹ κ⁻¹`
times the Schur coefficient of the crossed opened word times the closed word with that channel's dumbbell in the slot.
-/
theorem closedVal_glueSlot_root (G : GlueTree N) (hfit : GlueFits G) {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀)
    (hr : 2 ≤ r) (hJ : ∀ n s, G.J n s ≤ r - 2) (hI : ∀ n m, G.I n m ≤ r - 2)
    (hT : ∀ n, Net15jAdmissible (G.J n) (G.I n)) (hr3 : 3 ≤ r) (d : ℕ) {n : Fin N} {m : Fin 5} {c : Fin N}
    {m' : Fin 5} {xl xu : Bool} (hk : G.kid n m = some (c, m', xl, xu)) {D : ℝ → Fin 5 → Module.End ℂ (ModelSpace ℂ)}
    (hD : ∀ θ m'', m'' ≠ m → IsTLWord (qE θ) (Blk15.lowW (G.J n) m'') (Blk15.upW (G.J n) m'') (D θ m''))
    (hDc : ∀ m'', m'' ≠ m → ∀ w, EntryCont (Blk15.lowW (G.J n) m'' + w) (Blk15.upW (G.J n) m'' + w)
      (fun θ => D θ m'') θ₀) :
    closedVal (net15jD (aHalf θ₀) (G.J n) (Function.update (D θ₀) m (glueD G (aHalf θ₀) (d + 1) n m))) =
      ∑ i ∈ chanR r (slotLow (G.J n) m).1 (slotLow (G.J n) m).2, ∑ j ∈ chanR r (slotUp (G.J n) m).1 (slotUp (G.J n) m).2,
        if (slotLow (G.J n) m).1 + (slotLow (G.J n) m).2 - 2 * i = (slotUp (G.J n) m).1 + (slotUp (G.J n) m).2 - 2 * j
        then (kapRec (qE θ₀) (slotUp (G.J n) m).1 (slotUp (G.J n) m).2 j)⁻¹ *
            (kapRec (qE θ₀) (slotLow (G.J n) m).1 (slotLow (G.J n) m).2 i)⁻¹ *
            schurCoef (qE θ₀) (slotLow (G.J n) m).1 (slotLow (G.J n) m).2 (slotUp (G.J n) m).1 (slotUp (G.J n) m).2
              (glueX G (aHalf θ₀) d c m' xl xu n m) i *
            closedVal (net15jD (aHalf θ₀) (G.J n) (Function.update (D θ₀) m
              (Vop (qE θ₀) (slotUp (G.J n) m).1 (slotUp (G.J n) m).2 j *
                Wop (qE θ₀) (slotLow (G.J n) m).1 (slotLow (G.J n) m).2 i)))
        else 0 := by
  obtain ⟨h1, h2⟩ := hfit n m c m' xl xu hk
  -- the crossed opened word as a family in the angle
  have hX : ∀ θ, IsTLWord (qE θ) (Blk15.lowW (G.J n) m) (Blk15.upW (G.J n) m) (glueX G (aHalf θ) d c m' xl xu n m) := by
    intro θ
    have hO := isTLWord_net15jOpenAt (G.J c) (aHalf θ) (glueD G (aHalf θ) d c) m'
      (fun m'' _ => isTLWord_glueD G hfit (aHalf θ) hT d c m'')
    have hXu := isTLWord_legCross (k := ℂ) (aHalf θ) xu (slotLow (G.J c) m')
    have hXl := isTLWord_legCross (k := ℂ) (aHalf θ) xl (slotLow (G.J n) m)
    rw [aHalf_sq] at hO hXu hXl
    unfold Blk15.lowW Blk15.upW at h1 h2 hO ⊢
    rw [h1] at hO
    rw [h2] at hXu hO
    exact (hXu.mul hO).mul hXl
  have hXc : ∀ w, EntryCont (Blk15.lowW (G.J n) m + w) (Blk15.upW (G.J n) m + w)
      (fun θ => glueX G (aHalf θ) d c m' xl xu n m) θ₀ := by
    intro w
    have hO := entryCont_net15jOpenAt (G.J c) θ₀ m' (D := fun θ => glueD G (aHalf θ) d c)
      (fun θ m'' _ => by rw [← aHalf_sq]; exact isTLWord_glueD G hfit (aHalf θ) hT d c m'')
      (fun m'' _ w' => entryCont_glueD G hfit hθ₀ hr hJ hI hT d c m'' w') w
    have hXu := entryCont_legCross θ₀ xu (slotLow (G.J c) m') w
    have hXl := entryCont_legCross θ₀ xl (slotLow (G.J n) m) w
    have e1 : (slotLow (G.J c) m').1 + (slotLow (G.J c) m').2 + w = Blk15.upW (G.J n) m + w := by rw [← h2]; rfl
    have e2 : (slotLow (G.J n) m).1 + (slotLow (G.J n) m).2 + w = Blk15.lowW (G.J n) m + w := rfl
    rw [e1] at hXu
    rw [e2] at hXl
    rw [h1, h2] at hO
    exact ((hXu.mul hO).mul hXl).congr fun θ => rfl
  have key := closedVal_net15jD_slot_glue_root_gen (G.J n) hθ₀ hr m (D := D) hD hDc
    (slot_legs_le (G.J n) (hJ n) m).1 (slot_legs_le (G.J n) (hJ n) m).2.1
    (slot_legs_le (G.J n) (hJ n) m).2.2.1 (slot_legs_le (G.J n) (hJ n) m).2.2.2 hX hXc _
    (schur_hS_root hθ₀ hr3 _ _ _ _ (hX θ₀))
  rw [glueD_succ_of_kid G (aHalf θ₀) d hk, aHalf_sq]
  exact key

/-- **The Schur coefficient of a glued slot is the glued network itself**: the trace of the crossed opened word between
a dual vertex of the upper legs and a vertex of the lower legs of the slot is the closed glued network `c` with the
crossed dumbbell of that channel in its slot `m'`. -/
theorem schurCoef_glueX (G : GlueTree N) (hfit : GlueFits G) (a : kˣ) (hT : ∀ n, Net15jAdmissible (G.J n) (G.I n))
    (d : ℕ) {n : Fin N} {m : Fin 5} {c : Fin N} {m' : Fin 5} {xl xu : Bool} (hk : G.kid n m = some (c, m', xl, xu))
    (hlow : 1 ≤ Blk15.lowW (G.J c) m') (hup : 1 ≤ Blk15.upW (G.J c) m') {i : ℕ}
    (hil : i ≤ (slotLow (G.J n) m).1) (hil' : i ≤ (slotLow (G.J n) m).2)
    (hju : ((slotUp (G.J n) m).1 + (slotUp (G.J n) m).2 -
      ((slotLow (G.J n) m).1 + (slotLow (G.J n) m).2 - 2 * i)) / 2 ≤ (slotUp (G.J n) m).1)
    (hju' : ((slotUp (G.J n) m).1 + (slotUp (G.J n) m).2 -
      ((slotLow (G.J n) m).1 + (slotLow (G.J n) m).2 - 2 * i)) / 2 ≤ (slotUp (G.J n) m).2)
    (he : (slotUp (G.J n) m).1 + (slotUp (G.J n) m).2 - 2 * (((slotUp (G.J n) m).1 + (slotUp (G.J n) m).2 -
      ((slotLow (G.J n) m).1 + (slotLow (G.J n) m).2 - 2 * i)) / 2) =
        (slotLow (G.J n) m).1 + (slotLow (G.J n) m).2 - 2 * i) :
    schurCoef (a ^ 2) (slotLow (G.J n) m).1 (slotLow (G.J n) m).2 (slotUp (G.J n) m).1 (slotUp (G.J n) m).2
        (glueX G a d c m' xl xu n m) i =
      closedVal (net15jD a (G.J c) (Function.update (glueD G a d c) m'
        (legCross a xl (slotLow (G.J n) m) * Vop (a ^ 2) (slotLow (G.J n) m).1 (slotLow (G.J n) m).2 i *
          Wop (a ^ 2) (slotUp (G.J n) m).1 (slotUp (G.J n) m).2
            (((slotUp (G.J n) m).1 + (slotUp (G.J n) m).2 -
              ((slotLow (G.J n) m).1 + (slotLow (G.J n) m).2 - 2 * i)) / 2) *
          legCross a xu (slotLow (G.J c) m')))) /
        chebD (loopVal (a ^ 2)) ((slotLow (G.J n) m).1 + (slotLow (G.J n) m).2 - 2 * i) := by
  obtain ⟨h1, h2⟩ := hfit n m c m' xl xu hk
  set l1 := (slotLow (G.J n) m).1
  set l2 := (slotLow (G.J n) m).2
  set u1 := (slotUp (G.J n) m).1
  set u2 := (slotUp (G.J n) m).2
  set j := (u1 + u2 - (l1 + l2 - 2 * i)) / 2 with hj
  set e := l1 + l2 - 2 * i with he'
  have hO := isTLWord_net15jOpenAt (G.J c) a (glueD G a d c) m' (fun m'' _ => isTLWord_glueD G hfit a hT d c m'')
  have hXu := isTLWord_legCross (k := k) a xu (slotLow (G.J c) m')
  have hXl := isTLWord_legCross (k := k) a xl (slotLow (G.J n) m)
  have hV := isTLWord_sh_Vop (k := k) (a ^ 2) (p := 0) (x := l1) (y := l2) (f := i) (m := e) hil hil' (by omega)
  have hW := isTLWord_sh_Wop (k := k) (a ^ 2) (p := 0) (x := u1) (y := u2) (f := j) (m := e) hju hju' (by omega)
  rw [sh_zero_left] at hV hW
  have hlw : Blk15.lowW (G.J n) m = l1 + l2 := rfl
  have hupw : Blk15.upW (G.J n) m = u1 + u2 := rfl
  have hc1 : (slotLow (G.J c) m').1 + (slotLow (G.J c) m').2 = u1 + u2 := by rw [← hupw, ← h2]; rfl
  rw [hc1] at hXu
  rw [h1, hlw, h2, hupw] at hO
  have hV' : IsTLWord (a ^ 2) e (l1 + l2) (Vop (a ^ 2) l1 l2 i) := hV.cast_counts rfl (by omega)
  have hW' : IsTLWord (a ^ 2) (u1 + u2) e (Wop (a ^ 2) u1 u2 j) := hW.cast_counts (by omega) (by omega)
  unfold schurCoef glueX
  rw [← he']
  congr 1
  -- cyclic moves of the trace: from the channel to the upper legs, then the opened word to the front
  rw [show Wop (a ^ 2) u1 u2 j * (legCross a xu (slotLow (G.J c) m') * net15jOpenAt (G.J c) a (glueD G a d c) m' *
      legCross a xl (slotLow (G.J n) m)) * Vop (a ^ 2) l1 l2 i =
      Wop (a ^ 2) u1 u2 j * (legCross a xu (slotLow (G.J c) m') * net15jOpenAt (G.J c) a (glueD G a d c) m' *
      legCross a xl (slotLow (G.J n) m) * Vop (a ^ 2) l1 l2 i) by simp only [mul_assoc]]
  rw [mtr_mul_comm_word (a ^ 2) hW' (((hXu.mul hO).mul hXl).mul hV')]
  rw [show legCross a xu (slotLow (G.J c) m') * net15jOpenAt (G.J c) a (glueD G a d c) m' *
      legCross a xl (slotLow (G.J n) m) * Vop (a ^ 2) l1 l2 i * Wop (a ^ 2) u1 u2 j =
      legCross a xu (slotLow (G.J c) m') * (net15jOpenAt (G.J c) a (glueD G a d c) m' *
      (legCross a xl (slotLow (G.J n) m) * Vop (a ^ 2) l1 l2 i * Wop (a ^ 2) u1 u2 j)) by simp only [mul_assoc]]
  rw [mtr_mul_comm_word (a ^ 2) hXu (hO.mul ((hXl.mul hV').mul hW'))]
  have hZ : IsTLWord (a ^ 2) (Blk15.lowW (G.J c) m') (Blk15.upW (G.J c) m')
      (legCross a xl (slotLow (G.J n) m) * Vop (a ^ 2) l1 l2 i * Wop (a ^ 2) u1 u2 j *
        legCross a xu (slotLow (G.J c) m')) := by
    rw [h1, h2, hlw, hupw]; exact ((hXl.mul hV').mul hW').mul hXu
  rw [closedVal_net15jD_eq_mtr_openAt (G.J c) a (glueD G a d c) m' (fun m'' _ => isTLWord_glueD G hfit a hT d c m'')
    hlow hup hZ, h2, hupw]
  simp only [mul_assoc]

/-- **Channel dumbbells at a set of slots**: the slotted network with the dumbbell of the channel `e m` in each slot
`m ∈ S` and the dumbbells of `I` elsewhere is the 15j network with the tetrahedron colours `I` changed to `e` on `S`. -/
theorem net15jD_channels (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (S : Finset (Fin 5)) (e : Fin 5 → ℕ)
    (hT : Net15jAdmissible J (fun m => if m ∈ S then e m else I m)) :
    net15jD a J (fun m => if m ∈ S then
        Vop (a ^ 2) (slotUp J m).1 (slotUp J m).2 (arms15 (slotUp J m).1 (slotUp J m).2 (e m)) *
          Wop (a ^ 2) (slotLow J m).1 (slotLow J m).2 (arms15 (slotLow J m).1 (slotLow J m).2 (e m))
        else net15jDumb a J I m) =
      net15j a J (fun m => if m ∈ S then e m else I m) := by
  rw [net15j_eq_net15jD a J _ hT]
  congr 1
  funext m
  by_cases h : m ∈ S
  · simp only [h, ite_true, net15jDumb]
  · simp only [h, ite_false, net15jDumb]

/-- The channel functions on a set of slots: the channel `A m` on the slots of `S`, `0` elsewhere. -/
def chanFns (S : Finset (Fin 5)) (A : Fin 5 → Finset ℕ) : Finset (Fin 5 → ℕ) :=
  Fintype.piFinset fun m => if m ∈ S then A m else {0}

/-- **Splitting a sum over channel functions** at a new slot `a`. -/
lemma sum_chanFns_insert {M : Type*} [AddCommMonoid M] {a : Fin 5} {S : Finset (Fin 5)} (ha : a ∉ S)
    (A : Fin 5 → Finset ℕ) (F : (Fin 5 → ℕ) → M) :
    ∑ f ∈ chanFns (insert a S) A, F f = ∑ x ∈ A a, ∑ g ∈ chanFns S A, F (Function.update g a x) := by
  rw [← Finset.sum_product' (f := fun x g => F (Function.update g a x))]
  refine Finset.sum_nbij' (fun f => (f a, Function.update f a 0)) (fun p => Function.update p.2 a p.1) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    simp only [chanFns, Fintype.mem_piFinset, Finset.mem_product] at hf ⊢
    refine ⟨by simpa using hf a, fun m => ?_⟩
    by_cases hm : m = a
    · subst hm; simp [ha]
    · have := hf m
      simp only [Function.update_of_ne hm, Finset.mem_insert, hm, false_or] at this ⊢
      exact this
  · intro p hp
    simp only [chanFns, Fintype.mem_piFinset, Finset.mem_product] at hp ⊢
    intro m
    by_cases hm : m = a
    · subst hm; simpa using hp.1
    · have := hp.2 m
      simp only [Function.update_of_ne hm, Finset.mem_insert, hm, false_or]
      exact this
  · intro f hf
    simp only [chanFns, Fintype.mem_piFinset] at hf
    funext m
    by_cases hm : m = a
    · subst hm; simp
    · simp [Function.update_of_ne hm]
  · intro p hp
    simp only [chanFns, Fintype.mem_piFinset, Finset.mem_product] at hp
    have h0 : p.2 a = 0 := by simpa [ha] using hp.2 a
    ext1
    · simp
    · funext m
      by_cases hm : m = a
      · subst hm; simp [h0]
      · simp [Function.update_of_ne hm]
  · intro f _
    simp

/-- The coefficient of a glued slot `m` of `n` on the channels `i` (lower legs) and `j` (upper legs): `κ_j⁻¹ κ_i⁻¹` times
the Schur coefficient of the crossed opened word when the channels agree, `0` otherwise. -/
noncomputable def glueCoef (G : GlueTree N) (θ₀ : ℝ) (d : ℕ) (n : Fin N) (m : Fin 5) (i j : ℕ) : ℂ :=
  match G.kid n m with
  | none => 0
  | some (c, m', xl, xu) =>
    if (slotLow (G.J n) m).1 + (slotLow (G.J n) m).2 - 2 * i = (slotUp (G.J n) m).1 + (slotUp (G.J n) m).2 - 2 * j
    then (kapRec (qE θ₀) (slotUp (G.J n) m).1 (slotUp (G.J n) m).2 j)⁻¹ *
        (kapRec (qE θ₀) (slotLow (G.J n) m).1 (slotLow (G.J n) m).2 i)⁻¹ *
        schurCoef (qE θ₀) (slotLow (G.J n) m).1 (slotLow (G.J n) m).2 (slotUp (G.J n) m).1 (slotUp (G.J n) m).2
          (glueX G (aHalf θ₀) d c m' xl xu n m) i
    else 0

/-- The channel dumbbell of the slot `m` of `n`: the vertex of the upper legs on the channel `j` after the dual vertex
of the lower legs on the channel `i`. -/
noncomputable def chanDumb (G : GlueTree N) (θ : ℝ) (n : Fin N) (m : Fin 5) (i j : ℕ) :
    Module.End ℂ (ModelSpace ℂ) :=
  Vop (qE θ) (slotUp (G.J n) m).1 (slotUp (G.J n) m).2 j * Wop (qE θ) (slotLow (G.J n) m).1 (slotLow (G.J n) m).2 i

/-- A channel dumbbell on matching channels within its legs is a Temperley–Lieb word of the slot. -/
lemma isTLWord_chanDumb (G : GlueTree N) (θ : ℝ) (n : Fin N) (m : Fin 5) {i j : ℕ}
    (hi : i ≤ (slotLow (G.J n) m).1) (hi' : i ≤ (slotLow (G.J n) m).2) (hj : j ≤ (slotUp (G.J n) m).1)
    (hj' : j ≤ (slotUp (G.J n) m).2)
    (he : (slotLow (G.J n) m).1 + (slotLow (G.J n) m).2 - 2 * i = (slotUp (G.J n) m).1 + (slotUp (G.J n) m).2 - 2 * j) :
    IsTLWord (qE θ) (Blk15.lowW (G.J n) m) (Blk15.upW (G.J n) m) (chanDumb G θ n m i j) := by
  have hV := isTLWord_sh_Vop (k := ℂ) (qE θ) (p := 0) (x := (slotUp (G.J n) m).1) (y := (slotUp (G.J n) m).2) (f := j)
    (m := (slotUp (G.J n) m).1 + (slotUp (G.J n) m).2 - 2 * j) hj hj' (by omega)
  have hW := isTLWord_sh_Wop (k := ℂ) (qE θ) (p := 0) (x := (slotLow (G.J n) m).1) (y := (slotLow (G.J n) m).2) (f := i)
    (m := (slotLow (G.J n) m).1 + (slotLow (G.J n) m).2 - 2 * i) hi hi' (by omega)
  rw [sh_zero_left] at hV hW
  unfold chanDumb Blk15.lowW Blk15.upW
  exact (hV.cast_counts rfl (by omega)).mul (hW.cast_counts (by omega) he)

/-- A channel dumbbell on matching channels has continuous entries, on every window. -/
lemma entryCont_chanDumb (G : GlueTree N) {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (hJ : ∀ n s, G.J n s ≤ r - 2) (n : Fin N) (m : Fin 5) {i j : ℕ}
    (hi : i ≤ (slotLow (G.J n) m).1) (hi' : i ≤ (slotLow (G.J n) m).2) (hj : j ≤ (slotUp (G.J n) m).1)
    (hj' : j ≤ (slotUp (G.J n) m).2)
    (he : (slotLow (G.J n) m).1 + (slotLow (G.J n) m).2 - 2 * i = (slotUp (G.J n) m).1 + (slotUp (G.J n) m).2 - 2 * j)
    (hlev : (slotLow (G.J n) m).1 + (slotLow (G.J n) m).2 - 2 * i ≤ r - 2) (w : ℕ) :
    EntryCont (Blk15.lowW (G.J n) m + w) (Blk15.upW (G.J n) m + w) (fun θ => chanDumb G θ n m i j) θ₀ := by
  obtain ⟨l1, l2, u1, u2⟩ := slot_legs_le (G.J n) (hJ n) m
  have hd : ∀ t, t < r - 1 → chebD (loopVal (qE θ₀)) t ≠ 0 := fun t ht => hθ₀.chebD_ne hr (by omega)
  have hV := entryCont_sh_Vop (p := 0) (x := (slotUp (G.J n) m).1) (y := (slotUp (G.J n) m).2) (f := j)
    (m := (slotLow (G.J n) m).1 + (slotLow (G.J n) m).2 - 2 * i + w) (N := r - 1) θ₀ hj hj' (by omega) (by omega)
    (by omega) (by omega) hd
  have hW := entryCont_sh_Wop (p := 0) (x := (slotLow (G.J n) m).1) (y := (slotLow (G.J n) m).2) (f := i)
    (m := (slotLow (G.J n) m).1 + (slotLow (G.J n) m).2 - 2 * i + w) (N := r - 1) θ₀ hi hi' (by omega) (by omega)
    (by omega) (by omega) hd
  have e1 : (slotLow (G.J n) m).1 + (slotLow (G.J n) m).2 - 2 * i + w + 2 * j = Blk15.upW (G.J n) m + w := by
    unfold Blk15.upW; omega
  have e2 : (slotLow (G.J n) m).1 + (slotLow (G.J n) m).2 - 2 * i + w + 2 * i = Blk15.lowW (G.J n) m + w := by
    unfold Blk15.lowW; omega
  rw [e1] at hV
  rw [e2] at hW
  exact (hV.mul hW).congr fun θ => by simp only [sh_zero_left, chanDumb]

/-- **Gluing at a set of slots of a node, at the root of unity**: the closed word with the glued networks in the slots
`S` of `n` (any words elsewhere) is the sum over the channel functions on `S` of the product of the slot coefficients
times the closed word with the channel dumbbells in the slots of `S`. -/
theorem closedVal_glueSlots_root (G : GlueTree N) (hfit : GlueFits G) {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀)
    (hr : 2 ≤ r) (hJ : ∀ n s, G.J n s ≤ r - 2) (hI : ∀ n m, G.I n m ≤ r - 2)
    (hT : ∀ n, Net15jAdmissible (G.J n) (G.I n)) (hr3 : 3 ≤ r) (d : ℕ) (n : Fin N) (S : Finset (Fin 5))
    (hS : ∀ m ∈ S, (G.kid n m).isSome) :
    ∀ {D : ℝ → Fin 5 → Module.End ℂ (ModelSpace ℂ)},
    (∀ θ m, m ∉ S → IsTLWord (qE θ) (Blk15.lowW (G.J n) m) (Blk15.upW (G.J n) m) (D θ m)) →
    (∀ m, m ∉ S → ∀ w, EntryCont (Blk15.lowW (G.J n) m + w) (Blk15.upW (G.J n) m + w) (fun θ => D θ m) θ₀) →
    closedVal (net15jD (aHalf θ₀) (G.J n) (fun m => if m ∈ S then glueD G (aHalf θ₀) (d + 1) n m else D θ₀ m)) =
      ∑ i ∈ chanFns S (fun m => chanR r (slotLow (G.J n) m).1 (slotLow (G.J n) m).2),
        ∑ j ∈ chanFns S (fun m => chanR r (slotUp (G.J n) m).1 (slotUp (G.J n) m).2),
          (∏ m ∈ S, glueCoef G θ₀ d n m (i m) (j m)) *
            closedVal (net15jD (aHalf θ₀) (G.J n) (fun m => if m ∈ S then chanDumb G θ₀ n m (i m) (j m) else D θ₀ m)) := by
  induction S using Finset.induction_on with
  | empty =>
    intro D _ _
    simp [chanFns]
  | insert a S ha ih =>
    intro D hD hDc
    have hS' : ∀ m ∈ S, (G.kid n m).isSome := fun m hm => hS m (Finset.mem_insert_of_mem hm)
    obtain ⟨⟨c, m', xl, xu⟩, hk⟩ := Option.isSome_iff_exists.1 (hS a (Finset.mem_insert_self a S))
    -- the slot words with the slots of `S` glued, as a family
    set Dθ : ℝ → Fin 5 → Module.End ℂ (ModelSpace ℂ) := fun θ m => if m ∈ S then glueD G (aHalf θ) (d + 1) n m else D θ m
      with hDθ
    have hDθw : ∀ θ m, m ≠ a → IsTLWord (qE θ) (Blk15.lowW (G.J n) m) (Blk15.upW (G.J n) m) (Dθ θ m) := by
      intro θ m hm
      simp only [hDθ]
      split_ifs with hmS
      · rw [← aHalf_sq]; exact isTLWord_glueD G hfit (aHalf θ) hT (d + 1) n m
      · exact hD θ m (by simp [hm, hmS])
    have hDθc : ∀ m, m ≠ a → ∀ w, EntryCont (Blk15.lowW (G.J n) m + w) (Blk15.upW (G.J n) m + w)
        (fun θ => Dθ θ m) θ₀ := by
      intro m hm w
      by_cases hmS : m ∈ S
      · exact (entryCont_glueD G hfit hθ₀ hr hJ hI hT (d + 1) n m w).congr fun θ => by simp [hDθ, hmS]
      · exact (hDc m (by simp [hm, hmS]) w).congr fun θ => by simp [hDθ, hmS]
    have e0 : (fun m => if m ∈ insert a S then glueD G (aHalf θ₀) (d + 1) n m else D θ₀ m) =
        Function.update (Dθ θ₀) a (glueD G (aHalf θ₀) (d + 1) n a) := by
      funext m
      by_cases hma : m = a
      · subst hma; simp
      · simp [hDθ, hma]
    rw [e0, closedVal_glueSlot_root G hfit hθ₀ hr hJ hI hT hr3 d hk hDθw hDθc,
      sum_chanFns_insert ha]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_comm, sum_chanFns_insert ha]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.sum_comm]
    -- the coefficient of the slot `a` and the rest
    have hcoef : ∀ g h : Fin 5 → ℕ, (∏ m ∈ insert a S, glueCoef G θ₀ d n m (Function.update g a x m)
        (Function.update h a y m)) = glueCoef G θ₀ d n a x y * ∏ m ∈ S, glueCoef G θ₀ d n m (g m) (h m) := by
      intro g h
      rw [Finset.prod_insert ha]
      simp only [Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun m hm => by
        have hma : m ≠ a := by rintro rfl; exact ha hm
        rw [Function.update_of_ne hma, Function.update_of_ne hma]
    simp only [hcoef]
    have hxa := mem_filter_channel hx
    have hya := mem_filter_channel hy
    by_cases he : (slotLow (G.J n) a).1 + (slotLow (G.J n) a).2 - 2 * x =
        (slotUp (G.J n) a).1 + (slotUp (G.J n) a).2 - 2 * y
    · -- glue the remaining slots with the channel dumbbell in the slot `a`
      have key := ih hS' (D := fun θ m => if m = a then chanDumb G θ n a x y else D θ m)
        (fun θ m hm => by
          split_ifs with hma
          · subst hma; exact isTLWord_chanDumb G θ n m hxa.1 hxa.2.1 hya.1 hya.2.1 he
          · exact hD θ m (by simp [hma, hm]))
        (fun m hm w => by
          by_cases hma : m = a
          · subst hma
            exact (entryCont_chanDumb G hθ₀ hr hJ n m hxa.1 hxa.2.1 hya.1 hya.2.1 he (by omega) w).congr
              fun θ => by simp
          · exact (hDc m (by simp [hma, hm]) w).congr fun θ => by simp [hma])
      have e1 : Function.update (Dθ θ₀) a (Vop (qE θ₀) (slotUp (G.J n) a).1 (slotUp (G.J n) a).2 y *
          Wop (qE θ₀) (slotLow (G.J n) a).1 (slotLow (G.J n) a).2 x) =
          fun m => if m ∈ S then glueD G (aHalf θ₀) (d + 1) n m else
            (if m = a then chanDumb G θ₀ n a x y else D θ₀ m) := by
        funext m
        by_cases hma : m = a
        · subst hma; simp [ha, chanDumb]
        · simp [hDθ, hma]
      simp only [he, ↓reduceIte]
      rw [e1, key, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      have e2 : (fun m => if m ∈ S then chanDumb G θ₀ n m (g m) (h m) else
          (if m = a then chanDumb G θ₀ n a x y else D θ₀ m)) =
          fun m => if m ∈ insert a S then chanDumb G θ₀ n m (Function.update g a x m) (Function.update h a y m)
            else D θ₀ m := by
        funext m
        by_cases hma : m = a
        · subst hma; simp [ha]
        · by_cases hmS : m ∈ S
          · simp [hmS, Function.update_of_ne hma]
          · simp [hmS, hma]
      rw [e2]
      simp only [glueCoef, hk, he, ↓reduceIte]
      ring
    · simp only [he, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun h _ => ?_
      simp [glueCoef, hk, he]

/-- The slots of `n` that carry a glued network. -/
def kidSet (G : GlueTree N) (n : Fin N) : Finset (Fin 5) := Finset.univ.filter fun m => (G.kid n m).isSome

/-- A slot without a glued network keeps its dumbbell at every depth. -/
lemma glueD_of_kid_none (G : GlueTree N) (a : kˣ) {n : Fin N} {m : Fin 5} (h : G.kid n m = none) :
    ∀ d, glueD G a d n m = net15jDumb a (G.J n) (G.I n) m
  | 0 => rfl
  | d + 1 => by simp only [glueD, h]

/-- The crossed channel dumbbell put into the slot `m'` of a glued network `c` by its parent slot `m` of `n` on the
channel `i` of the lower legs of `m`. -/
noncomputable def crossDumb (G : GlueTree N) (θ : ℝ) (n : Fin N) (m : Fin 5) (c : Fin N) (m' : Fin 5) (xl xu : Bool)
    (i : ℕ) : Module.End ℂ (ModelSpace ℂ) :=
  legCross (aHalf θ) xl (slotLow (G.J n) m) * Vop (qE θ) (slotLow (G.J n) m).1 (slotLow (G.J n) m).2 i *
    Wop (qE θ) (slotUp (G.J n) m).1 (slotUp (G.J n) m).2
      (((slotUp (G.J n) m).1 + (slotUp (G.J n) m).2 - ((slotLow (G.J n) m).1 + (slotLow (G.J n) m).2 - 2 * i)) / 2) *
    legCross (aHalf θ) xu (slotLow (G.J c) m')

/-- **The expansion of the glued tree** at depth `d` below the node `n`, with the words `Z` in the slots of `n` that
carry no glued network: the sum over the channel functions on the glued slots of the product of the slot coefficients
(each `κ⁻¹ κ⁻¹` times the expansion of the glued network with the crossed channel dumbbell in its slot, over `Δ`) times
the closed word with the channel dumbbells in the glued slots. -/
noncomputable def treeExp (G : GlueTree N) (θ₀ : ℝ) {r : ℕ} (hr : 2 ≤ r) :
    ℕ → Fin N → (Fin 5 → Module.End ℂ (ModelSpace ℂ)) → ℂ
  | 0, n, Z => closedVal (net15jD (aHalf θ₀) (G.J n)
      (fun m => if m ∈ kidSet G n then net15jDumb (aHalf θ₀) (G.J n) (G.I n) m else Z m))
  | d + 1, n, Z =>
    ∑ i ∈ chanFns (kidSet G n) (fun m => chanR r (slotLow (G.J n) m).1 (slotLow (G.J n) m).2),
      ∑ j ∈ chanFns (kidSet G n) (fun m => chanR r (slotUp (G.J n) m).1 (slotUp (G.J n) m).2),
        (∏ m ∈ kidSet G n,
          match G.kid n m with
          | none => 0
          | some (c, m', xl, xu) =>
            if (slotLow (G.J n) m).1 + (slotLow (G.J n) m).2 - 2 * i m =
                (slotUp (G.J n) m).1 + (slotUp (G.J n) m).2 - 2 * j m
            then (kapRec (qE θ₀) (slotUp (G.J n) m).1 (slotUp (G.J n) m).2 (j m))⁻¹ *
                (kapRec (qE θ₀) (slotLow (G.J n) m).1 (slotLow (G.J n) m).2 (i m))⁻¹ *
                (treeExp G θ₀ hr d c (fun m'' => if m'' = m' then crossDumb G θ₀ n m c m' xl xu (i m)
                  else net15jDumb (aHalf θ₀) (G.J c) (G.I c) m'') /
                  chebD (loopVal (qE θ₀)) ((slotLow (G.J n) m).1 + (slotLow (G.J n) m).2 - 2 * i m))
            else 0) *
          closedVal (net15jD (aHalf θ₀) (G.J n)
            (fun m => if m ∈ kidSet G n then chanDumb G θ₀ n m (i m) (j m) else Z m))

/-- A crossed channel dumbbell on a channel within the legs is a Temperley–Lieb word of the slot it fills. -/
lemma isTLWord_crossDumb (G : GlueTree N) (hfit : GlueFits G) (θ : ℝ) {n : Fin N} {m : Fin 5} {c : Fin N}
    {m' : Fin 5} {xl xu : Bool} (hk : G.kid n m = some (c, m', xl, xu)) {i : ℕ}
    (hi : i ≤ (slotLow (G.J n) m).1) (hi' : i ≤ (slotLow (G.J n) m).2)
    (hj : ((slotUp (G.J n) m).1 + (slotUp (G.J n) m).2 -
      ((slotLow (G.J n) m).1 + (slotLow (G.J n) m).2 - 2 * i)) / 2 ≤ (slotUp (G.J n) m).1)
    (hj' : ((slotUp (G.J n) m).1 + (slotUp (G.J n) m).2 -
      ((slotLow (G.J n) m).1 + (slotLow (G.J n) m).2 - 2 * i)) / 2 ≤ (slotUp (G.J n) m).2)
    (he : (slotUp (G.J n) m).1 + (slotUp (G.J n) m).2 - 2 * (((slotUp (G.J n) m).1 + (slotUp (G.J n) m).2 -
      ((slotLow (G.J n) m).1 + (slotLow (G.J n) m).2 - 2 * i)) / 2) =
        (slotLow (G.J n) m).1 + (slotLow (G.J n) m).2 - 2 * i) :
    IsTLWord (qE θ) (Blk15.lowW (G.J c) m') (Blk15.upW (G.J c) m') (crossDumb G θ n m c m' xl xu i) := by
  obtain ⟨h1, h2⟩ := hfit n m c m' xl xu hk
  have hV := isTLWord_sh_Vop (k := ℂ) (qE θ) (p := 0) (x := (slotLow (G.J n) m).1) (y := (slotLow (G.J n) m).2)
    (f := i) (m := (slotLow (G.J n) m).1 + (slotLow (G.J n) m).2 - 2 * i) hi hi' (by omega)
  have hW := isTLWord_sh_Wop (k := ℂ) (qE θ) (p := 0) (x := (slotUp (G.J n) m).1) (y := (slotUp (G.J n) m).2)
    (f := ((slotUp (G.J n) m).1 + (slotUp (G.J n) m).2 -
      ((slotLow (G.J n) m).1 + (slotLow (G.J n) m).2 - 2 * i)) / 2)
    (m := (slotLow (G.J n) m).1 + (slotLow (G.J n) m).2 - 2 * i) hj hj' (by omega)
  rw [sh_zero_left] at hV hW
  have hXl := isTLWord_legCross (k := ℂ) (aHalf θ) xl (slotLow (G.J n) m)
  have hXu := isTLWord_legCross (k := ℂ) (aHalf θ) xu (slotLow (G.J c) m')
  rw [aHalf_sq] at hXl hXu
  have hc1 : (slotLow (G.J c) m').1 + (slotLow (G.J c) m').2 = (slotUp (G.J n) m).1 + (slotUp (G.J n) m).2 := by
    have := h2; unfold Blk15.lowW Blk15.upW at this; exact this
  rw [hc1] at hXu
  unfold Blk15.lowW Blk15.upW at h1 h2 ⊢
  rw [h2, h1]
  exact ((hXl.mul (hV.cast_counts rfl (by omega))).mul (hW.cast_counts (by omega) rfl)).mul hXu

/-- A crossed channel dumbbell on a channel within the level has continuous entries, on every window. -/
lemma entryCont_crossDumb (G : GlueTree N) (hfit : GlueFits G) {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀)
    (hr : 2 ≤ r) (hJ : ∀ n s, G.J n s ≤ r - 2) {n : Fin N} {m : Fin 5} {c : Fin N} {m' : Fin 5} {xl xu : Bool}
    (hk : G.kid n m = some (c, m', xl, xu)) {i : ℕ}
    (hi : i ≤ (slotLow (G.J n) m).1) (hi' : i ≤ (slotLow (G.J n) m).2)
    (hj : ((slotUp (G.J n) m).1 + (slotUp (G.J n) m).2 -
      ((slotLow (G.J n) m).1 + (slotLow (G.J n) m).2 - 2 * i)) / 2 ≤ (slotUp (G.J n) m).1)
    (hj' : ((slotUp (G.J n) m).1 + (slotUp (G.J n) m).2 -
      ((slotLow (G.J n) m).1 + (slotLow (G.J n) m).2 - 2 * i)) / 2 ≤ (slotUp (G.J n) m).2)
    (he : (slotUp (G.J n) m).1 + (slotUp (G.J n) m).2 - 2 * (((slotUp (G.J n) m).1 + (slotUp (G.J n) m).2 -
      ((slotLow (G.J n) m).1 + (slotLow (G.J n) m).2 - 2 * i)) / 2) =
        (slotLow (G.J n) m).1 + (slotLow (G.J n) m).2 - 2 * i)
    (hlev : (slotLow (G.J n) m).1 + (slotLow (G.J n) m).2 - 2 * i ≤ r - 2) (w : ℕ) :
    EntryCont (Blk15.lowW (G.J c) m' + w) (Blk15.upW (G.J c) m' + w)
      (fun θ => crossDumb G θ n m c m' xl xu i) θ₀ := by
  obtain ⟨h1, h2⟩ := hfit n m c m' xl xu hk
  obtain ⟨l1, l2, u1, u2⟩ := slot_legs_le (G.J n) (hJ n) m
  have hd : ∀ t, t < r - 1 → chebD (loopVal (qE θ₀)) t ≠ 0 := fun t ht => hθ₀.chebD_ne hr (by omega)
  set e := (slotLow (G.J n) m).1 + (slotLow (G.J n) m).2 - 2 * i with he'
  set jj := ((slotUp (G.J n) m).1 + (slotUp (G.J n) m).2 - e) / 2 with hjj
  have hV := entryCont_sh_Vop (p := 0) (x := (slotLow (G.J n) m).1) (y := (slotLow (G.J n) m).2) (f := i)
    (m := e + w) (N := r - 1) θ₀ hi hi' (by omega) (by omega) (by omega) (by omega) hd
  have hW := entryCont_sh_Wop (p := 0) (x := (slotUp (G.J n) m).1) (y := (slotUp (G.J n) m).2) (f := jj)
    (m := e + w) (N := r - 1) θ₀ hj hj' (by omega) (by omega) (by omega) (by omega) hd
  have hXl := entryCont_legCross θ₀ xl (slotLow (G.J n) m) w
  have hXu := entryCont_legCross θ₀ xu (slotLow (G.J c) m') w
  have hc1 : (slotLow (G.J c) m').1 + (slotLow (G.J c) m').2 + w = Blk15.upW (G.J n) m + w := by
    rw [← h2]; rfl
  rw [hc1] at hXu
  have e1 : e + w + 2 * i = Blk15.lowW (G.J n) m + w := by unfold Blk15.lowW; omega
  have e2 : e + w + 2 * jj = Blk15.upW (G.J n) m + w := by unfold Blk15.upW; omega
  rw [e1] at hV
  rw [e2] at hW
  rw [h1, h2]
  exact (((hXl.mul hV).mul hW).mul hXu).congr fun θ => by simp only [sh_zero_left, crossDumb]; rfl

/-- **The glued tree is its expansion**: at a root of unity of level `r ≥ 3`, on a family whose glued networks never
carry a glued network in the slot they are opened at (`hcons`) and whose glued slots are not empty on either side
(`hwid`; single legs may be coloured `0`), the closed word of a node with its
glued slots filled at depth `d` (any words `Z` elsewhere) is the expansion `treeExp` of the tree below it. -/
theorem closedVal_glue_treeExp (G : GlueTree N) (hfit : GlueFits G)
    (hcons : ∀ n m c m' xl xu, G.kid n m = some (c, m', xl, xu) → G.kid c m' = none)
    (hwid : ∀ n m, (G.kid n m).isSome → 1 ≤ Blk15.lowW (G.J n) m ∧ 1 ≤ Blk15.upW (G.J n) m)
    {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (hr3 : 3 ≤ r) (hJ : ∀ n s, G.J n s ≤ r - 2)
    (hI : ∀ n m, G.I n m ≤ r - 2) (hT : ∀ n, Net15jAdmissible (G.J n) (G.I n)) :
    ∀ d n {Z : ℝ → Fin 5 → Module.End ℂ (ModelSpace ℂ)},
    (∀ θ m, m ∉ kidSet G n → IsTLWord (qE θ) (Blk15.lowW (G.J n) m) (Blk15.upW (G.J n) m) (Z θ m)) →
    (∀ m, m ∉ kidSet G n → ∀ w, EntryCont (Blk15.lowW (G.J n) m + w) (Blk15.upW (G.J n) m + w)
      (fun θ => Z θ m) θ₀) →
    closedVal (net15jD (aHalf θ₀) (G.J n)
        (fun m => if m ∈ kidSet G n then glueD G (aHalf θ₀) d n m else Z θ₀ m)) = treeExp G θ₀ hr d n (Z θ₀) := by
  intro d
  induction d with
  | zero => intro n Z _ _; rfl
  | succ d ih =>
    intro n Z hZ hZc
    rw [closedVal_glueSlots_root G hfit hθ₀ hr hJ hI hT hr3 d n (kidSet G n)
      (fun m hm => (Finset.mem_filter.1 hm).2) hZ hZc]
    simp only [treeExp]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    congr 1
    refine Finset.prod_congr rfl fun m hm => ?_
    have hiS := (Fintype.mem_piFinset.1 hi) m
    have hjS := (Fintype.mem_piFinset.1 hj) m
    simp only [hm, ↓reduceIte] at hiS hjS
    have hib := mem_filter_channel hiS
    have hjb := mem_filter_channel hjS
    unfold glueCoef
    cases hk : G.kid n m with
    | none => rfl
    | some val =>
      obtain ⟨c, m', xl, xu⟩ := val
      simp only
      split_ifs with he
      · congr 1
        obtain ⟨h1, h2⟩ := hfit n m c m' xl xu hk
        obtain ⟨hwl, hwu⟩ := hwid n m (by rw [hk]; rfl)
        have hjj : ((slotUp (G.J n) m).1 + (slotUp (G.J n) m).2 -
            ((slotLow (G.J n) m).1 + (slotLow (G.J n) m).2 - 2 * i m)) / 2 = j m := by omega
        have hju : ((slotUp (G.J n) m).1 + (slotUp (G.J n) m).2 -
            ((slotLow (G.J n) m).1 + (slotLow (G.J n) m).2 - 2 * i m)) / 2 ≤ (slotUp (G.J n) m).1 := by
          rw [hjj]; exact hjb.1
        have hju' : ((slotUp (G.J n) m).1 + (slotUp (G.J n) m).2 -
            ((slotLow (G.J n) m).1 + (slotLow (G.J n) m).2 - 2 * i m)) / 2 ≤ (slotUp (G.J n) m).2 := by
          rw [hjj]; exact hjb.2.1
        have he' : (slotUp (G.J n) m).1 + (slotUp (G.J n) m).2 - 2 * (((slotUp (G.J n) m).1 +
            (slotUp (G.J n) m).2 - ((slotLow (G.J n) m).1 + (slotLow (G.J n) m).2 - 2 * i m)) / 2) =
            (slotLow (G.J n) m).1 + (slotLow (G.J n) m).2 - 2 * i m := by rw [hjj]; omega
        have hlow : 1 ≤ Blk15.lowW (G.J c) m' := by rw [h2]; exact hwu
        have hup : 1 ≤ Blk15.upW (G.J c) m' := by rw [h1]; exact hwl
        have hS := schurCoef_glueX G hfit (aHalf θ₀) hT d hk hlow hup hib.1 hib.2.1 hju hju' he'
        rw [aHalf_sq] at hS
        rw [hS]
        congr 1
        -- the glued network `c` with the crossed channel dumbbell in its slot `m'`
        have hc : G.kid c m' = none := hcons n m c m' xl xu hk
        have hm'K : m' ∉ kidSet G c := by simp [kidSet, hc]
        have key := ih c (Z := fun θ m'' => if m'' = m' then crossDumb G θ n m c m' xl xu (i m)
            else net15jDumb (aHalf θ) (G.J c) (G.I c) m'')
          (fun θ m'' hm'' => by
            split_ifs with hmm
            · subst hmm
              exact isTLWord_crossDumb G hfit θ hk hib.1 hib.2.1 hju hju' he'
            · rw [← aHalf_sq]; exact isTLWord_net15jDumb (G.J c) (G.I c) (aHalf θ) (hT c) m'')
          (fun m'' hm'' w => by
            by_cases hmm : m'' = m'
            · subst hmm
              exact (entryCont_crossDumb G hfit hθ₀ hr hJ hk hib.1 hib.2.1 hju hju' he' (by have := hib.2.2; omega) w).congr
                fun θ => by simp
            · exact (entryCont_net15jDumb (G.J c) (G.I c) hθ₀ hr (hJ c) (hI c) (hT c) m'' w).congr
                fun θ => by simp [hmm])
        rw [← key]
        congr 2
        funext m''
        by_cases hmm : m'' = m'
        · subst hmm
          simp only [Function.update_self, hm'K, ↓reduceIte, crossDumb]
        · rw [Function.update_of_ne hmm]
          by_cases hmK : m'' ∈ kidSet G c
          · simp [hmK]
          · have hnone : G.kid c m'' = none := by simpa [kidSet] using hmK
            simp [hmK, hmm, glueD_of_kid_none G (aHalf θ₀) hnone d]
      · rfl

end Lightlike.TV
