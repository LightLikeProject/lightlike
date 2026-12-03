import Lightlike.TuraevViro.GlobalJoinCut
import Lightlike.TuraevViro.Star33Glued012
import Lightlike.TuraevViro.HopfLinkRoot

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

end Lightlike.TV
