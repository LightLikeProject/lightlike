import Lightlike.TuraevViro.CraneYetterGlueNode
import Lightlike.TuraevViro.HopfLinkRoot
import Lightlike.TuraevViro.Star33GlueSchur
import Lightlike.TuraevViro.Star33Glued012

/-!
# The glued word of a tree of 15j networks

A finite family of 15j networks is glued along a tree. Every node is the network of a colouring (`J n`, `I n`) of a
4-simplex, of a kind (`NodeKind`: plain or vertically reflected, crossing coefficient `a` or `a⁻¹`). The slots of a
node run from their start legs to their end legs (`NodeKind.slotSrc`, `slotTgt`). `kid n m = some (c, m', xl, xu)` puts
the network `c`, opened at its slot `m'` (`NodeKind.openW`, from the end of that slot to its start), into the slot `m`
of `n`, between the projector pairs of the legs of the slot, with the leg pairs crossed (`bundleX`, with `a` at the
start and `a⁻¹` at the end of the slot) when `xl`, `xu` say so; the other slots keep the dumbbells of their colours
(`nodeDumb`). The slot words `glueD G θ d n` are defined by recursion on a depth `d` (at depth `0` every slot carries
its dumbbell), and the glued word is the network of a root with these slot words (`glueWord`).

On a family with admissible colourings whose glued slots match (`Fits`: the network `c` opened at `m'` goes from the
start of the slot `m` of `n` to its end, as for two 4-simplices through a tetrahedron, one plain and one reflected),
every slot word is a word of the Temperley–Lieb model of its slot (`isTLWord_glueD`) with continuous entries at a root
of unity (`entryCont_glueD`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

/-- **A family of 15j networks glued along a tree** on `N` nodes: the colourings and kinds of the nodes and, for each
slot, the network glued into it (opened at which of its slots, with which leg pairs crossed). -/
structure GlueTree (N : ℕ) where
  /-- The colours of the triangles of the 4-simplex of each node. -/
  J : Fin N → Finset (Fin 5) → ℕ
  /-- The colours of the tetrahedra of the 4-simplex of each node. -/
  I : Fin N → Fin 5 → ℕ
  /-- The kind of each node: plain or reflected, crossing coefficient `a` or `a⁻¹`. -/
  kind : Fin N → NodeKind
  /-- The network glued into a slot: the node, its slot, whether the start and the end leg pairs are crossed. -/
  kid : Fin N → Fin 5 → Option (Fin N × Fin 5 × Bool × Bool)

/-- The crossing of a leg pair `(u, v)` of widths `u, v` into `(v, u)` when `x` holds, else the identity; with the
crossing coefficient `a`, or `a⁻¹` when `inv` holds. A glued slot crosses its start legs with `a` and its end legs with
`a⁻¹`, so that a crossed dumbbell differs from the uncrossed one by a factor that does not depend on its channel. -/
noncomputable def legCross (θ : ℝ) (inv x : Bool) (p : ℕ × ℕ) : Module.End ℂ (ModelSpace ℂ) :=
  if x then bundleX (crossCoef inv θ) (modelE (qE θ)) 0 p.1 p.2 else 1

/-- The leg crossing is a Temperley–Lieb word on its two legs. -/
lemma isTLWord_legCross (θ : ℝ) (inv x : Bool) (p : ℕ × ℕ) :
    IsTLWord (qE θ) (p.1 + p.2) (p.1 + p.2) (legCross θ inv x p) := by
  unfold legCross
  cases x
  · exact IsTLWord.one _
  · exact isTLWord_bundleX_coef (qE θ) _ (s := 0) (m := p.1 + p.2) (by omega)

/-- The leg crossing has continuous entries in the angle, on every window. -/
lemma entryCont_legCross (θ₀ : ℝ) (inv x : Bool) (p : ℕ × ℕ) (w : ℕ) :
    EntryCont (p.1 + p.2 + w) (p.1 + p.2 + w) (fun θ => legCross θ inv x p) θ₀ := by
  cases x
  · exact (EntryCont.one _ θ₀).congr fun θ => by simp [legCross]
  · cases inv
    · refine (entryCont_bundleX (N := p.1 + p.2 + w) θ₀ 0 p.1 p.2 (by omega)).congr fun θ => ?_
      have he : eA (aHalf θ) = (modelE (qE θ) : ℕ → Module.End ℂ (ModelSpace ℂ)) := by
        funext j; simp only [eA, aHalf_sq]
      simp only [legCross, crossCoef, Bool.false_eq_true, ↓reduceIte, he]
    · exact (entryCont_bundleX_inv (N := p.1 + p.2 + w) θ₀ 0 p.1 p.2 (by omega)).congr fun θ => by
        simp only [legCross, crossCoef, ↓reduceIte]

variable {N : ℕ}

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

namespace GlueTree

variable (G : GlueTree N)

/-- The start legs of the slot `m` of the node `n`. -/
def src (n : Fin N) (m : Fin 5) : ℕ × ℕ := (G.kind n).slotSrc (G.J n) m

/-- The end legs of the slot `m` of the node `n`. -/
def tgt (n : Fin N) (m : Fin 5) : ℕ × ℕ := (G.kind n).slotTgt (G.J n) m

/-- The start width of the slot `m` of the node `n`. -/
def srcW (n : Fin N) (m : Fin 5) : ℕ := (G.kind n).srcW (G.J n) m

/-- The end width of the slot `m` of the node `n`. -/
def tgtW (n : Fin N) (m : Fin 5) : ℕ := (G.kind n).tgtW (G.J n) m

/-- The dumbbell of the tetrahedron colour of the slot `m` of the node `n`. -/
noncomputable def nodeDumb (θ : ℝ) (n : Fin N) (m : Fin 5) : Module.End ℂ (ModelSpace ℂ) :=
  (G.kind n).dumb (G.J n) θ m (arms15 (G.src n m).1 (G.src n m).2 (G.I n m))
    (arms15 (G.tgt n m).1 (G.tgt n m).2 (G.I n m))

/-- **The slot words of the glued tree** at depth `d`: the dumbbell, or the projected and crossed opened network glued
into the slot. -/
noncomputable def glueD (θ : ℝ) : ℕ → Fin N → Fin 5 → Module.End ℂ (ModelSpace ℂ)
  | 0, n, m => G.nodeDumb θ n m
  | d + 1, n, m =>
    match G.kid n m with
    | none => G.nodeDumb θ n m
    | some (c, m', xl, xu) =>
      Qab (qE θ) (G.tgt n m).1 (G.tgt n m).2 * legCross θ true xu (G.src c m') *
        (G.kind c).openW (G.J c) θ (glueD θ d c) m' * legCross θ false xl (G.src n m) *
          Qab (qE θ) (G.src n m).1 (G.src n m).2

/-- **The glued word of the tree** at depth `d`, closed at the network `root`. -/
noncomputable def glueWord (θ : ℝ) (d : ℕ) (root : Fin N) : Module.End ℂ (ModelSpace ℂ) :=
  (G.kind root).word (G.J root) θ (G.glueD θ d root)

/-- **The glued slots match**: the network `c` opened at `m'` goes from the end of `m'` to its start, which must be the
start and the end of the slot `m` of `n`. -/
def Fits : Prop :=
  ∀ n m c m' xl xu, G.kid n m = some (c, m', xl, xu) → G.tgtW c m' = G.srcW n m ∧ G.srcW c m' = G.tgtW n m

/-- The legs of a slot are triads with its tetrahedron colour, at both ends. -/
lemma src_tgt_triads (hT : ∀ n, Net15jAdmissible (G.J n) (G.I n)) (n : Fin N) (m : Fin 5) :
    IsTriad (G.src n m).1 (G.src n m).2 (G.I n m) ∧ IsTriad (G.tgt n m).1 (G.tgt n m).2 (G.I n m) := by
  obtain ⟨hl, hu⟩ := slot_triads (G.J n) (G.I n) (hT n) m
  unfold src tgt NodeKind.slotSrc NodeKind.slotTgt
  split_ifs
  · exact ⟨hu, hl⟩
  · exact ⟨hl, hu⟩

/-- The legs of a slot are within the level, at both ends. -/
lemma src_tgt_le {r : ℕ} (hJ : ∀ n s, G.J n s ≤ r - 2) (n : Fin N) (m : Fin 5) :
    (G.src n m).1 ≤ r - 2 ∧ (G.src n m).2 ≤ r - 2 ∧ (G.tgt n m).1 ≤ r - 2 ∧ (G.tgt n m).2 ≤ r - 2 := by
  obtain ⟨l1, l2, u1, u2⟩ := slot_legs_le (G.J n) (hJ n) m
  unfold src tgt NodeKind.slotSrc NodeKind.slotTgt
  split_ifs
  · exact ⟨u1, u2, l1, l2⟩
  · exact ⟨l1, l2, u1, u2⟩

/-- The dumbbell of a node is a word of its slot. -/
lemma isTLWord_nodeDumb (hT : ∀ n, Net15jAdmissible (G.J n) (G.I n)) (θ : ℝ) (n : Fin N) (m : Fin 5) :
    IsTLWord (qE θ) (G.srcW n m) (G.tgtW n m) (G.nodeDumb θ n m) := by
  obtain ⟨hs, ht⟩ := G.src_tgt_triads hT n m
  obtain ⟨es, xs, ys⟩ := hs.arms
  obtain ⟨et, xt, yt⟩ := ht.arms
  exact (G.kind n).isTLWord_dumb (G.J n) θ m xs ys xt yt (by (try unfold arms15 at *); (try unfold src tgt at *); omega)

/-- The dumbbell of a node has continuous entries at a root of unity, on every window. -/
lemma entryCont_nodeDumb (hT : ∀ n, Net15jAdmissible (G.J n) (G.I n)) {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀)
    (hr : 2 ≤ r) (hJ : ∀ n s, G.J n s ≤ r - 2) (hI : ∀ n m, G.I n m ≤ r - 2) (n : Fin N) (m : Fin 5) (w : ℕ) :
    EntryCont (G.srcW n m + w) (G.tgtW n m + w) (fun θ => G.nodeDumb θ n m) θ₀ := by
  obtain ⟨hs, ht⟩ := G.src_tgt_triads hT n m
  obtain ⟨es, xs, ys⟩ := hs.arms
  obtain ⟨et, xt, yt⟩ := ht.arms
  have hIm := hI n m
  exact (G.kind n).entryCont_dumb (G.J n) hθ₀ hr (hJ n) m xs ys xt yt
    (by (try unfold src tgt at *); omega) (by (try unfold src at *); omega) w

/-- **Every slot word of the glued tree is a Temperley–Lieb word** from the start to the end of its slot. -/
theorem isTLWord_glueD (hfit : G.Fits) (hT : ∀ n, Net15jAdmissible (G.J n) (G.I n)) (θ : ℝ) :
    ∀ d n m, IsTLWord (qE θ) (G.srcW n m) (G.tgtW n m) (G.glueD θ d n m) := by
  intro d
  induction d with
  | zero => intro n m; exact G.isTLWord_nodeDumb hT θ n m
  | succ d ih =>
    intro n m
    unfold glueD
    split
    · exact G.isTLWord_nodeDumb hT θ n m
    · rename_i c m' xl xu hk
      obtain ⟨h1, h2⟩ := hfit n m c m' xl xu hk
      have hO := (G.kind c).isTLWord_openW (G.J c) θ (G.glueD θ d c) m' (fun m'' _ => ih c m'')
      have hQu := isTLWord_Qab (k := ℂ) (qE θ) (G.tgt n m).1 (G.tgt n m).2
      have hQl := isTLWord_Qab (k := ℂ) (qE θ) (G.src n m).1 (G.src n m).2
      have hXu := isTLWord_legCross θ true xu (G.src c m')
      have hXl := isTLWord_legCross θ false xl (G.src n m)
      have e1 : (G.kind c).tgtW (G.J c) m' = (G.src n m).1 + (G.src n m).2 := h1
      have e2 : (G.kind c).srcW (G.J c) m' = (G.tgt n m).1 + (G.tgt n m).2 := h2
      have e3 : (G.src c m').1 + (G.src c m').2 = (G.tgt n m).1 + (G.tgt n m).2 := h2
      rw [e1, e2] at hO
      rw [e3] at hXu
      exact (((hQu.mul hXu).mul hO).mul hXl).mul hQl

/-- **Every slot word of the glued tree has continuous entries** at a root of unity, on every window. -/
theorem entryCont_glueD (hfit : G.Fits) (hT : ∀ n, Net15jAdmissible (G.J n) (G.I n)) {r : ℕ} {θ₀ : ℝ}
    (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (hJ : ∀ n s, G.J n s ≤ r - 2) (hI : ∀ n m, G.I n m ≤ r - 2) :
    ∀ d n m w, EntryCont (G.srcW n m + w) (G.tgtW n m + w) (fun θ => G.glueD θ d n m) θ₀ := by
  have hd : ∀ j, j ≤ r - 2 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr hj
  intro d
  induction d with
  | zero => intro n m w; exact G.entryCont_nodeDumb hT hθ₀ hr hJ hI n m w
  | succ d ih =>
    intro n m w
    cases hk : G.kid n m with
    | none =>
      refine (G.entryCont_nodeDumb hT hθ₀ hr hJ hI n m w).congr fun θ => ?_
      simp only [glueD, hk]
    | some val =>
      obtain ⟨c, m', xl, xu⟩ := val
      obtain ⟨h1, h2⟩ := hfit n m c m' xl xu hk
      have hO := (G.kind c).entryCont_openW (G.J c) θ₀ m' (D := fun θ => G.glueD θ d c)
        (fun m'' _ w' => ih c m'' w') w
      obtain ⟨s1, s2, t1, t2⟩ := G.src_tgt_le hJ n m
      have hQu := entryCont_Qab (N := (G.tgt n m).1 + (G.tgt n m).2 + w) (a := (G.tgt n m).1) (b := (G.tgt n m).2)
        (by omega) θ₀ (fun j hj => hd j (le_trans hj (max_le t1 t2)))
      have hQl := entryCont_Qab (N := (G.src n m).1 + (G.src n m).2 + w) (a := (G.src n m).1) (b := (G.src n m).2)
        (by omega) θ₀ (fun j hj => hd j (le_trans hj (max_le s1 s2)))
      have hXu := entryCont_legCross θ₀ true xu (G.src c m') w
      have hXl := entryCont_legCross θ₀ false xl (G.src n m) w
      have e1 : (G.kind c).tgtW (G.J c) m' = (G.src n m).1 + (G.src n m).2 := h1
      have e2 : (G.kind c).srcW (G.J c) m' = (G.tgt n m).1 + (G.tgt n m).2 := h2
      have e3 : (G.src c m').1 + (G.src c m').2 = (G.tgt n m).1 + (G.tgt n m).2 := h2
      rw [e1, e2] at hO
      rw [e3] at hXu
      exact ((((hQu.mul hXu).mul hO).mul hXl).mul hQl).congr fun θ => by simp only [glueD, hk]

/-- The word between the projector pairs of a glued slot: the crossed opened word of the glued network. -/
noncomputable def glueX (θ : ℝ) (d : ℕ) (c : Fin N) (m' : Fin 5) (xl xu : Bool) (n : Fin N) (m : Fin 5) :
    Module.End ℂ (ModelSpace ℂ) :=
  legCross θ true xu (G.src c m') * (G.kind c).openW (G.J c) θ (G.glueD θ d c) m' * legCross θ false xl (G.src n m)

/-- A glued slot word is the crossed opened word between the projector pairs of the slot. -/
lemma glueD_succ_of_kid (θ : ℝ) (d : ℕ) {n : Fin N} {m : Fin 5} {c : Fin N} {m' : Fin 5} {xl xu : Bool}
    (hk : G.kid n m = some (c, m', xl, xu)) :
    G.glueD θ (d + 1) n m = Qab (qE θ) (G.tgt n m).1 (G.tgt n m).2 * G.glueX θ d c m' xl xu n m *
      Qab (qE θ) (G.src n m).1 (G.src n m).2 := by
  simp only [glueD, hk, glueX, mul_assoc]

/-- The crossed opened word of a glued slot is a word from the start to the end of the slot. -/
lemma isTLWord_glueX (hfit : G.Fits) (hT : ∀ n, Net15jAdmissible (G.J n) (G.I n)) (θ : ℝ) (d : ℕ) {n : Fin N}
    {m : Fin 5} {c : Fin N} {m' : Fin 5} {xl xu : Bool} (hk : G.kid n m = some (c, m', xl, xu)) :
    IsTLWord (qE θ) (G.srcW n m) (G.tgtW n m) (G.glueX θ d c m' xl xu n m) := by
  obtain ⟨h1, h2⟩ := hfit n m c m' xl xu hk
  have hO := (G.kind c).isTLWord_openW (G.J c) θ (G.glueD θ d c) m' (fun m'' _ => G.isTLWord_glueD hfit hT θ d c m'')
  have hXu := isTLWord_legCross θ true xu (G.src c m')
  have hXl := isTLWord_legCross θ false xl (G.src n m)
  have e1 : (G.kind c).tgtW (G.J c) m' = G.srcW n m := h1
  have e2 : (G.kind c).srcW (G.J c) m' = G.tgtW n m := h2
  have e3 : (G.src c m').1 + (G.src c m').2 = G.tgtW n m := h2
  rw [e1, e2] at hO
  rw [e3] at hXu
  exact (hXu.mul hO).mul hXl

/-- The crossed opened word of a glued slot has continuous entries at a root of unity, on every window. -/
lemma entryCont_glueX (hfit : G.Fits) (hT : ∀ n, Net15jAdmissible (G.J n) (G.I n)) {r : ℕ} {θ₀ : ℝ}
    (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (hJ : ∀ n s, G.J n s ≤ r - 2) (hI : ∀ n m, G.I n m ≤ r - 2) (d : ℕ)
    {n : Fin N} {m : Fin 5} {c : Fin N} {m' : Fin 5} {xl xu : Bool} (hk : G.kid n m = some (c, m', xl, xu)) (w : ℕ) :
    EntryCont (G.srcW n m + w) (G.tgtW n m + w) (fun θ => G.glueX θ d c m' xl xu n m) θ₀ := by
  obtain ⟨h1, h2⟩ := hfit n m c m' xl xu hk
  have hO := (G.kind c).entryCont_openW (G.J c) θ₀ m' (D := fun θ => G.glueD θ d c)
    (fun m'' _ w' => G.entryCont_glueD hfit hT hθ₀ hr hJ hI d c m'' w') w
  have hXu := entryCont_legCross θ₀ true xu (G.src c m') w
  have hXl := entryCont_legCross θ₀ false xl (G.src n m) w
  have e1 : (G.kind c).tgtW (G.J c) m' = G.srcW n m := h1
  have e2 : (G.kind c).srcW (G.J c) m' = G.tgtW n m := h2
  have e3 : (G.src c m').1 + (G.src c m').2 + w = G.tgtW n m + w := by rw [← h2]; rfl
  have e4 : (G.src n m).1 + (G.src n m).2 + w = G.srcW n m + w := rfl
  rw [e1, e2] at hO
  rw [e3] at hXu
  rw [e4] at hXl
  exact ((hXu.mul hO).mul hXl).congr fun θ => rfl

/-- **Gluing at one slot of the glued tree, at the root of unity of level `r ≥ 3`**, for every leg colour and every kind
of node: the closed node with the glued network in the slot `m` of `n` (any words in the other slots) is the double sum
over the common channels within the level of `κ⁻¹ κ⁻¹` times the Schur coefficient of the crossed opened word times the
closed node with that channel's dumbbell in the slot. -/
theorem closedVal_glueSlot_root (hfit : G.Fits) (hT : ∀ n, Net15jAdmissible (G.J n) (G.I n)) {r : ℕ} {θ₀ : ℝ}
    (hθ₀ : IsRootAngle r θ₀) (hr3 : 3 ≤ r) (hJ : ∀ n s, G.J n s ≤ r - 2) (hI : ∀ n m, G.I n m ≤ r - 2) (d : ℕ)
    {n : Fin N} {m : Fin 5} {c : Fin N} {m' : Fin 5} {xl xu : Bool} (hk : G.kid n m = some (c, m', xl, xu))
    {D : ℝ → Fin 5 → Module.End ℂ (ModelSpace ℂ)}
    (hD : ∀ θ m'', m'' ≠ m → IsTLWord (qE θ) (G.srcW n m'') (G.tgtW n m'') (D θ m''))
    (hDc : ∀ m'', m'' ≠ m → ∀ w, EntryCont (G.srcW n m'' + w) (G.tgtW n m'' + w) (fun θ => D θ m'') θ₀) :
    closedVal ((G.kind n).word (G.J n) θ₀ (Function.update (D θ₀) m (G.glueD θ₀ (d + 1) n m))) =
      ∑ i ∈ chanR r (G.src n m).1 (G.src n m).2, ∑ j ∈ chanR r (G.tgt n m).1 (G.tgt n m).2,
        if (G.src n m).1 + (G.src n m).2 - 2 * i = (G.tgt n m).1 + (G.tgt n m).2 - 2 * j then
          (kapRec (qE θ₀) (G.tgt n m).1 (G.tgt n m).2 j)⁻¹ * (kapRec (qE θ₀) (G.src n m).1 (G.src n m).2 i)⁻¹ *
            schurCoef (qE θ₀) (G.src n m).1 (G.src n m).2 (G.tgt n m).1 (G.tgt n m).2
              (G.glueX θ₀ d c m' xl xu n m) i *
            closedVal ((G.kind n).word (G.J n) θ₀ (Function.update (D θ₀) m ((G.kind n).dumb (G.J n) θ₀ m i j)))
        else 0 := by
  have hr : 2 ≤ r := by omega
  have hX := fun θ => G.isTLWord_glueX hfit hT θ d hk
  have key := (G.kind n).word_slot_glue_root (G.J n) hθ₀ hr m (D := D) hD hDc (hJ n) hX
    (G.entryCont_glueX hfit hT hθ₀ hr hJ hI d hk) _ (schur_hS_root hθ₀ hr3 _ _ _ _ (hX θ₀))
  rw [G.glueD_succ_of_kid θ₀ d hk]
  exact key

/-- **The Schur coefficient of a glued slot is the glued network itself**: the trace of the crossed opened word between
a dual vertex of the end legs and a vertex of the start legs of the slot is the closed glued node `c` with the crossed
dumbbell of that channel in its slot `m'`. -/
theorem schurCoef_glueX (hfit : G.Fits) (hT : ∀ n, Net15jAdmissible (G.J n) (G.I n)) (θ : ℝ) (d : ℕ) {n : Fin N}
    {m : Fin 5} {c : Fin N} {m' : Fin 5} {xl xu : Bool} (hk : G.kid n m = some (c, m', xl, xu)) {i : ℕ}
    (hil : i ≤ (G.src n m).1) (hil' : i ≤ (G.src n m).2)
    (hju : ((G.tgt n m).1 + (G.tgt n m).2 - ((G.src n m).1 + (G.src n m).2 - 2 * i)) / 2 ≤ (G.tgt n m).1)
    (hju' : ((G.tgt n m).1 + (G.tgt n m).2 - ((G.src n m).1 + (G.src n m).2 - 2 * i)) / 2 ≤ (G.tgt n m).2)
    (he : (G.tgt n m).1 + (G.tgt n m).2 - 2 * (((G.tgt n m).1 + (G.tgt n m).2 -
      ((G.src n m).1 + (G.src n m).2 - 2 * i)) / 2) = (G.src n m).1 + (G.src n m).2 - 2 * i) :
    schurCoef (qE θ) (G.src n m).1 (G.src n m).2 (G.tgt n m).1 (G.tgt n m).2 (G.glueX θ d c m' xl xu n m) i =
      closedVal ((G.kind c).word (G.J c) θ (Function.update (G.glueD θ d c) m'
        (legCross θ false xl (G.src n m) * Vop (qE θ) (G.src n m).1 (G.src n m).2 i *
          Wop (qE θ) (G.tgt n m).1 (G.tgt n m).2
            (((G.tgt n m).1 + (G.tgt n m).2 - ((G.src n m).1 + (G.src n m).2 - 2 * i)) / 2) *
          legCross θ true xu (G.src c m')))) /
        chebD (loopVal (qE θ)) ((G.src n m).1 + (G.src n m).2 - 2 * i) := by
  obtain ⟨h1, h2⟩ := hfit n m c m' xl xu hk
  set l1 := (G.src n m).1
  set l2 := (G.src n m).2
  set u1 := (G.tgt n m).1
  set u2 := (G.tgt n m).2
  set j := (u1 + u2 - (l1 + l2 - 2 * i)) / 2 with hj
  set e := l1 + l2 - 2 * i with he'
  have hO := (G.kind c).isTLWord_openW (G.J c) θ (G.glueD θ d c) m' (fun m'' _ => G.isTLWord_glueD hfit hT θ d c m'')
  have hXu := isTLWord_legCross θ true xu (G.src c m')
  have hXl := isTLWord_legCross θ false xl (G.src n m)
  have hV := isTLWord_sh_Vop (k := ℂ) (qE θ) (p := 0) (x := l1) (y := l2) (f := i) (m := e) hil hil' (by omega)
  have hW := isTLWord_sh_Wop (k := ℂ) (qE θ) (p := 0) (x := u1) (y := u2) (f := j) (m := e) hju hju' (by omega)
  rw [sh_zero_left] at hV hW
  have hsw : G.srcW n m = l1 + l2 := rfl
  have htw : G.tgtW n m = u1 + u2 := rfl
  have e1 : (G.kind c).tgtW (G.J c) m' = l1 + l2 := h1
  have e2 : (G.kind c).srcW (G.J c) m' = u1 + u2 := h2
  have hc1 : (G.src c m').1 + (G.src c m').2 = u1 + u2 := h2
  rw [hc1] at hXu
  rw [e1, e2] at hO
  have hV' : IsTLWord (qE θ) e (l1 + l2) (Vop (qE θ) l1 l2 i) := hV.cast_counts rfl (by omega)
  have hW' : IsTLWord (qE θ) (u1 + u2) e (Wop (qE θ) u1 u2 j) := hW.cast_counts (by omega) (by omega)
  unfold schurCoef glueX
  rw [← he']
  congr 1
  set O := (G.kind c).openW (G.J c) θ (G.glueD θ d c) m'
  rw [show Wop (qE θ) u1 u2 j * (legCross θ true xu (G.src c m') * O * legCross θ false xl (G.src n m)) *
        Vop (qE θ) l1 l2 i =
      Wop (qE θ) u1 u2 j * (legCross θ true xu (G.src c m') * O * legCross θ false xl (G.src n m) *
        Vop (qE θ) l1 l2 i) by
    simp only [mul_assoc]]
  rw [mtr_mul_comm_word (qE θ) hW' (((hXu.mul hO).mul hXl).mul hV')]
  rw [show legCross θ true xu (G.src c m') * O * legCross θ false xl (G.src n m) * Vop (qE θ) l1 l2 i *
        Wop (qE θ) u1 u2 j =
      legCross θ true xu (G.src c m') * (O * (legCross θ false xl (G.src n m) * Vop (qE θ) l1 l2 i *
        Wop (qE θ) u1 u2 j)) by
    simp only [mul_assoc]]
  rw [mtr_mul_comm_word (qE θ) hXu (hO.mul ((hXl.mul hV').mul hW'))]
  have hZ : IsTLWord (qE θ) ((G.kind c).srcW (G.J c) m') ((G.kind c).tgtW (G.J c) m')
      (legCross θ false xl (G.src n m) * Vop (qE θ) l1 l2 i * Wop (qE θ) u1 u2 j *
        legCross θ true xu (G.src c m')) := by
    rw [e1, e2]; exact ((hXl.mul hV').mul hW').mul hXu
  rw [(G.kind c).closedVal_word_eq_mtr (G.J c) θ (G.glueD θ d c) m' (fun m'' _ => G.isTLWord_glueD hfit hT θ d c m'')
    hZ, e2]
  simp only [O, mul_assoc]

/-- The coefficient of a glued slot `m` of `n` on the channels `i` (start legs) and `j` (end legs): `κ_j⁻¹ κ_i⁻¹` times
the Schur coefficient of the crossed opened word when the channels agree, `0` otherwise. -/
noncomputable def glueCoef (θ₀ : ℝ) (d : ℕ) (n : Fin N) (m : Fin 5) (i j : ℕ) : ℂ :=
  match G.kid n m with
  | none => 0
  | some (c, m', xl, xu) =>
    if (G.src n m).1 + (G.src n m).2 - 2 * i = (G.tgt n m).1 + (G.tgt n m).2 - 2 * j then
      (kapRec (qE θ₀) (G.tgt n m).1 (G.tgt n m).2 j)⁻¹ * (kapRec (qE θ₀) (G.src n m).1 (G.src n m).2 i)⁻¹ *
        schurCoef (qE θ₀) (G.src n m).1 (G.src n m).2 (G.tgt n m).1 (G.tgt n m).2 (G.glueX θ₀ d c m' xl xu n m) i
    else 0

/-- The channel dumbbell of the slot `m` of `n`: the vertex of the end legs on the channel `j` after the dual vertex of
the start legs on the channel `i`. -/
noncomputable def chanDumb (θ : ℝ) (n : Fin N) (m : Fin 5) (i j : ℕ) : Module.End ℂ (ModelSpace ℂ) :=
  (G.kind n).dumb (G.J n) θ m i j

/-- **Gluing at a set of slots of a node, at the root of unity**: the closed node with the glued networks in the slots
`S` of `n` (any words elsewhere) is the sum over the channel functions on `S` of the product of the slot coefficients
times the closed node with the channel dumbbells in the slots of `S`. -/
theorem closedVal_glueSlots_root (hfit : G.Fits) (hT : ∀ n, Net15jAdmissible (G.J n) (G.I n)) {r : ℕ} {θ₀ : ℝ}
    (hθ₀ : IsRootAngle r θ₀) (hr3 : 3 ≤ r) (hJ : ∀ n s, G.J n s ≤ r - 2) (hI : ∀ n m, G.I n m ≤ r - 2) (d : ℕ)
    (n : Fin N) (S : Finset (Fin 5)) (hS : ∀ m ∈ S, (G.kid n m).isSome) :
    ∀ {D : ℝ → Fin 5 → Module.End ℂ (ModelSpace ℂ)},
    (∀ θ m, m ∉ S → IsTLWord (qE θ) (G.srcW n m) (G.tgtW n m) (D θ m)) →
    (∀ m, m ∉ S → ∀ w, EntryCont (G.srcW n m + w) (G.tgtW n m + w) (fun θ => D θ m) θ₀) →
    closedVal ((G.kind n).word (G.J n) θ₀ (fun m => if m ∈ S then G.glueD θ₀ (d + 1) n m else D θ₀ m)) =
      ∑ i ∈ chanFns S (fun m => chanR r (G.src n m).1 (G.src n m).2),
        ∑ j ∈ chanFns S (fun m => chanR r (G.tgt n m).1 (G.tgt n m).2),
          (∏ m ∈ S, G.glueCoef θ₀ d n m (i m) (j m)) *
            closedVal ((G.kind n).word (G.J n) θ₀
              (fun m => if m ∈ S then G.chanDumb θ₀ n m (i m) (j m) else D θ₀ m)) := by
  have hr : 2 ≤ r := by omega
  induction S using Finset.induction_on with
  | empty =>
    intro D _ _
    simp [chanFns]
  | insert a S ha ih =>
    intro D hD hDc
    have hS' : ∀ m ∈ S, (G.kid n m).isSome := fun m hm => hS m (Finset.mem_insert_of_mem hm)
    obtain ⟨⟨c, m', xl, xu⟩, hk⟩ := Option.isSome_iff_exists.1 (hS a (Finset.mem_insert_self a S))
    set Dθ : ℝ → Fin 5 → Module.End ℂ (ModelSpace ℂ) := fun θ m => if m ∈ S then G.glueD θ (d + 1) n m else D θ m
      with hDθ
    have hDθw : ∀ θ m, m ≠ a → IsTLWord (qE θ) (G.srcW n m) (G.tgtW n m) (Dθ θ m) := by
      intro θ m hm
      simp only [hDθ]
      split_ifs with hmS
      · exact G.isTLWord_glueD hfit hT θ (d + 1) n m
      · exact hD θ m (by simp [hm, hmS])
    have hDθc : ∀ m, m ≠ a → ∀ w, EntryCont (G.srcW n m + w) (G.tgtW n m + w) (fun θ => Dθ θ m) θ₀ := by
      intro m hm w
      by_cases hmS : m ∈ S
      · exact (G.entryCont_glueD hfit hT hθ₀ hr hJ hI (d + 1) n m w).congr fun θ => by simp [hDθ, hmS]
      · exact (hDc m (by simp [hm, hmS]) w).congr fun θ => by simp [hDθ, hmS]
    have e0 : (fun m => if m ∈ insert a S then G.glueD θ₀ (d + 1) n m else D θ₀ m) =
        Function.update (Dθ θ₀) a (G.glueD θ₀ (d + 1) n a) := by
      funext m
      by_cases hma : m = a
      · subst hma; simp
      · simp [hDθ, hma]
    rw [e0, G.closedVal_glueSlot_root hfit hT hθ₀ hr3 hJ hI d hk hDθw hDθc, sum_chanFns_insert ha]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_comm, sum_chanFns_insert ha]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.sum_comm]
    have hcoef : ∀ g h : Fin 5 → ℕ, (∏ m ∈ insert a S, G.glueCoef θ₀ d n m (Function.update g a x m)
        (Function.update h a y m)) = G.glueCoef θ₀ d n a x y * ∏ m ∈ S, G.glueCoef θ₀ d n m (g m) (h m) := by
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
    by_cases he : (G.src n a).1 + (G.src n a).2 - 2 * x = (G.tgt n a).1 + (G.tgt n a).2 - 2 * y
    · have key := ih hS' (D := fun θ m => if m = a then G.chanDumb θ n a x y else D θ m)
        (fun θ m hm => by
          split_ifs with hma
          · subst hma; exact (G.kind n).isTLWord_dumb (G.J n) θ m hxa.1 hxa.2.1 hya.1 hya.2.1 he
          · exact hD θ m (by simp [hma, hm]))
        (fun m hm w => by
          by_cases hma : m = a
          · subst hma
            exact ((G.kind n).entryCont_dumb (G.J n) hθ₀ hr (hJ n) m hxa.1 hxa.2.1 hya.1 hya.2.1 he
              (by have := hxa.2.2; unfold src at *; omega)
              w).congr fun θ => by simp [chanDumb]
          · exact (hDc m (by simp [hma, hm]) w).congr fun θ => by simp [hma])
      have e1 : Function.update (Dθ θ₀) a ((G.kind n).dumb (G.J n) θ₀ a x y) =
          fun m => if m ∈ S then G.glueD θ₀ (d + 1) n m else
            (if m = a then G.chanDumb θ₀ n a x y else D θ₀ m) := by
        funext m
        by_cases hma : m = a
        · subst hma; simp [ha, chanDumb]
        · simp [hDθ, hma]
      simp only [he, ↓reduceIte]
      rw [e1, key, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      have e2 : (fun m => if m ∈ S then G.chanDumb θ₀ n m (g m) (h m) else
          (if m = a then G.chanDumb θ₀ n a x y else D θ₀ m)) =
          fun m => if m ∈ insert a S then G.chanDumb θ₀ n m (Function.update g a x m) (Function.update h a y m)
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
def kidSet (n : Fin N) : Finset (Fin 5) := Finset.univ.filter fun m => (G.kid n m).isSome

/-- A slot without a glued network keeps its dumbbell at every depth. -/
lemma glueD_of_kid_none (θ : ℝ) {n : Fin N} {m : Fin 5} (h : G.kid n m = none) :
    ∀ d, G.glueD θ d n m = G.nodeDumb θ n m
  | 0 => rfl
  | d + 1 => by simp only [glueD, h]

/-- The end channel matching the start channel `i` of the slot `m` of `n`. -/
def endChan (n : Fin N) (m : Fin 5) (i : ℕ) : ℕ :=
  ((G.tgt n m).1 + (G.tgt n m).2 - ((G.src n m).1 + (G.src n m).2 - 2 * i)) / 2

/-- The crossed channel dumbbell put into the slot `m'` of a glued network `c` by its parent slot `m` of `n` on the
channel `i` of the start legs of `m`. -/
noncomputable def crossDumb (θ : ℝ) (n : Fin N) (m : Fin 5) (c : Fin N) (m' : Fin 5) (xl xu : Bool) (i : ℕ) :
    Module.End ℂ (ModelSpace ℂ) :=
  legCross θ false xl (G.src n m) * Vop (qE θ) (G.src n m).1 (G.src n m).2 i *
    Wop (qE θ) (G.tgt n m).1 (G.tgt n m).2 (G.endChan n m i) * legCross θ true xu (G.src c m')

/-- **The expansion of the glued tree** at depth `d` below the node `n`, with the words `Z` in the slots of `n` that
carry no glued network: the sum over the channel functions on the glued slots of the product of the slot coefficients
(each `κ⁻¹ κ⁻¹` times the expansion of the glued node with the crossed channel dumbbell in its slot, over `Δ`) times
the closed node with the channel dumbbells in the glued slots. -/
noncomputable def treeExp (θ₀ : ℝ) (r : ℕ) : ℕ → Fin N → (Fin 5 → Module.End ℂ (ModelSpace ℂ)) → ℂ
  | 0, n, Z => closedVal ((G.kind n).word (G.J n) θ₀
      (fun m => if m ∈ G.kidSet n then G.nodeDumb θ₀ n m else Z m))
  | d + 1, n, Z =>
    ∑ i ∈ chanFns (G.kidSet n) (fun m => chanR r (G.src n m).1 (G.src n m).2),
      ∑ j ∈ chanFns (G.kidSet n) (fun m => chanR r (G.tgt n m).1 (G.tgt n m).2),
        (∏ m ∈ G.kidSet n,
          match G.kid n m with
          | none => 0
          | some (c, m', xl, xu) =>
            if (G.src n m).1 + (G.src n m).2 - 2 * i m = (G.tgt n m).1 + (G.tgt n m).2 - 2 * j m then
              (kapRec (qE θ₀) (G.tgt n m).1 (G.tgt n m).2 (j m))⁻¹ *
                (kapRec (qE θ₀) (G.src n m).1 (G.src n m).2 (i m))⁻¹ *
                (treeExp θ₀ r d c (fun m'' => if m'' = m' then G.crossDumb θ₀ n m c m' xl xu (i m)
                  else G.nodeDumb θ₀ c m'') /
                  chebD (loopVal (qE θ₀)) ((G.src n m).1 + (G.src n m).2 - 2 * i m))
            else 0) *
          closedVal ((G.kind n).word (G.J n) θ₀
            (fun m => if m ∈ G.kidSet n then G.chanDumb θ₀ n m (i m) (j m) else Z m))

/-- A crossed channel dumbbell on a channel within the legs is a Temperley–Lieb word of the slot it fills. -/
lemma isTLWord_crossDumb (hfit : G.Fits) (θ : ℝ) {n : Fin N} {m : Fin 5} {c : Fin N} {m' : Fin 5} {xl xu : Bool}
    (hk : G.kid n m = some (c, m', xl, xu)) {i : ℕ} (hi : i ≤ (G.src n m).1) (hi' : i ≤ (G.src n m).2)
    (hj : G.endChan n m i ≤ (G.tgt n m).1) (hj' : G.endChan n m i ≤ (G.tgt n m).2)
    (he : (G.tgt n m).1 + (G.tgt n m).2 - 2 * G.endChan n m i = (G.src n m).1 + (G.src n m).2 - 2 * i) :
    IsTLWord (qE θ) (G.srcW c m') (G.tgtW c m') (G.crossDumb θ n m c m' xl xu i) := by
  obtain ⟨h1, h2⟩ := hfit n m c m' xl xu hk
  have hV := isTLWord_sh_Vop (k := ℂ) (qE θ) (p := 0) (x := (G.src n m).1) (y := (G.src n m).2) (f := i)
    (m := (G.src n m).1 + (G.src n m).2 - 2 * i) hi hi' (by omega)
  have hW := isTLWord_sh_Wop (k := ℂ) (qE θ) (p := 0) (x := (G.tgt n m).1) (y := (G.tgt n m).2)
    (f := G.endChan n m i) (m := (G.src n m).1 + (G.src n m).2 - 2 * i) hj hj' (by omega)
  rw [sh_zero_left] at hV hW
  have hXl := isTLWord_legCross θ false xl (G.src n m)
  have hXu := isTLWord_legCross θ true xu (G.src c m')
  have hc1 : (G.src c m').1 + (G.src c m').2 = (G.tgt n m).1 + (G.tgt n m).2 := h2
  rw [hc1] at hXu
  have e1 : G.tgtW c m' = (G.src n m).1 + (G.src n m).2 := h1
  have e2 : G.srcW c m' = (G.tgt n m).1 + (G.tgt n m).2 := h2
  rw [e1, e2]
  exact ((hXl.mul (hV.cast_counts rfl (by omega))).mul (hW.cast_counts (by omega) rfl)).mul hXu

/-- A crossed channel dumbbell on a channel within the level has continuous entries, on every window. -/
lemma entryCont_crossDumb (hfit : G.Fits) {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (hJ : ∀ n s, G.J n s ≤ r - 2) {n : Fin N} {m : Fin 5} {c : Fin N} {m' : Fin 5} {xl xu : Bool}
    (hk : G.kid n m = some (c, m', xl, xu)) {i : ℕ} (hi : i ≤ (G.src n m).1) (hi' : i ≤ (G.src n m).2)
    (hj : G.endChan n m i ≤ (G.tgt n m).1) (hj' : G.endChan n m i ≤ (G.tgt n m).2)
    (he : (G.tgt n m).1 + (G.tgt n m).2 - 2 * G.endChan n m i = (G.src n m).1 + (G.src n m).2 - 2 * i)
    (hlev : (G.src n m).1 + (G.src n m).2 - 2 * i ≤ r - 2) (w : ℕ) :
    EntryCont (G.srcW c m' + w) (G.tgtW c m' + w) (fun θ => G.crossDumb θ n m c m' xl xu i) θ₀ := by
  obtain ⟨h1, h2⟩ := hfit n m c m' xl xu hk
  obtain ⟨s1, s2, t1, t2⟩ := G.src_tgt_le hJ n m
  have hd : ∀ t, t < r - 1 → chebD (loopVal (qE θ₀)) t ≠ 0 := fun t ht => hθ₀.chebD_ne hr (by omega)
  set e := (G.src n m).1 + (G.src n m).2 - 2 * i with he'
  set jj := G.endChan n m i with hjj
  have hV := entryCont_sh_Vop (p := 0) (x := (G.src n m).1) (y := (G.src n m).2) (f := i)
    (m := e + w) (N := r - 1) θ₀ hi hi' (by omega) (by omega) (by omega) (by omega) hd
  have hW := entryCont_sh_Wop (p := 0) (x := (G.tgt n m).1) (y := (G.tgt n m).2) (f := jj)
    (m := e + w) (N := r - 1) θ₀ hj hj' (by omega) (by omega) (by omega) (by omega) hd
  have hXl := entryCont_legCross θ₀ false xl (G.src n m) w
  have hXu := entryCont_legCross θ₀ true xu (G.src c m') w
  have hc1 : (G.src c m').1 + (G.src c m').2 + w = (G.tgt n m).1 + (G.tgt n m).2 + w := by
    have : (G.src c m').1 + (G.src c m').2 = (G.tgt n m).1 + (G.tgt n m).2 := h2
    omega
  rw [hc1] at hXu
  have e1 : e + w + 2 * i = (G.src n m).1 + (G.src n m).2 + w := by omega
  have e2 : e + w + 2 * jj = (G.tgt n m).1 + (G.tgt n m).2 + w := by omega
  rw [e1] at hV
  rw [e2] at hW
  have e3 : G.tgtW c m' = (G.src n m).1 + (G.src n m).2 := h1
  have e4 : G.srcW c m' = (G.tgt n m).1 + (G.tgt n m).2 := h2
  rw [e3, e4]
  exact (((hXl.mul hV).mul hW).mul hXu).congr fun θ => by simp only [sh_zero_left, crossDumb]; rfl

/-- **The glued tree is its expansion**: at a root of unity of level `r ≥ 3`, on a family whose glued networks never
carry a glued network in the slot they are opened at (`hcons`), for legs of any colours, the closed node with its glued
slots filled at depth `d` (any words `Z`
elsewhere) is the expansion `treeExp` of the tree below it. Every node may be plain or reflected, with the crossing
coefficient `a` or `a⁻¹`. -/
theorem closedVal_glue_treeExp (hfit : G.Fits)
    (hcons : ∀ n m c m' xl xu, G.kid n m = some (c, m', xl, xu) → G.kid c m' = none)
    (hT : ∀ n, Net15jAdmissible (G.J n) (G.I n)) {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr3 : 3 ≤ r)
    (hJ : ∀ n s, G.J n s ≤ r - 2) (hI : ∀ n m, G.I n m ≤ r - 2) :
    ∀ d n {Z : ℝ → Fin 5 → Module.End ℂ (ModelSpace ℂ)},
    (∀ θ m, m ∉ G.kidSet n → IsTLWord (qE θ) (G.srcW n m) (G.tgtW n m) (Z θ m)) →
    (∀ m, m ∉ G.kidSet n → ∀ w, EntryCont (G.srcW n m + w) (G.tgtW n m + w) (fun θ => Z θ m) θ₀) →
    closedVal ((G.kind n).word (G.J n) θ₀ (fun m => if m ∈ G.kidSet n then G.glueD θ₀ d n m else Z θ₀ m)) =
      G.treeExp θ₀ r d n (Z θ₀) := by
  have hr : 2 ≤ r := by omega
  intro d
  induction d with
  | zero => intro n Z _ _; rfl
  | succ d ih =>
    intro n Z hZ hZc
    rw [G.closedVal_glueSlots_root hfit hT hθ₀ hr3 hJ hI d n (G.kidSet n)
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
        have hjj : G.endChan n m (i m) = j m := by unfold endChan; omega
        have hju : G.endChan n m (i m) ≤ (G.tgt n m).1 := by rw [hjj]; exact hjb.1
        have hju' : G.endChan n m (i m) ≤ (G.tgt n m).2 := by rw [hjj]; exact hjb.2.1
        have he' : (G.tgt n m).1 + (G.tgt n m).2 - 2 * G.endChan n m (i m) =
            (G.src n m).1 + (G.src n m).2 - 2 * i m := by rw [hjj]; omega
        have hS := G.schurCoef_glueX hfit hT θ₀ d hk hib.1 hib.2.1 hju hju' he'
        rw [hS]
        congr 1
        have hc : G.kid c m' = none := hcons n m c m' xl xu hk
        have hm'K : m' ∉ G.kidSet c := by simp [kidSet, hc]
        have key := ih c (Z := fun θ m'' => if m'' = m' then G.crossDumb θ n m c m' xl xu (i m)
            else G.nodeDumb θ c m'')
          (fun θ m'' hm'' => by
            split_ifs with hmm
            · subst hmm
              exact G.isTLWord_crossDumb hfit θ hk hib.1 hib.2.1 hju hju' he'
            · exact G.isTLWord_nodeDumb hT θ c m'')
          (fun m'' hm'' w => by
            by_cases hmm : m'' = m'
            · subst hmm
              exact (G.entryCont_crossDumb hfit hθ₀ hr hJ hk hib.1 hib.2.1 hju hju' he'
                (by have := hib.2.2; omega) w).congr fun θ => by simp
            · exact (G.entryCont_nodeDumb hT hθ₀ hr hJ hI c m'' w).congr fun θ => by simp [hmm])
        rw [← key]
        congr 2
        funext m''
        by_cases hmm : m'' = m'
        · subst hmm
          simp only [Function.update_self, hm'K, ↓reduceIte, crossDumb, endChan]
        · rw [Function.update_of_ne hmm]
          by_cases hmK : m'' ∈ G.kidSet c
          · simp [hmK]
          · have hnone : G.kid c m'' = none := by simpa [kidSet] using hmK
            simp [hmK, hmm, G.glueD_of_kid_none θ₀ hnone d]
      · rfl

end GlueTree

end Lightlike.TV
