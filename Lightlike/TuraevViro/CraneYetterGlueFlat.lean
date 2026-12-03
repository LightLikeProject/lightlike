import Lightlike.TuraevViro.CraneYetterGlueTree

/-!
# The expansion of a glued tree as one sum over the channels of its glued slots

`GlueTree.treeExp` expands the glued word of a tree of 15j networks slot by slot: a nested sum. Here it becomes one sum
over the assignments of channel pairs to the glued slots of the subtree (`asgn`, `GlueTree.subE`), of the product of the
slot coefficients (`GlueTree.ecoef`) times the product of the node values (`GlueTree.nodesVal`, each node with the
channel dumbbells in its glued slots and the crossed dumbbell of its parent slot), when the glued slots of the subtrees
of distinct slots are disjoint (`GlueTree.IsTreeAt`): `GlueTree.treeExp_eq_flat`. The crossings of the glued slots are
kept inside the node values.
-/

open Lightlike.TemperleyLieb Finset

namespace Lightlike.TV

section asgn

variable {ι β : Type*} [Fintype ι] [DecidableEq ι]

/-- The assignments on a set `S`: a value in `A x` at each `x ∈ S`, the default `b₀` elsewhere. -/
def asgn [DecidableEq β] (S : Finset ι) (A : ι → Finset β) (b₀ : β) : Finset (ι → β) :=
  Fintype.piFinset fun x => if x ∈ S then A x else {b₀}

/-- An assignment on `S` takes the default value off `S`. -/
lemma asgn_off [DecidableEq β] {S : Finset ι} {A : ι → Finset β} {b₀ : β} {g : ι → β} (hg : g ∈ asgn S A b₀)
    {x : ι} (hx : x ∉ S) :
    g x = b₀ := by
  have := Fintype.mem_piFinset.1 hg x
  simpa [hx] using this

/-- An assignment on `S` takes its values in `A` on `S`. -/
lemma asgn_on [DecidableEq β] {S : Finset ι} {A : ι → Finset β} {b₀ : β} {g : ι → β} (hg : g ∈ asgn S A b₀)
    {x : ι} (hx : x ∈ S) :
    g x ∈ A x := by
  have := Fintype.mem_piFinset.1 hg x
  simpa [hx] using this

/-- **A sum over the assignments on a disjoint union** is the double sum over the assignments on the two parts, merged.
-/
lemma sum_asgn_union [DecidableEq β] {M : Type*} [AddCommMonoid M] {S S' : Finset ι} (h : Disjoint S S')
    (A : ι → Finset β) (b₀ : β)
    (φ : (ι → β) → M) :
    ∑ g ∈ asgn (S ∪ S') A b₀, φ g =
      ∑ g₁ ∈ asgn S A b₀, ∑ g₂ ∈ asgn S' A b₀, φ (fun x => if x ∈ S then g₁ x else g₂ x) := by
  rw [← Finset.sum_product' (asgn S A b₀) (asgn S' A b₀)
    (fun (g₁ g₂ : ι → β) => φ (fun x => if x ∈ S then g₁ x else g₂ x))]
  refine Finset.sum_nbij' (fun g => (fun x => if x ∈ S then g x else b₀, fun x => if x ∈ S then b₀ else g x))
    (fun p => fun x => if x ∈ S then p.1 x else p.2 x) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_product, asgn, Fintype.mem_piFinset] at hg ⊢
    refine ⟨fun x => ?_, fun x => ?_⟩
    · by_cases hx : x ∈ S
      · have := hg x; simp only [hx, ↓reduceIte, Finset.mem_union, true_or] at this ⊢; exact this
      · simp [hx]
    · by_cases hx : x ∈ S
      · have : x ∉ S' := Finset.disjoint_left.1 h hx
        simp [hx, this]
      · by_cases hx' : x ∈ S'
        · have := hg x; simp only [hx', hx, ↓reduceIte, Finset.mem_union, or_true] at this ⊢; exact this
        · have := hg x; simp only [hx, hx', ↓reduceIte, Finset.mem_union, or_self] at this ⊢; exact this
  · intro p hp
    simp only [Finset.mem_product, asgn, Fintype.mem_piFinset] at hp ⊢
    intro x
    by_cases hx : x ∈ S
    · have := hp.1 x; simp only [hx, ↓reduceIte, Finset.mem_union, true_or] at this ⊢; exact this
    · have := hp.2 x; simp only [hx, ↓reduceIte, Finset.mem_union, false_or] at this ⊢; exact this
  · intro g _
    funext x
    by_cases hx : x ∈ S <;> simp [hx]
  · intro p hp
    simp only [Finset.mem_product] at hp
    ext x
    · by_cases hx : x ∈ S
      · simp [hx]
      · simp [hx, asgn_off hp.1 hx]
    · by_cases hx : x ∈ S
      · simp [hx, asgn_off hp.2 (Finset.disjoint_left.1 h hx)]
      · simp [hx]
  · intro g _
    congr 1
    funext x
    by_cases hx : x ∈ S <;> simp [hx]

/-- **A product of sums over the assignments on disjoint sets** is the sum over the assignments on their union of the
product, when each factor depends only on the values on its set. -/
lemma prod_sum_asgn [DecidableEq β] {κ : Type*} [DecidableEq κ] {M : Type*} [CommSemiring M] (A : ι → Finset β) (b₀ : β)
    (S : κ → Finset ι) (ψ : κ → (ι → β) → M) :
    ∀ K : Finset κ, (∀ a ∈ K, ∀ b ∈ K, a ≠ b → Disjoint (S a) (S b)) →
      (∀ a ∈ K, ∀ g g' : ι → β, (∀ x ∈ S a, g x = g' x) → ψ a g = ψ a g') →
      ∏ a ∈ K, ∑ g ∈ asgn (S a) A b₀, ψ a g = ∑ g ∈ asgn (K.biUnion S) A b₀, ∏ a ∈ K, ψ a g := by
  intro K
  induction K using Finset.induction_on with
  | empty =>
    intro _ _
    simp only [Finset.prod_empty, Finset.biUnion_empty]
    have : asgn (∅ : Finset ι) A b₀ = {fun _ => b₀} := by
      ext g
      simp only [asgn, Finset.notMem_empty, ↓reduceIte, Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun h => funext h, fun h x => by rw [h]⟩
    rw [this, Finset.sum_singleton]
  | insert a K ha ih =>
    intro hdis hψ
    have hdK : Disjoint (S a) (K.biUnion S) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hdis a (Finset.mem_insert_self a K) b (Finset.mem_insert_of_mem hb) (by rintro rfl; exact ha hb)
    rw [Finset.prod_insert ha,
      ih (fun x hx y hy => hdis x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
      (fun b hb => hψ b (Finset.mem_insert_of_mem hb)), Finset.biUnion_insert, sum_asgn_union hdK, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_congr rfl fun g₂ _ => ?_
    rw [Finset.prod_insert ha]
    congr 1
    · exact hψ a (Finset.mem_insert_self a K) _ _ fun x hx => by simp [hx]
    · refine Finset.prod_congr rfl fun b hb => hψ b (Finset.mem_insert_of_mem hb) _ _ fun x hx => ?_
      have : x ∉ S a := Finset.disjoint_left.1 (hdis b (Finset.mem_insert_of_mem hb) a (Finset.mem_insert_self a K)
        (by rintro rfl; exact ha hb)) hx
      simp [this]

/-- The assignments on the empty set: the default alone. -/
lemma asgn_empty {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β] (A : ι → Finset β) (b₀ : β) :
    asgn (∅ : Finset ι) A b₀ = {fun _ => b₀} := by
  ext g
  simp only [asgn, Finset.notMem_empty, ↓reduceIte, Fintype.mem_piFinset, Finset.mem_singleton]
  exact ⟨fun h => funext h, fun h x => by rw [h]⟩

/-- **Two channel functions on the slots `K` of a node are one assignment on its slots**: the pairs `(i m, j m)`. -/
lemma sum_chanFns_pair {N : ℕ} {M : Type*} [AddCommMonoid M] (n : Fin N) (K : Finset (Fin 5))
    (A₁ A₂ : Fin 5 → Finset ℕ) (A : Fin N × Fin 5 → Finset (ℕ × ℕ)) (hA : ∀ m ∈ K, A (n, m) = A₁ m ×ˢ A₂ m)
    (Φ : (Fin 5 → ℕ) → (Fin 5 → ℕ) → M) :
    ∑ i ∈ chanFns K A₁, ∑ j ∈ chanFns K A₂, Φ i j =
      ∑ g ∈ asgn (K.image fun m => (n, m)) A (0, 0), Φ (fun m => (g (n, m)).1) (fun m => (g (n, m)).2) := by
  have hT : ∀ x : Fin N × Fin 5, x ∈ K.image (fun m => (n, m)) ↔ x.1 = n ∧ x.2 ∈ K := by
    rintro ⟨a, b⟩
    simp only [Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨m, hm, rfl, rfl⟩; exact ⟨rfl, hm⟩
    · rintro ⟨rfl, hb⟩; exact ⟨b, hb, rfl, rfl⟩
  rw [← Finset.sum_product' (chanFns K A₁) (chanFns K A₂) Φ]
  refine Finset.sum_nbij' (fun p => fun x => if x.1 = n ∧ x.2 ∈ K then (p.1 x.2, p.2 x.2) else (0, 0))
    (fun g => (fun m => (g (n, m)).1, fun m => (g (n, m)).2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hp
    simp only [Finset.mem_product, chanFns, Fintype.mem_piFinset] at hp
    simp only [asgn, Fintype.mem_piFinset]
    intro x
    by_cases hx : x.1 = n ∧ x.2 ∈ K
    · have hxT : x ∈ K.image (fun m => (n, m)) := (hT x).2 hx
      obtain ⟨hx1, hx2⟩ := hx
      have h1 := hp.1 x.2; have h2 := hp.2 x.2
      simp only [hx2, ↓reduceIte] at h1 h2
      have : x = (n, x.2) := Prod.ext hx1 rfl
      simp only [hxT, ↓reduceIte, hx1, hx2, and_self]
      rw [this, hA x.2 hx2]
      exact Finset.mem_product.2 ⟨h1, h2⟩
    · have hxT : x ∉ K.image (fun m => (n, m)) := fun h => hx ((hT x).1 h)
      simp [hxT, hx]
  · intro g hg
    simp only [Finset.mem_product, chanFns, Fintype.mem_piFinset]
    refine ⟨fun m => ?_, fun m => ?_⟩
    · by_cases hm : m ∈ K
      · have := asgn_on hg ((hT (n, m)).2 ⟨rfl, hm⟩)
        rw [hA m hm] at this
        simp only [hm, ↓reduceIte]; exact (Finset.mem_product.1 this).1
      · simp [hm, asgn_off hg (fun h => hm ((hT (n, m)).1 h).2)]
    · by_cases hm : m ∈ K
      · have := asgn_on hg ((hT (n, m)).2 ⟨rfl, hm⟩)
        rw [hA m hm] at this
        simp only [hm, ↓reduceIte]; exact (Finset.mem_product.1 this).2
      · simp [hm, asgn_off hg (fun h => hm ((hT (n, m)).1 h).2)]
  · rintro ⟨i, j⟩ hp
    simp only [Finset.mem_product, chanFns, Fintype.mem_piFinset] at hp
    ext m
    · by_cases hm : m ∈ K
      · simp [hm]
      · have := hp.1 m; simp only [hm, ↓reduceIte, Finset.mem_singleton] at this; simp [hm, this]
    · by_cases hm : m ∈ K
      · simp [hm]
      · have := hp.2 m; simp only [hm, ↓reduceIte, Finset.mem_singleton] at this; simp [hm, this]
  · intro g hg
    funext x
    by_cases hx : x.1 = n ∧ x.2 ∈ K
    · have : x = (n, x.2) := Prod.ext hx.1 rfl
      simp only [hx, and_self, ↓reduceIte]
      rw [← this]
    · have hxT : x ∉ K.image (fun m => (n, m)) := fun h => hx ((hT x).1 h)
      simp [hx, asgn_off hg hxT]
  · rintro ⟨i, j⟩ hp
    simp only [Finset.mem_product, chanFns, Fintype.mem_piFinset] at hp
    congr 1
    · funext m
      by_cases hm : m ∈ K
      · simp [hm]
      · have := hp.1 m; simp only [hm, ↓reduceIte, Finset.mem_singleton] at this; simp [hm, this]
    · funext m
      by_cases hm : m ∈ K
      · simp [hm]
      · have := hp.2 m; simp only [hm, ↓reduceIte, Finset.mem_singleton] at this; simp [hm, this]

end asgn

variable {N : ℕ}

namespace GlueTree

variable (G : GlueTree N)

/-- The network glued into the slot `m` of `n` (the node itself if none is). -/
def child (n : Fin N) (m : Fin 5) : Fin N :=
  match G.kid n m with
  | some (c, _, _, _) => c
  | none => n

/-- **The glued slots of the subtree below `n`** at depth `d`. -/
def subE : ℕ → Fin N → Finset (Fin N × Fin 5)
  | 0, _ => ∅
  | d + 1, n => ((G.kidSet n).image fun m => (n, m)) ∪ (G.kidSet n).biUnion fun m => subE d (G.child n m)

/-- **The subtree below `n` is a tree** at depth `d`: the glued slots of the subtrees of distinct slots are disjoint and
do not contain the slots of `n`. -/
def IsTreeAt : ℕ → Fin N → Prop
  | 0, _ => True
  | d + 1, n => (∀ m ∈ G.kidSet n, IsTreeAt d (G.child n m)) ∧
      (∀ m ∈ G.kidSet n, ∀ m' ∈ G.kidSet n, (n, m') ∉ G.subE d (G.child n m)) ∧
      (∀ m ∈ G.kidSet n, ∀ m' ∈ G.kidSet n, m ≠ m' → Disjoint (G.subE d (G.child n m)) (G.subE d (G.child n m')))

/-- The channel pairs of a glued slot: a channel of its start legs and one of its end legs, within the level. -/
def edgeChan (r : ℕ) (x : Fin N × Fin 5) : Finset (ℕ × ℕ) :=
  chanR r (G.src x.1 x.2).1 (G.src x.1 x.2).2 ×ˢ chanR r (G.tgt x.1 x.2).1 (G.tgt x.1 x.2).2

/-- **The coefficient of a glued slot** on the channel pair `p`: `κ⁻¹ κ⁻¹ / Δ` when the channels agree, `0`
otherwise. -/
noncomputable def ecoef (θ₀ : ℝ) (x : Fin N × Fin 5) (p : ℕ × ℕ) : ℂ :=
  match G.kid x.1 x.2 with
  | none => 0
  | some _ =>
    if (G.src x.1 x.2).1 + (G.src x.1 x.2).2 - 2 * p.1 = (G.tgt x.1 x.2).1 + (G.tgt x.1 x.2).2 - 2 * p.2 then
      (kapRec (qE θ₀) (G.tgt x.1 x.2).1 (G.tgt x.1 x.2).2 p.2)⁻¹ *
        (kapRec (qE θ₀) (G.src x.1 x.2).1 (G.src x.1 x.2).2 p.1)⁻¹ /
        chebD (loopVal (qE θ₀)) ((G.src x.1 x.2).1 + (G.src x.1 x.2).2 - 2 * p.1)
    else 0

/-- The words of a glued node `c` in the slot `m` of `n`: the crossed channel dumbbell in its slot `m'`, the
dumbbells of its colours elsewhere. -/
noncomputable def kidWords (θ₀ : ℝ) (n : Fin N) (m : Fin 5) (c : Fin N) (m' : Fin 5) (xl xu : Bool) (i : ℕ) :
    Fin 5 → Module.End ℂ (ModelSpace ℂ) :=
  fun m'' => if m'' = m' then G.crossDumb θ₀ n m c m' xl xu i else G.nodeDumb θ₀ c m''

/-- **The node values of the subtree below `n`** on an assignment `g` of channel pairs: the node `n` with the channel
dumbbells of `g` in its glued slots and `Z` elsewhere, times the node values of the subtrees of its glued slots. -/
noncomputable def nodesVal (θ₀ : ℝ) : ℕ → Fin N → (Fin 5 → Module.End ℂ (ModelSpace ℂ)) →
    (Fin N × Fin 5 → ℕ × ℕ) → ℂ
  | 0, n, Z, _ => closedVal ((G.kind n).word (G.J n) θ₀
      (fun m => if m ∈ G.kidSet n then G.nodeDumb θ₀ n m else Z m))
  | d + 1, n, Z, g => closedVal ((G.kind n).word (G.J n) θ₀
      (fun m => if m ∈ G.kidSet n then G.chanDumb θ₀ n m (g (n, m)).1 (g (n, m)).2 else Z m)) *
    ∏ m ∈ G.kidSet n,
      match G.kid n m with
      | none => 1
      | some (c, m', xl, xu) => nodesVal θ₀ d c (G.kidWords θ₀ n m c m' xl xu (g (n, m)).1) g

/-- The child of a glued slot is the glued network. -/
lemma child_of_kid {n : Fin N} {m : Fin 5} {c : Fin N} {m' : Fin 5} {xl xu : Bool}
    (hk : G.kid n m = some (c, m', xl, xu)) : G.child n m = c := by
  simp [child, hk]

/-- The node values depend only on the assignment on the glued slots of the subtree. -/
lemma nodesVal_congr (θ₀ : ℝ) : ∀ d n Z (g g' : Fin N × Fin 5 → ℕ × ℕ), (∀ x ∈ G.subE d n, g x = g' x) →
    G.nodesVal θ₀ d n Z g = G.nodesVal θ₀ d n Z g' := by
  intro d
  induction d with
  | zero => intro n Z g g' _; rfl
  | succ d ih =>
    intro n Z g g' h
    have hT : ∀ m ∈ G.kidSet n, g (n, m) = g' (n, m) := fun m hm =>
      h _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨m, hm, rfl⟩))
    simp only [nodesVal]
    refine congrArg₂ (fun a b => a * b) (congrArg closedVal (congrArg ((G.kind n).word (G.J n) θ₀)
      (funext fun m => ?_))) (Finset.prod_congr rfl fun m hm => ?_)
    · split_ifs with hm
      · rw [hT m hm]
      · rfl
    · cases hk : G.kid n m with
      | none => rfl
      | some val =>
        obtain ⟨c, m', xl, xu⟩ := val
        simp only
        rw [hT m hm]
        refine ih c _ g g' fun x hx => h x (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨m, hm, ?_⟩))
        rw [G.child_of_kid hk]; exact hx

/-- The node values depend on the words `Z` only off the glued slots. -/
lemma nodesVal_congrZ (θ₀ : ℝ) (d : ℕ) (n : Fin N) {Z Z' : Fin 5 → Module.End ℂ (ModelSpace ℂ)}
    (hZ : ∀ m, m ∉ G.kidSet n → Z m = Z' m) (g : Fin N × Fin 5 → ℕ × ℕ) :
    G.nodesVal θ₀ d n Z g = G.nodesVal θ₀ d n Z' g := by
  have e : ∀ W : Fin 5 → Module.End ℂ (ModelSpace ℂ),
      (fun m => if m ∈ G.kidSet n then W m else Z m) = (fun m => if m ∈ G.kidSet n then W m else Z' m) := by
    intro W; funext m; split_ifs with hm
    · rfl
    · exact hZ m hm
  cases d with
  | zero => simp only [nodesVal]; rw [e]
  | succ d => simp only [nodesVal]; rw [e]

/-- The slot factor of the expansion is the slot coefficient times the expansion of the glued network. -/
lemma treeExp_slot (θ₀ : ℝ) (r d : ℕ) (n : Fin N) (m : Fin 5) (c : Fin N) (m' : Fin 5) (xl xu : Bool) (i j : ℕ)
    (hk : G.kid n m = some (c, m', xl, xu)) :
    (if (G.src n m).1 + (G.src n m).2 - 2 * i = (G.tgt n m).1 + (G.tgt n m).2 - 2 * j then
      (kapRec (qE θ₀) (G.tgt n m).1 (G.tgt n m).2 j)⁻¹ * (kapRec (qE θ₀) (G.src n m).1 (G.src n m).2 i)⁻¹ *
        (G.treeExp θ₀ r d c (G.kidWords θ₀ n m c m' xl xu i) /
          chebD (loopVal (qE θ₀)) ((G.src n m).1 + (G.src n m).2 - 2 * i))
      else 0) = G.ecoef θ₀ (n, m) (i, j) * G.treeExp θ₀ r d c (G.kidWords θ₀ n m c m' xl xu i) := by
  simp only [ecoef, hk]
  split_ifs <;> ring

/-- **The expansion of a glued tree is one sum over the channel pairs of its glued slots**: at depth `d`, on a subtree
that is a tree, the sum over the assignments of channel pairs to the glued slots of the product of the slot
coefficients times the node values. -/
theorem treeExp_eq_flat (θ₀ : ℝ) (r : ℕ) : ∀ d n, G.IsTreeAt d n → ∀ Z,
    G.treeExp θ₀ r d n Z = ∑ g ∈ asgn (G.subE d n) (G.edgeChan r) (0, 0),
      (∏ x ∈ G.subE d n, G.ecoef θ₀ x (g x)) * G.nodesVal θ₀ d n Z g := by
  intro d
  induction d with
  | zero =>
    intro n _ Z
    simp only [subE, asgn_empty, Finset.sum_singleton, Finset.prod_empty, one_mul]
    rfl
  | succ d ih =>
    intro n hT Z
    obtain ⟨hTk, hnot, hdis⟩ := hT
    set K := G.kidSet n with hK
    set T := K.image fun m => (n, m) with hTdef
    set U := K.biUnion fun m => G.subE d (G.child n m) with hU
    have hUT : ∀ x ∈ U, x ∉ T := by
      intro x hx hxT
      obtain ⟨m, hm, hxm⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨m', hm', rfl⟩ := Finset.mem_image.1 hxT
      exact hnot m hm m' hm' hxm
    have hTU : Disjoint T U := Finset.disjoint_left.2 fun x hxT hxU => hUT x hxU hxT
    have hsub : G.subE (d + 1) n = T ∪ U := rfl
    -- the right side: split the assignments into those on the slots of `n` and those below
    rw [hsub, sum_asgn_union hTU]
    -- the left side: the channel pairs of the slots of `n` as one assignment
    have hL : G.treeExp θ₀ r (d + 1) n Z =
        ∑ g₁ ∈ asgn T (G.edgeChan r) (0, 0),
          (∏ m ∈ K, match G.kid n m with
            | none => 0
            | some (c, m', xl, xu) => G.ecoef θ₀ (n, m) (g₁ (n, m)) *
                G.treeExp θ₀ r d c (G.kidWords θ₀ n m c m' xl xu (g₁ (n, m)).1)) *
          closedVal ((G.kind n).word (G.J n) θ₀
            (fun m => if m ∈ K then G.chanDumb θ₀ n m (g₁ (n, m)).1 (g₁ (n, m)).2 else Z m)) := by
      simp only [treeExp]
      rw [sum_chanFns_pair n K _ _ (G.edgeChan r) (fun m _ => rfl)]
      refine Finset.sum_congr rfl fun g₁ _ => ?_
      congr 1
      refine Finset.prod_congr rfl fun m _ => ?_
      cases hk : G.kid n m with
      | none => rfl
      | some val =>
        obtain ⟨c, m', xl, xu⟩ := val
        exact G.treeExp_slot θ₀ r d n m c m' xl xu _ _ hk
    rw [hL]
    refine Finset.sum_congr rfl fun g₁ hg₁ => ?_
    -- the assignments below: the product of the sums of the subtrees
    have hprodU : ∀ g : Fin N × Fin 5 → ℕ × ℕ, ∏ x ∈ U, G.ecoef θ₀ x (g x) =
        ∏ m ∈ K, ∏ x ∈ G.subE d (G.child n m), G.ecoef θ₀ x (g x) := fun g =>
      Finset.prod_biUnion fun a ha b hb hab => hdis a ha b hb hab
    have hprodT : ∀ g : Fin N × Fin 5 → ℕ × ℕ, ∏ x ∈ T, G.ecoef θ₀ x (g x) = ∏ m ∈ K, G.ecoef θ₀ (n, m) (g (n, m)) :=
      fun g => Finset.prod_image fun a _ b _ h => (Prod.mk.inj h).2
    -- the subtree sums, by the induction hypothesis
    have hsubs : ∏ m ∈ K, (match G.kid n m with
        | none => (0 : ℂ)
        | some (c, m', xl, xu) => G.ecoef θ₀ (n, m) (g₁ (n, m)) *
            G.treeExp θ₀ r d c (G.kidWords θ₀ n m c m' xl xu (g₁ (n, m)).1)) =
        (∏ m ∈ K, G.ecoef θ₀ (n, m) (g₁ (n, m))) *
          ∑ g₂ ∈ asgn U (G.edgeChan r) (0, 0), ∏ m ∈ K,
            ((∏ x ∈ G.subE d (G.child n m), G.ecoef θ₀ x (g₂ x)) *
              match G.kid n m with
              | none => 1
              | some (c, m', xl, xu) => G.nodesVal θ₀ d c (G.kidWords θ₀ n m c m' xl xu (g₁ (n, m)).1) g₂) := by
      rw [hU, ← prod_sum_asgn (G.edgeChan r) (0, 0) (fun m => G.subE d (G.child n m)) _ K
        (fun a ha b hb hab => hdis a ha b hb hab), ← Finset.prod_mul_distrib]
      · refine Finset.prod_congr rfl fun m hm => ?_
        cases hk : G.kid n m with
        | none => simp [hK, kidSet, hk] at hm
        | some val =>
          obtain ⟨c, m', xl, xu⟩ := val
          simp only
          rw [ih c (by rw [← G.child_of_kid hk]; exact hTk m hm), G.child_of_kid hk]
      · intro m hm g g' hgg
        congr 1
        · exact Finset.prod_congr rfl fun x hx => by rw [hgg x hx]
        · cases hk : G.kid n m with
          | none => rfl
          | some val =>
            obtain ⟨c, m', xl, xu⟩ := val
            simp only
            exact G.nodesVal_congr θ₀ d c _ g g' fun x hx => hgg x (by rw [G.child_of_kid hk]; exact hx)
    rw [hsubs, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g₂ _ => ?_
    set gm : Fin N × Fin 5 → ℕ × ℕ := fun y => if y ∈ T then g₁ y else g₂ y with hgm
    have hmT : ∀ m ∈ K, gm (n, m) = g₁ (n, m) := fun m hm => by
      have : (n, m) ∈ T := by rw [hTdef]; exact Finset.mem_image.2 ⟨m, hm, rfl⟩
      simp only [hgm, this, ↓reduceIte]
    have hmU : ∀ x ∈ U, gm x = g₂ x := fun x hx => by simp only [hgm, hUT x hx, ↓reduceIte]
    have A1 : ∏ m ∈ K, G.ecoef θ₀ (n, m) (gm (n, m)) = ∏ m ∈ K, G.ecoef θ₀ (n, m) (g₁ (n, m)) :=
      Finset.prod_congr rfl fun m hm => by rw [hmT m hm]
    have A2 : ∏ m ∈ K, ∏ x ∈ G.subE d (G.child n m), G.ecoef θ₀ x (gm x) =
        ∏ m ∈ K, ∏ x ∈ G.subE d (G.child n m), G.ecoef θ₀ x (g₂ x) :=
      Finset.prod_congr rfl fun m hm => Finset.prod_congr rfl fun x hx => by
        rw [hmU x (Finset.mem_biUnion.2 ⟨m, hm, hx⟩)]
    have A3 : G.nodesVal θ₀ (d + 1) n Z gm =
        closedVal ((G.kind n).word (G.J n) θ₀
          (fun m => if m ∈ K then G.chanDumb θ₀ n m (g₁ (n, m)).1 (g₁ (n, m)).2 else Z m)) *
        ∏ m ∈ K, (match G.kid n m with
          | none => (1 : ℂ)
          | some (c, m', xl, xu) => G.nodesVal θ₀ d c (G.kidWords θ₀ n m c m' xl xu (g₁ (n, m)).1) g₂) := by
      simp only [nodesVal]
      refine congrArg₂ (fun a b => a * b) (congrArg closedVal (congrArg ((G.kind n).word (G.J n) θ₀)
        (funext fun m => ?_))) (Finset.prod_congr rfl fun m hm => ?_)
      · split_ifs with hm
        · rw [hmT m hm]
        · rfl
      · cases hk : G.kid n m with
        | none => rfl
        | some val =>
          obtain ⟨c, m', xl, xu⟩ := val
          simp only
          rw [hmT m hm]
          exact G.nodesVal_congr θ₀ d c _ gm g₂ fun x hx =>
            hmU x (Finset.mem_biUnion.2 ⟨m, hm, by rw [G.child_of_kid hk]; exact hx⟩)
    rw [Finset.prod_union hTU, hprodT, hprodU, A1, A2, A3, Finset.prod_mul_distrib]
    ring

/-- The channels of a glued slot agree: the same colour at the start and the end legs. -/
def Match (x : Fin N × Fin 5) (p : ℕ × ℕ) : Prop :=
  (G.src x.1 x.2).1 + (G.src x.1 x.2).2 - 2 * p.1 = (G.tgt x.1 x.2).1 + (G.tgt x.1 x.2).2 - 2 * p.2

/-- Matching is decidable. -/
instance (x : Fin N × Fin 5) : DecidablePred (G.Match x) := fun _ => by unfold Match; infer_instance

/-- The colours of a glued slot within the level: those of its matching channel pairs. -/
def colSet (r : ℕ) (x : Fin N × Fin 5) : Finset ℕ :=
  ((G.edgeChan r x).filter (G.Match x)).image fun p => (G.src x.1 x.2).1 + (G.src x.1 x.2).2 - 2 * p.1

/-- The channel pair of a colour at a glued slot. -/
def pairOf (x : Fin N × Fin 5) (e : ℕ) : ℕ × ℕ :=
  (arms15 (G.src x.1 x.2).1 (G.src x.1 x.2).2 e, arms15 (G.tgt x.1 x.2).1 (G.tgt x.1 x.2).2 e)

/-- A matching channel pair within the level is the pair of its colour. -/
lemma pairOf_of_match {r : ℕ} {x : Fin N × Fin 5} {p : ℕ × ℕ} (hp : p ∈ G.edgeChan r x) (hm : G.Match x p) :
    G.pairOf x ((G.src x.1 x.2).1 + (G.src x.1 x.2).2 - 2 * p.1) = p := by
  simp only [edgeChan, Finset.mem_product] at hp
  have h1 := mem_filter_channel hp.1
  have h2 := mem_filter_channel hp.2
  unfold Match at hm
  unfold pairOf arms15
  ext <;> simp only <;> omega

/-- **The sum over the assignments of channel pairs is the sum over the assignments of colours**, when the slot weights
vanish off matching pairs. -/
theorem sum_asgn_eq_sum_col (r : ℕ) (E : Finset (Fin N × Fin 5)) (w : Fin N × Fin 5 → ℕ × ℕ → ℂ)
    (hw : ∀ x ∈ E, ∀ p, ¬ G.Match x p → w x p = 0) (F : (Fin N × Fin 5 → ℕ × ℕ) → ℂ) :
    ∑ g ∈ asgn E (G.edgeChan r) (0, 0), (∏ x ∈ E, w x (g x)) * F g =
      ∑ e ∈ asgn E (G.colSet r) 0, (∏ x ∈ E, w x (G.pairOf x (e x))) *
        F (fun x => if x ∈ E then G.pairOf x (e x) else (0, 0)) := by
  classical
  rw [← Finset.sum_filter_of_ne (p := fun g => ∀ x ∈ E, G.Match x (g x))]
  swap
  · intro g _ hne
    by_contra hall
    apply hne
    push Not at hall
    obtain ⟨x, hx, hnm⟩ := hall
    rw [Finset.prod_eq_zero hx (hw x hx _ hnm), zero_mul]
  refine Finset.sum_nbij' (fun g x => if x ∈ E then (G.src x.1 x.2).1 + (G.src x.1 x.2).2 - 2 * (g x).1 else 0)
    (fun e x => if x ∈ E then G.pairOf x (e x) else (0, 0)) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter] at hg
    simp only [asgn, Fintype.mem_piFinset]
    intro x
    by_cases hx : x ∈ E
    · simp only [hx, ↓reduceIte, colSet, Finset.mem_image, Finset.mem_filter]
      exact ⟨g x, ⟨asgn_on hg.1 hx, hg.2 x hx⟩, rfl⟩
    · simp [hx]
  · intro e he
    simp only [Finset.mem_filter, asgn, Fintype.mem_piFinset]
    have hon : ∀ x ∈ E, ∃ p ∈ G.edgeChan r x, G.Match x p ∧
        (G.src x.1 x.2).1 + (G.src x.1 x.2).2 - 2 * p.1 = e x := by
      intro x hx
      have := asgn_on he hx
      simp only [colSet, Finset.mem_image, Finset.mem_filter] at this
      obtain ⟨p, ⟨hp, hm⟩, hpe⟩ := this
      exact ⟨p, hp, hm, hpe⟩
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · by_cases hx : x ∈ E
      · obtain ⟨p, hp, hm, hpe⟩ := hon x hx
        simp only [hx, ↓reduceIte]
        rw [← hpe, G.pairOf_of_match hp hm]; exact hp
      · simp [hx]
    · obtain ⟨p, hp, hm, hpe⟩ := hon x hx
      simp only [hx, ↓reduceIte]
      rw [← hpe, G.pairOf_of_match hp hm]; exact hm
  · intro g hg
    simp only [Finset.mem_filter] at hg
    funext x
    by_cases hx : x ∈ E
    · simp only [hx, ↓reduceIte]; exact G.pairOf_of_match (asgn_on hg.1 hx) (hg.2 x hx)
    · simp [hx, asgn_off hg.1 hx]
  · intro e he
    funext x
    by_cases hx : x ∈ E
    · have := asgn_on he hx
      simp only [colSet, Finset.mem_image, Finset.mem_filter] at this
      obtain ⟨p, ⟨hp, hm⟩, hpe⟩ := this
      simp only [hx, ↓reduceIte]
      rw [← hpe, G.pairOf_of_match hp hm]
    · simp [hx, asgn_off he hx]
  · intro g hg
    simp only [Finset.mem_filter] at hg
    have hg' : g = fun x => if x ∈ E then G.pairOf x
        ((fun x => if x ∈ E then (G.src x.1 x.2).1 + (G.src x.1 x.2).2 - 2 * (g x).1 else 0) x) else (0, 0) := by
      funext x
      by_cases hx : x ∈ E
      · simp only [hx, ↓reduceIte]; exact (G.pairOf_of_match (asgn_on hg.1 hx) (hg.2 x hx)).symm
      · simp [hx, asgn_off hg.1 hx]
    conv_lhs => rw [hg']
    congr 1
    refine Finset.prod_congr rfl fun x hx => ?_
    simp [hx]

end GlueTree

end Lightlike.TV
