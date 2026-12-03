import Lightlike.TuraevViro.CraneYetterMoves
import Lightlike.TuraevViro.CraneYetterOrder

/-!
# Ordering independence from the star of an edge

The transposition of two adjacent values `a < b` of the vertex order changes the order only on the faces containing
both, the star of the edge `e = {a, b}`. The weight of a colouring is the weight `cyOuterW` of the faces not containing
`e` times the weight `cyEdgeStarW` of the faces containing it (`craneYetterWeight_eq_outer_star`), so the state sum is the
sum over the colourings of the faces not containing `e` of the outer weight times the local sum `cyStarSum` over the
colours of the faces containing `e` (`craneYetter_eq_star_sum`). The transposition keeps the order of every face not
containing `e`, hence the outer weight (`cyOuterW_swap`), and the state sum is unchanged as soon as the local sum of the
star is (`craneYetter_swap_of_edgeStar`). The invariance of the local sum, `EdgeStarSwap`, is a hypothesis here;
`swapInvariance_of_edgeStar` turns it into the swap step `SwapInvariance` of the reduction to adjacent swaps, and
`craneYetter_relabel_of_edgeStars` into ordering independence for every injective relabelling; the same on a class `P`
of complexes closed under permutations of the vertices (`craneYetter_relabel_of_edgeStarsOn`), for the complexes whose
edge links are triangulated 2-spheres, where the local identity is expected.
-/

open Finset Lightlike.FourD Complex4

namespace Lightlike.TV

section star

variable {V : Type*} [LinearOrder V]

/-- The weight of the faces of `K` that contain `σ`: loop values, tetrahedra and vertices. -/
noncomputable def cyEdgeStarW (r : ℕ) (K : Complex4 V) (σ : Finset V) (o : Finset V → ℤ) (col : Finset V → ℕ) : ℂ :=
  (∏ f ∈ K.tris.filter (σ ⊆ ·), (tlDelta r (col f) : ℂ)) *
    (∏ t ∈ K.tets.filter (σ ⊆ ·), (cyTetWeight r col t : ℂ)) *
    ∏ s ∈ K.simps.filter (σ ⊆ ·), cyVertexAt r col s (o s)

/-- **The weight around any set `σ`**: the weight of the faces not containing `σ` times that of the faces containing
it. -/
theorem craneYetterWeight_eq_outer_star (r : ℕ) (K : Complex4 V) (σ : Finset V) (o : Finset V → ℤ)
    (col : Finset V → ℕ) : craneYetterWeight r K o col = cyOuterW r K σ o col * cyEdgeStarW r K σ o col := by
  unfold craneYetterWeight cyOuterW cyEdgeStarW
  rw [← prod_filter_mul_prod_filter_not K.tris (σ ⊆ ·), ← prod_filter_mul_prod_filter_not K.tets (σ ⊆ ·),
    ← prod_filter_mul_prod_filter_not K.simps (σ ⊆ ·)]
  ring

/-- **The local sum of the star of `σ`**: for a colouring `c` of the faces not containing `σ`, the sum over the colours
of the faces containing `σ` of the weight of those faces. -/
noncomputable def cyStarSum (r : ℕ) (K : Complex4 V) (σ : Finset V) (o : Finset V → ℤ) (c : Finset V → ℕ) : ℂ :=
  ∑ d ∈ ((Lightlike.SpinFoam.colFaces K).filter (σ ⊆ ·)).pi (fun _ => range (r - 1)),
    cyEdgeStarW r K σ o (glueCol ((Lightlike.SpinFoam.colFaces K).filter (¬ σ ⊆ ·))
      ((Lightlike.SpinFoam.colFaces K).filter (σ ⊆ ·)) c
      (Lightlike.PR.extS ((Lightlike.SpinFoam.colFaces K).filter (σ ⊆ ·)) d))

/-- **The state sum around any set `σ`**: the sum over the colourings of the faces not containing `σ` of the outer
weight times the local sum of the star. -/
theorem craneYetter_eq_star_sum (r : ℕ) (K : Complex4 V) (σ : Finset V) (o : Finset V → ℤ) :
    craneYetter r K o = (cyN r : ℂ) ^ (((K.faces 0).card : ℤ) - (K.faces 1).card) *
      ∑ c ∈ ((Lightlike.SpinFoam.colFaces K).filter (¬ σ ⊆ ·)).pi (fun _ => range (r - 1)),
        cyOuterW r K σ o (Lightlike.PR.extS ((Lightlike.SpinFoam.colFaces K).filter (¬ σ ⊆ ·)) c) *
          cyStarSum r K σ o (Lightlike.PR.extS ((Lightlike.SpinFoam.colFaces K).filter (¬ σ ⊆ ·)) c) := by
  set O := (Lightlike.SpinFoam.colFaces K).filter (¬ σ ⊆ ·) with hO
  set A := (Lightlike.SpinFoam.colFaces K).filter (σ ⊆ ·) with hA
  have hOA : Lightlike.SpinFoam.colFaces K = O ∪ A := by
    rw [hO, hA, union_comm, filter_union_filter_not_eq]
  have hdisj : Disjoint O A := by
    rw [hO, hA]; exact disjoint_filter.mpr fun f _ h1 h2 => h1 h2
  unfold craneYetter
  congr 1
  rw [hOA, sum_pi_union_gen _ _ O A hdisj]
  refine sum_congr rfl fun c _ => ?_
  unfold cyStarSum
  rw [← hO, ← hA, mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [craneYetterWeight_eq_outer_star r K σ]
  congr 1
  refine cyOuterW_congr r K σ o fun f hf => ?_
  have hfA : f ∉ A := fun hm => hf (mem_filter.mp hm).2
  simp only [glueCol, hfA, ↓reduceIte]

end star

/-! ### The transposition of two adjacent values -/

section swap

variable {n : ℕ}

/-- The edge of two adjacent values. -/
def swapEdge (i : Fin n) : Finset (Fin (n + 1)) := {i.castSucc, i.succ}

/-- A set contains the edge iff it contains both values. -/
lemma swapEdge_subset_iff (i : Fin n) (x : Finset (Fin (n + 1))) :
    swapEdge i ⊆ x ↔ i.castSucc ∈ x ∧ i.succ ∈ x := by
  simp [swapEdge, insert_subset_iff]

/-- The transposition keeps the edge of its two values inside or outside every set. -/
lemma swapEdge_subset_image (i : Fin n) (x : Finset (Fin (n + 1))) :
    swapEdge i ⊆ x.image (Equiv.swap i.castSucc i.succ) ↔ swapEdge i ⊆ x := by
  rw [swapEdge_subset_iff, swapEdge_subset_iff]
  have h : ∀ y, y ∈ x.image (Equiv.swap i.castSucc i.succ) ↔ Equiv.swap i.castSucc i.succ y ∈ x := fun y => by
    rw [mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩; rwa [Equiv.swap_apply_self]
    · intro hy; exact ⟨_, hy, Equiv.swap_apply_self _ _ _⟩
  rw [h, h, Equiv.swap_apply_left, Equiv.swap_apply_right, and_comm]

/-- **The outer weight under the transposition**: the faces not containing the edge keep their order, so their weight
is unchanged. -/
theorem cyOuterW_swap (r : ℕ) (K : Complex4 (Fin (n + 1))) (o : Finset (Fin (n + 1)) → ℤ) (i : Fin n)
    (col : Finset (Fin (n + 1)) → ℕ) :
    cyOuterW r (K.relabel (Equiv.swap i.castSucc i.succ) (Equiv.injective _).injOn) (swapEdge i)
        (transport K (Equiv.swap i.castSucc i.succ) o) (pushCol K (Equiv.swap i.castSucc i.succ) col) =
      cyOuterW r K (swapEdge i) o col := by
  set g := Equiv.swap i.castSucc i.succ with hg
  have hf : Set.InjOn g K.verts := (Equiv.injective _).injOn
  have hmono : ∀ x : Finset (Fin (n + 1)), ¬ swapEdge i ⊆ x → StrictMonoOn g (x : Set _) := fun x hx =>
    swap_strictMonoOn i (s := (x : Set _)) (by simpa only [Finset.mem_coe, swapEdge_subset_iff] using hx)
  have hinj : ∀ k, Set.InjOn (Finset.image g) (K.faces k : Set (Finset (Fin (n + 1)))) := fun k x hx y hy h =>
    image_injOn_faces hf hx hy h
  have hfilt : ∀ S : Finset (Finset (Fin (n + 1))),
      (S.image (Finset.image g)).filter (fun x => ¬ swapEdge i ⊆ x) =
        (S.filter (fun x => ¬ swapEdge i ⊆ x)).image (Finset.image g) := fun S => by
    rw [filter_image]
    congr 1
    ext x
    simp only [mem_filter, hg, swapEdge_subset_image]
  unfold cyOuterW
  rw [show (K.relabel g hf).tris = K.tris.image (Finset.image g) from faces_relabel K hf 2,
    show (K.relabel g hf).tets = K.tets.image (Finset.image g) from faces_relabel K hf 3,
    show (K.relabel g hf).simps = K.simps.image (Finset.image g) from rfl, hfilt, hfilt, hfilt,
    prod_image fun x hx y hy h => hinj 2 (mem_filter.1 hx).1 (mem_filter.1 hy).1 h,
    prod_image fun x hx y hy h => hinj 3 (mem_filter.1 hx).1 (mem_filter.1 hy).1 h,
    prod_image fun x hx y hy h => image_injOn_faces hf (k := 4) (l := 4)
      (by rw [Complex4.faces_four]; exact (mem_filter.1 hx).1) (by rw [Complex4.faces_four]; exact (mem_filter.1 hy).1) h]
  congr 1
  congr 1
  · refine prod_congr rfl fun x hx => ?_
    rw [pushCol_image hf col (mem_colFaces_of_tri (mem_filter.1 hx).1)]
  · refine prod_congr rfl fun t ht => ?_
    rw [cyTetWeight_relabel r hf col (mem_filter.1 ht).1 (hmono t (mem_filter.1 ht).2)]
  · exact prod_congr rfl fun s hs => cyVertexAt_relabel r hf o col (mem_filter.1 hs).1 (hmono s (mem_filter.1 hs).2)

/-- **The local identity of the star of an edge** under the transposition of its two values: for every colouring `c` of
the faces not containing the edge, the local sum of the relabelled star (read through `pushCol`) is the local sum of the
star. -/
def EdgeStarSwap (r : ℕ) (K : Complex4 (Fin (n + 1))) (o : Finset (Fin (n + 1)) → ℤ) (i : Fin n) : Prop :=
  ∀ c : Finset (Fin (n + 1)) → ℕ,
    ∑ d ∈ ((Lightlike.SpinFoam.colFaces K).filter (swapEdge i ⊆ ·)).pi (fun _ => range (r - 1)),
      cyEdgeStarW r (K.relabel (Equiv.swap i.castSucc i.succ) (Equiv.injective _).injOn) (swapEdge i)
        (transport K (Equiv.swap i.castSucc i.succ) o)
        (pushCol K (Equiv.swap i.castSucc i.succ)
          (glueCol ((Lightlike.SpinFoam.colFaces K).filter (¬ swapEdge i ⊆ ·))
            ((Lightlike.SpinFoam.colFaces K).filter (swapEdge i ⊆ ·)) c
            (Lightlike.PR.extS ((Lightlike.SpinFoam.colFaces K).filter (swapEdge i ⊆ ·)) d))) =
      cyStarSum r K (swapEdge i) o c

/-- **The transposition of two adjacent values from the local identity of their edge.** -/
theorem craneYetter_swap_of_edgeStar (r : ℕ) (K : Complex4 (Fin (n + 1))) (o : Finset (Fin (n + 1)) → ℤ) (i : Fin n)
    (h : EdgeStarSwap r K o i) :
    craneYetter r (K.relabel (Equiv.swap i.castSucc i.succ) (Equiv.injective _).injOn)
      (transport K (Equiv.swap i.castSucc i.succ) o) = craneYetter r K o := by
  set g := Equiv.swap i.castSucc i.succ with hg
  set O := (Lightlike.SpinFoam.colFaces K).filter (¬ swapEdge i ⊆ ·) with hO
  set A := (Lightlike.SpinFoam.colFaces K).filter (swapEdge i ⊆ ·) with hA
  have hOA : Lightlike.SpinFoam.colFaces K = O ∪ A := by
    rw [hO, hA, union_comm, filter_union_filter_not_eq]
  have hdisj : Disjoint O A := by
    rw [hO, hA]; exact disjoint_filter.mpr fun f _ h1 h2 => h1 h2
  rw [craneYetter_relabel_eq_sum, craneYetter_eq_star_sum r K (swapEdge i) o, ← hO]
  congr 1
  conv_lhs => rw [hOA]
  rw [sum_pi_union_gen (M := ℂ) _
    (fun col => craneYetterWeight r (K.relabel g (Equiv.injective _).injOn) (transport K g o) (pushCol K g col)) O A hdisj]
  refine sum_congr rfl fun c _ => ?_
  rw [← h (Lightlike.PR.extS O c), ← hO, ← hA, mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [craneYetterWeight_eq_outer_star r _ (swapEdge i), cyOuterW_swap]
  congr 1
  refine cyOuterW_congr r K (swapEdge i) o fun f hf => ?_
  have hfA : f ∉ A := fun hm => hf (mem_filter.mp hm).2
  simp only [glueCol, hfA, ↓reduceIte]

/-- **The local identity of every edge star**, on oriented complexes in which every tetrahedron lies in exactly two
4-simplices. -/
def EdgeStarInvariance (r : ℕ) : Prop :=
  ∀ (n : ℕ) (K : Complex4 (Fin (n + 1))) (o : Finset (Fin (n + 1)) → ℤ), K.IsOrientation o →
    (∀ t ∈ K.tets, #(K.star t) = 2) → ∀ i : Fin n, EdgeStarSwap r K o i

/-- **The swap step from the edge stars.** -/
theorem swapInvariance_of_edgeStar (r : ℕ) (h : EdgeStarInvariance r) : SwapInvariance r :=
  fun n K o ho hcl i => craneYetter_swap_of_edgeStar r K o i (h n K o ho hcl i)

/-- **The local identity of every edge star on a class `P` of complexes**, on oriented complexes in which every
tetrahedron lies in exactly two 4-simplices. -/
def EdgeStarInvarianceOn (r : ℕ) (P : ∀ n : ℕ, Complex4 (Fin (n + 1)) → Prop) : Prop :=
  ∀ (n : ℕ) (K : Complex4 (Fin (n + 1))) (o : Finset (Fin (n + 1)) → ℤ), K.IsOrientation o →
    (∀ t ∈ K.tets, #(K.star t) = 2) → P n K → ∀ i : Fin n, EdgeStarSwap r K o i

/-- **The swap step on a class `P` from the edge stars.** -/
theorem swapInvarianceOn_of_edgeStar (r : ℕ) {P : ∀ n : ℕ, Complex4 (Fin (n + 1)) → Prop}
    (h : EdgeStarInvarianceOn r P) : SwapInvarianceOn r P :=
  fun n K o ho hcl hP i => craneYetter_swap_of_edgeStar r K o i (h n K o ho hcl hP i)

end swap

/-- **Ordering independence from the edge stars**: if the local sum of every edge star is unchanged by the transposition
of its two values, the state sum of every oriented complex in which every tetrahedron lies in exactly two 4-simplices
is unchanged by every injective relabelling, with the orientation transported. -/
theorem craneYetter_relabel_of_edgeStars (r : ℕ) (h : EdgeStarInvariance r) {V W : Type*} [LinearOrder V]
    [LinearOrder W] (K : Complex4 V) {o : Finset V → ℤ} (ho : K.IsOrientation o)
    (hcl : ∀ t ∈ K.tets, #(K.star t) = 2) {f : V → W} (hf : Set.InjOn f K.verts) :
    craneYetter r (K.relabel f hf) (transport K f o) = craneYetter r K o :=
  craneYetter_relabel_of_swaps r (swapInvariance_of_edgeStar r h) K ho hcl hf

/-- **Ordering independence on a class `P` of complexes from the edge stars**: let `P` be a class of complexes on
`Fin (n + 1)` closed under permutations of the vertices (for example: every edge link is a triangulated 2-sphere). If
the local sum of every edge star of the complexes of `P` is unchanged by the transposition of its two values, the state
sum of every oriented complex in which every tetrahedron lies in exactly two 4-simplices, and whose relabellings onto
`Fin (m + 1)` lie in `P`, is unchanged by every injective relabelling, with the orientation transported. -/
theorem craneYetter_relabel_of_edgeStarsOn (r : ℕ) {P : ∀ n : ℕ, Complex4 (Fin (n + 1)) → Prop}
    (hP : ∀ n (K : Complex4 (Fin (n + 1))) (σ : Equiv.Perm (Fin (n + 1))), P n K → P n (K.relabel σ σ.injective.injOn))
    (h : EdgeStarInvarianceOn r P) {V W : Type*} [LinearOrder V] [LinearOrder W] (K : Complex4 V)
    {o : Finset V → ℤ} (ho : K.IsOrientation o) (hcl : ∀ t ∈ K.tets, #(K.star t) = 2)
    (hPK : ∀ m (g : V → Fin (m + 1)) (hg : Set.InjOn g K.verts), P m (K.relabel g hg)) {f : V → W}
    (hf : Set.InjOn f K.verts) :
    craneYetter r (K.relabel f hf) (transport K f o) = craneYetter r K o :=
  craneYetter_relabel_of_swapsOn r hP (swapInvarianceOn_of_edgeStar r h) K ho hcl hPK hf

end Lightlike.TV
