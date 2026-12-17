import Lightlike.TuraevViro.CraneYetterPillow
import Lightlike.TuraevViro.CraneYetterMoves
import Lightlike.TuraevViro.CraneYetterRelabel
import Lightlike.TuraevViro.CraneYetterCKY

/-!
# `S⁴` at every level from the 1-5 identity and the pillow identity

The boundary of the 5-simplex (`sphere6`) is the 4-simplex `01234` glued along its boundary to the cone over that
boundary with apex `5`. Splitting the state sum at the apex (`craneYetter_eq_outer_sum_of_filter`, the bookkeeping of
`craneYetter_eq_outer_sum` without the freshness condition of a Pachner move) writes it as the sum over the colourings
of the faces of `01234` of the outer weight times the local sum of the cone. The 1-5 identity (`SphereH51`, the local
identity `h51` of `craneYetter_move_of_locals` for this cone, with the cone simplices carrying the reversed orientation)
turns the local sum into `N⁴` times the conjugate vertex of `01234` (`cyLocal_neg`), and the pillow identity
(`pillow_sum`, moved to the faces of `01234` inside `Fin 6` by `pillow_sum_sphere6`) sums `Φ · Φ̄` to `N⁶`. With
`N^{6 - 15}` in front the state sum is `N = N^{χ/2} κ⁰` (`craneYetter_sphere6_of_h51`).

The 1-5 identity is a hypothesis here.
-/

open Finset Lightlike.FourD Lightlike.FourD.Tests Complex4

namespace Lightlike.TV

local notation "CF" => Lightlike.SpinFoam.colFaces

section General

variable {V : Type*} [LinearOrder V] {K : Complex4 V} {σ τ : Finset V}

/-- **The weight around `σ`** when the 4-simplices containing `σ` are the `(σ ∪ τ) \ {v}`, `v ∈ τ`. -/
theorem craneYetterWeight_eq_outer_of_filter (r : ℕ)
    (hfs : K.simps.filter (σ ⊆ ·) = τ.image fun v => (σ ∪ τ).erase v) (o : Finset V → ℤ) (col : Finset V → ℕ) :
    craneYetterWeight r K o col = cyOuterW r K σ o col * cyInnerW r K σ τ o col := by
  rw [craneYetterWeight, cyOuterW, cyInnerW, ← prod_filter_mul_prod_filter_not K.tris (σ ⊆ ·),
    ← prod_filter_mul_prod_filter_not K.tets (σ ⊆ ·), ← prod_filter_mul_prod_filter_not K.simps (σ ⊆ ·),
    hfs, prod_image fun x hx y hy hxy =>
      erase_injOn_union (mem_union_right σ hx) (mem_union_right σ hy) hxy]
  ring

/-- **The state sum around `σ`**: the sum over the outer colourings of the outer weight times the local sum, whenever
the 4-simplices containing `σ` are the `(σ ∪ τ) \ {v}`, `v ∈ τ`. -/
theorem craneYetter_eq_outer_sum_of_filter (r : ℕ)
    (hfs : K.simps.filter (σ ⊆ ·) = τ.image fun v => (σ ∪ τ).erase v) (o : Finset V → ℤ) :
    craneYetter r K o = (cyN r : ℂ) ^ (((K.faces 0).card : ℤ) - (K.faces 1).card) *
      ∑ c ∈ ((CF K).filter (¬ σ ⊆ ·)).pi (fun _ => range (r - 1)),
        cyOuterW r K σ o (Lightlike.PR.extS ((CF K).filter (¬ σ ⊆ ·)) c) *
          cyLocal r K σ τ o (Lightlike.PR.extS ((CF K).filter (¬ σ ⊆ ·)) c) := by
  set O := (CF K).filter (¬ σ ⊆ ·) with hO
  set A := (CF K).filter (σ ⊆ ·) with hA
  have hOA : CF K = O ∪ A := by
    rw [hO, hA, union_comm, filter_union_filter_not_eq]
  have hdisj : Disjoint O A := by
    rw [hO, hA]; exact disjoint_filter.mpr fun f _ h1 h2 => h1 h2
  unfold craneYetter
  congr 1
  rw [hOA, sum_pi_union_gen _ _ O A hdisj]
  refine sum_congr rfl fun c _ => ?_
  unfold cyLocal
  rw [← hO, ← hA, mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [craneYetterWeight_eq_outer_of_filter r hfs]
  congr 1
  refine cyOuterW_congr r K σ o fun f hf => ?_
  have hfA : f ∉ A := fun hm => hf (mem_filter.mp hm).2
  simp only [glueCol, hfA, ↓reduceIte]

/-- The vertex with the reversed orientation is the conjugate vertex, for an orientation `±1`. -/
lemma cyVertexAt_neg_of (r : ℕ) (col : Finset V → ℕ) (s : Finset V) {o : ℤ} (ho : o = 1 ∨ o = -1) :
    cyVertexAt r col s (-o) = (starRingEnd ℂ) (cyVertexAt r col s o) := by
  rcases ho with rfl | rfl
  · exact cyVertexAt_neg r col s
  · rw [neg_neg, cyVertexAt_neg, Complex.conj_conj]

/-- **Reversing the orientation of the star conjugates the local sum** (the loop values and the tetrahedron weights are
real). -/
lemma cyLocal_neg (r : ℕ) (K : Complex4 V) (σ τ : Finset V) (o : Finset V → ℤ)
    (ho : ∀ v ∈ τ, o ((σ ∪ τ).erase v) = 1 ∨ o ((σ ∪ τ).erase v) = -1) (c : Finset V → ℕ) :
    cyLocal r K σ τ (fun s => -o s) c = (starRingEnd ℂ) (cyLocal r K σ τ o c) := by
  unfold cyLocal cyInnerW
  rw [map_sum]
  refine sum_congr rfl fun d _ => ?_
  simp only [map_mul, map_prod, Complex.conj_ofReal]
  congr 1
  exact prod_congr rfl fun v hv => cyVertexAt_neg_of r _ _ (ho v hv)

end General

section Relabel

variable {V W : Type*} [LinearOrder V] [LinearOrder W]

/-- **Summing over the colourings of a relabelled complex** is summing over the colourings of the complex, pushed
forward (any value monoid). -/
theorem sum_pi_relabel {M : Type*} [AddCommMonoid M] (K : Complex4 V) {f : V → W} (hf : Set.InjOn f K.verts)
    (n : ℕ) (F : (Finset W → ℕ) → M) :
    ∑ c' ∈ (CF (K.relabel f hf)).pi (fun _ => range n), F (Lightlike.PR.extS (CF (K.relabel f hf)) c') =
      ∑ c ∈ (CF K).pi (fun _ => range n), F (pushCol K f (Lightlike.PR.extS (CF K) c)) := by
  have hCS' := colFaces_relabel K hf
  have hmem' : ∀ x ∈ CF K, x.image f ∈ CF (K.relabel f hf) := fun x hx => by
    rw [hCS']; exact mem_image_of_mem _ hx
  refine Finset.sum_nbij' (fun c' x hx => c' (x.image f) (hmem' x hx))
    (fun c x' _ => pushCol K f (Lightlike.PR.extS (CF K) c) x') ?_ ?_ ?_ ?_ ?_
  · intro c' hc'
    rw [Finset.mem_pi] at hc' ⊢
    exact fun x hx => hc' _ _
  · intro c hc
    rw [Finset.mem_pi] at hc ⊢
    intro x' hx'
    rw [hCS'] at hx'
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hx'
    rw [pushCol_image hf _ hx, extS_mem c hx]
    exact hc x hx
  · intro c' _
    funext x' hx'
    have hx'' := hx'
    rw [hCS'] at hx''
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hx''
    rw [pushCol_image hf _ hx, extS_mem _ hx]
  · intro c _
    funext x hx
    show pushCol K f (Lightlike.PR.extS (CF K) c) (x.image f) = c x hx
    rw [pushCol_image hf _ hx, extS_mem c hx]
  · intro c' _
    congr 1
    funext x'
    by_cases hx' : x' ∈ CF (K.relabel f hf)
    · rw [extS_mem _ hx']
      have hx'' := hx'
      rw [hCS'] at hx''
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hx''
      rw [pushCol_image hf _ hx, extS_mem _ hx]
    · rw [extS_not_mem _ hx', pushCol_of_not_mem hf _ hx']

end Relabel

/-! ### The boundary of the 5-simplex -/

/-- `Fin.castSucc` is injective on the vertices of the 4-simplex. -/
lemma castSucc_injOn_delta4 : Set.InjOn (Fin.castSucc : Fin 5 → Fin 6) delta4.verts :=
  (Fin.castSucc_injective 5).injOn

/-- `Fin.castSucc` preserves the order on every set of vertices. -/
lemma castSucc_strictMonoOn (s : Finset (Fin 5)) : StrictMonoOn (Fin.castSucc : Fin 5 → Fin 6) (s : Set (Fin 5)) :=
  fun _ _ _ _ h => Fin.castSucc_lt_castSucc_iff.mpr h

/-- The 4-simplices of `sphere6` through `5` are the cone simplices `univ \ {v}`, `v ≠ 5`. -/
lemma sphere6_filter_simps :
    sphere6.simps.filter (({5} : Finset (Fin 6)) ⊆ ·) =
      (univ.erase (5 : Fin 6)).image fun v => (({5} : Finset (Fin 6)) ∪ univ.erase 5).erase v := by
  decide +kernel

/-- **The pillow identity on the faces of `01234` inside `Fin 6`.** -/
theorem pillow_sum_sphere6 (r : ℕ) (hr : 3 ≤ r) :
    ∑ c ∈ ((CF sphere6).filter (¬ ({5} : Finset (Fin 6)) ⊆ ·)).pi (fun _ => range (r - 1)),
      ((∏ f ∈ sphere6.tris.filter (¬ ({5} : Finset (Fin 6)) ⊆ ·),
          (tlDelta r (Lightlike.PR.extS ((CF sphere6).filter (¬ ({5} : Finset (Fin 6)) ⊆ ·)) c f) : ℂ)) *
        (∏ t ∈ sphere6.tets.filter (¬ ({5} : Finset (Fin 6)) ⊆ ·),
          (cyTetWeight r (Lightlike.PR.extS ((CF sphere6).filter (¬ ({5} : Finset (Fin 6)) ⊆ ·)) c) t : ℂ)) *
        (cyVertexAt r (Lightlike.PR.extS ((CF sphere6).filter (¬ ({5} : Finset (Fin 6)) ⊆ ·)) c) (univ.erase 5) 1 *
          cyVertexAt r (Lightlike.PR.extS ((CF sphere6).filter (¬ ({5} : Finset (Fin 6)) ⊆ ·)) c)
            (univ.erase 5) (-1))) =
      (cyN r : ℂ) ^ 6 := by
  have hf := castSucc_injOn_delta4
  have hO : (CF sphere6).filter (¬ ({5} : Finset (Fin 6)) ⊆ ·) = CF (delta4.relabel Fin.castSucc hf) := by
    rw [colFaces_relabel]; decide +kernel
  have htris : sphere6.tris.filter (¬ ({5} : Finset (Fin 6)) ⊆ ·) = delta4.tris.image (Finset.image Fin.castSucc) := by
    decide +kernel
  have htets : sphere6.tets.filter (¬ ({5} : Finset (Fin 6)) ⊆ ·) = delta4.tets.image (Finset.image Fin.castSucc) := by
    decide +kernel
  have hs : univ.erase (5 : Fin 6) = (univ : Finset (Fin 5)).image Fin.castSucc := by decide
  have hsimp : (univ : Finset (Fin 5)) ∈ delta4.simps := by decide +kernel
  have hinj : ∀ k, Set.InjOn (Finset.image (Fin.castSucc : Fin 5 → Fin 6)) (delta4.faces k : Set (Finset (Fin 5))) :=
    fun k x hx y hy h => image_injOn_faces hf hx hy h
  rw [hO]
  refine (sum_pi_relabel delta4 hf (r - 1) (fun col : Finset (Fin 6) → ℕ =>
    ((∏ f ∈ sphere6.tris.filter (¬ ({5} : Finset (Fin 6)) ⊆ ·), (tlDelta r (col f) : ℂ)) *
      (∏ t ∈ sphere6.tets.filter (¬ ({5} : Finset (Fin 6)) ⊆ ·), (cyTetWeight r col t : ℂ)) *
      (cyVertexAt r col (univ.erase 5) 1 * cyVertexAt r col (univ.erase 5) (-1))))).trans ?_
  rw [← pillow_sum r hr]
  refine sum_congr rfl fun c _ => ?_
  set col := Lightlike.PR.extS (CF delta4) c
  have hv : ∀ e : ℤ, cyVertexAt r (pushCol delta4 Fin.castSucc col) (univ.erase 5) e = cyVertexAt r col univ e := by
    intro e
    have h := cyVertexAt_relabel r hf (fun _ => e) col hsimp (castSucc_strictMonoOn univ)
    rwa [transport_image hf _ hsimp, tSign_of_strictMonoOn _ (castSucc_strictMonoOn univ), mul_one, ← hs] at h
  have htri : ∀ f ∈ delta4.tris,
      (tlDelta r (pushCol delta4 Fin.castSucc col (f.image Fin.castSucc)) : ℂ) = tlDelta r (col f) :=
    fun f hf' => by rw [pushCol_image hf col (mem_colFaces_of_tri hf')]
  have htet : ∀ t ∈ delta4.tets,
      (cyTetWeight r (pushCol delta4 Fin.castSucc col) (t.image Fin.castSucc) : ℂ) = cyTetWeight r col t :=
    fun t ht => by rw [cyTetWeight_relabel r hf col ht (castSucc_strictMonoOn t)]
  rw [hv, hv, htris, htets, prod_image (hinj 2), prod_image (hinj 3), prod_congr rfl htri, prod_congr rfl htet]

/-- **The 1-5 identity on the boundary of the 5-simplex** (QU2 m1): for every colouring within the level, `N⁴` times
the vertex of `01234` equals the local sum of the cone over its boundary with apex `5`, the cone simplices carrying the
reversed orientation. This is the local identity `h51` of `craneYetter_move_of_locals` for this cone. -/
def SphereH51 (r : ℕ) : Prop :=
  ∀ c : Finset (Fin 6) → ℕ, (∀ f, c f < r - 1) →
    (cyN r : ℂ) ^ 4 * cyVertexAt r c (univ.erase 5) (relSign (univ : Finset (Fin 6)) (univ.erase 5)) =
      cyLocal r sphere6 {5} (univ.erase 5) (fun s => -relSign (univ : Finset (Fin 6)) s) c

set_option maxRecDepth 10000 in
/-- **`S⁴` at every level, given the 1-5 identity.** For every `r ≥ 3`, if the 1-5 identity holds on the boundary of the
5-simplex, its Crane–Yetter state sum is `N^{χ/2} κ^σ` with `χ = 2` and `σ = 0`, i.e. `N = cyN r`. -/
theorem craneYetter_sphere6_of_h51 (r : ℕ) (hr : 3 ≤ r) (h51 : SphereH51 r) :
    craneYetter r sphere6 (relSign univ) = ckyValue r sphere6.euler4 0 := by
  have hN : (0 : ℝ) ≤ cyN r := (cyN_pos (by omega : 2 ≤ r)).le
  have he : sphere6.euler4 = 2 := sphere6_checks.2.1
  have h0 : (sphere6.faces 0).card = 6 := by decide +kernel
  have h1 : (sphere6.faces 1).card = 15 := by decide +kernel
  have hsimps : sphere6.simps.filter (fun s => ¬ ({5} : Finset (Fin 6)) ⊆ s) = {univ.erase 5} := by decide +kernel
  have hrel : relSign (univ : Finset (Fin 6)) (univ.erase 5) = -1 := by decide
  have hcone : ∀ v ∈ univ.erase (5 : Fin 6),
      -relSign univ ((({5} : Finset (Fin 6)) ∪ univ.erase 5).erase v) = 1 ∨
        -relSign univ ((({5} : Finset (Fin 6)) ∪ univ.erase 5).erase v) = -1 := by decide
  rw [craneYetter_eq_outer_sum_of_filter r sphere6_filter_simps, h0, h1, he, ckyValue]
  set O := (CF sphere6).filter (¬ ({5} : Finset (Fin 6)) ⊆ ·)
  have hloc : ∀ c ∈ O.pi (fun _ => range (r - 1)),
      cyLocal r sphere6 {5} (univ.erase 5) (relSign univ) (Lightlike.PR.extS O c) =
        (cyN r : ℂ) ^ 4 * cyVertexAt r (Lightlike.PR.extS O c) (univ.erase 5) 1 := by
    intro c hc
    have hlt : ∀ f, Lightlike.PR.extS O c f < r - 1 := by
      intro f
      by_cases hf : f ∈ O
      · rw [extS_mem _ hf]; exact mem_range.mp (mem_pi.mp hc f hf)
      · rw [extS_not_mem _ hf]; omega
    have h := cyLocal_neg r sphere6 {5} (univ.erase 5) (fun s => -relSign univ s) hcone (Lightlike.PR.extS O c)
    simp only [neg_neg] at h
    rw [h, ← h51 _ hlt, map_mul, map_pow, Complex.conj_ofReal, hrel,
      ← cyVertexAt_neg_of r _ _ (Or.inr rfl), neg_neg]
  have hsum : ∀ c ∈ O.pi (fun _ => range (r - 1)),
      cyOuterW r sphere6 {5} (relSign univ) (Lightlike.PR.extS O c) *
          cyLocal r sphere6 {5} (univ.erase 5) (relSign univ) (Lightlike.PR.extS O c) =
        (cyN r : ℂ) ^ 4 *
          ((∏ f ∈ sphere6.tris.filter (¬ ({5} : Finset (Fin 6)) ⊆ ·), (tlDelta r (Lightlike.PR.extS O c f) : ℂ)) *
            (∏ t ∈ sphere6.tets.filter (¬ ({5} : Finset (Fin 6)) ⊆ ·),
              (cyTetWeight r (Lightlike.PR.extS O c) t : ℂ)) *
            (cyVertexAt r (Lightlike.PR.extS O c) (univ.erase 5) 1 *
              cyVertexAt r (Lightlike.PR.extS O c) (univ.erase 5) (-1))) := by
    intro c hc
    rw [hloc c hc, cyOuterW, hsimps, prod_singleton, hrel]
    ring
  rw [sum_congr rfl hsum, ← mul_sum, pillow_sum_sphere6 r hr, zpow_zero, mul_one]
  have hsq : (((Real.sqrt (cyN r) : ℝ) : ℂ)) ^ (2 : ℤ) = (cyN r : ℂ) := by
    rw [zpow_two, ← Complex.ofReal_mul, Real.mul_self_sqrt hN]
  rw [hsq]
  have hN0 : (cyN r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (cyN_pos (by omega : 2 ≤ r)).ne'
  rw [show ((6 : ℕ) : ℤ) - ((15 : ℕ) : ℤ) = -9 by norm_num, ← mul_assoc, ← zpow_natCast, ← zpow_natCast,
    ← zpow_add₀ hN0, ← zpow_add₀ hN0]
  norm_num

end Lightlike.TV
