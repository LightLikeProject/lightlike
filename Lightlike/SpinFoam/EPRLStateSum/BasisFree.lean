import Lightlike.SpinFoam.EPRLStateSum.NetworkCovariance
import Lightlike.Recoupling.Span
import Lightlike.SpinFoam.EPRLStateSum.NodeCoefOrth
import Lightlike.SpinFoam.EPRLStateSum.BoneAmplitude

/-!
# The EPRL state sum does not depend on a basis of the tetrahedra

`amplitudeI` labels each tetrahedron `t` of a closed complex by the sorted-leg intertwiners `ι_z = fourJT (legs t) z`. Take
any other family `ψ_t` of tensors on the legs of `t` along which every invariant tensor expands,
`u = Σ_k ⟨ψ_k, u⟩ ψ_k` (for instance any orthonormal basis of the invariants). The transition from a `ψ`-label `k` to the
positional label `x` of a node is `Σ_z ⟨ψ_k, ι_z⟩ nodeT(z, x)` (`nodeTB`), the overlap of `ψ_k` with the positional
intertwiner read through the sorted basis. The state sum with these labels equals `amplitudeI` (`amplitudeIB_eq_amplitudeI`).

The proof is Parseval on the invariants (`Recoupling.sum_inner_mul_inner_of_span`): each tetrahedron of a closed complex
has two incidences (`fiberOf_card`), so its label sum is the kernel `Σ_k ⟨ψ_k, ι_z⟩ ⟨ψ_k, ι_z'⟩ = ⟨ι_z, ι_z'⟩`, which does
not depend on `ψ`; the rest of the sum factors through these kernels (`sum_prod_vertex_eq`).

The vertex itself is the contraction of the sorted-leg intertwiners along the links,
`Lightlike.SpinFoam.EPRLStateSum.simpEIAux_eq_contract5` in `Lightlike/SpinFoam/EPRLStateSum/SortedVertex.lean`, imported here
through `BasisFree → NetworkCovariance → RelabelComplex → ComplexNetwork → SortedVertex`.
-/

open Finset Lightlike.FourD Lightlike.Recoupling Lightlike.Pentagon

namespace Lightlike.SpinFoam.EPRLStateSum

section Abstract

variable {S T : Type*} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

/-- **A sum of products of vertices depends only on the kernels of the labels**: if the labelled factors `N` and `N'` give the
same kernel `Σ_k Π_{p ∈ fibre t} N p k (y p)` at every tetrahedron `t` and every family of positional labels `y`, the label
sums of the products of the vertices `Σ_x (Π_a N (s, a) (i (τ (s, a))) (x a)) F s x` agree. -/
theorem sum_prod_vertex_eq (τ : S × Fin 5 → T) (P : S → Fin 5 → Finset ℕ) (F : S → (Fin 5 → ℕ) → ℂ)
    (B B' : T → Finset ℕ) (N N' : S × Fin 5 → ℕ → ℕ → ℝ)
    (hker : ∀ t (y : S × Fin 5 → ℕ),
      ∑ k ∈ B t, ∏ p ∈ univ.filter (fun p => τ p = t), (N p k (y p) : ℂ) =
        ∑ k ∈ B' t, ∏ p ∈ univ.filter (fun p => τ p = t), (N' p k (y p) : ℂ)) :
    ∑ i ∈ Fintype.piFinset B, ∏ s : S, ∑ x ∈ Fintype.piFinset (P s),
        (∏ a, (N (s, a) (i (τ (s, a))) (x a) : ℂ)) * F s x =
      ∑ i ∈ Fintype.piFinset B', ∏ s : S, ∑ x ∈ Fintype.piFinset (P s),
        (∏ a, (N' (s, a) (i (τ (s, a))) (x a) : ℂ)) * F s x := by
  -- expand the product of the vertex sums, exchange with the label sum, and factor the labels by tetrahedra
  have key : ∀ (B₀ : T → Finset ℕ) (N₀ : S × Fin 5 → ℕ → ℕ → ℝ),
      ∑ i ∈ Fintype.piFinset B₀, ∏ s : S, ∑ x ∈ Fintype.piFinset (P s),
          (∏ a, (N₀ (s, a) (i (τ (s, a))) (x a) : ℂ)) * F s x =
        ∑ X ∈ Fintype.piFinset (fun s => Fintype.piFinset (P s)), (∏ s, F s (X s)) *
          ∏ t : T, ∑ k ∈ B₀ t, ∏ p ∈ univ.filter (fun p => τ p = t), (N₀ p k (X p.1 p.2) : ℂ) := by
    intro B₀ N₀
    simp_rw [Finset.prod_univ_sum (t := fun s => Fintype.piFinset (P s))]
    rw [sum_comm]
    refine sum_congr rfl fun X _ => ?_
    have h1 : ∀ i : T → ℕ, ∏ s, (∏ a, (N₀ (s, a) (i (τ (s, a))) (X s a) : ℂ)) * F s (X s) =
        (∏ s, F s (X s)) * ∏ t : T, ∏ p ∈ univ.filter (fun p => τ p = t), (N₀ p (i t) (X p.1 p.2) : ℂ) := by
      intro i
      rw [prod_mul_distrib, mul_comm]
      congr 1
      rw [← Fintype.prod_prod_type' (fun s a => (N₀ (s, a) (i (τ (s, a))) (X s a) : ℂ)),
        ← Finset.prod_fiberwise univ τ (fun p => (N₀ p (i (τ p)) (X p.1 p.2) : ℂ))]
      refine prod_congr rfl fun t _ => prod_congr rfl fun p hp => ?_
      rw [(mem_filter.1 hp).2]
    simp_rw [h1, ← mul_sum]
    congr 1
    rw [Finset.prod_univ_sum (t := B₀)
      (f := fun t k => ∏ p ∈ univ.filter (fun p => τ p = t), (N₀ p k (X p.1 p.2) : ℂ))]
  rw [key B N, key B' N']
  refine sum_congr rfl fun X _ => ?_
  congr 1
  exact prod_congr rfl fun t _ => hker t (fun p => X p.1 p.2)

end Abstract

/-- **The vertex does not depend on a basis of the tetrahedra**: for symmetric triangle spins `J`, the contraction along the
ten links of `K₅` of any node tensors `T a = Σ_{z ∈ B a} c a z ι_z` in the span of the sorted-leg intertwiners is the
combination `Σ_z (Π_a c a (z a)) simpEIAux J z` of the intrinsic vertex in the sorted basis. With `c a z = ⟨ι_z, ψ_k⟩` this is
the vertex in the basis `ψ`: one contraction, read in any basis. -/
theorem contract5_eq_sum_simpEIAux (J : Fin 5 → Fin 5 → ℕ) (hJ : ∀ p q, J p q = J q p) (B : Fin 5 → Finset ℕ)
    (c : Fin 5 → ℕ → ℝ) (T : Fin 5 → (Fin 5 → ℤ) → ℝ)
    (hT : ∀ a μ, T a μ = ∑ z ∈ B a, c a z * sortT J (fun _ => z) a μ) :
    contract5 J T = ∑ z ∈ Fintype.piFinset B, (∏ a, c a (z a)) * simpEIAux J z := by
  have h : T = fun a μ => ∑ z ∈ B a, c a z * sortT J (fun _ => z) a μ := funext fun a => funext fun μ => hT a μ
  rw [h, contract5_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [simpEIAux_eq_contract5 J hJ z]
  rfl

section Complex

variable {V : Type*} [LinearOrder V]

/-- The box of the projections of the four sorted legs of the tetrahedron `t`. -/
noncomputable def tetBox4 (K : Complex4 V) (col : Finset V → ℕ) (t : K.tets) : Finset (Fin 4 → ℤ) :=
  box4 (tetLeg K col t 0) (tetLeg K col t 1) (tetLeg K col t 2) (tetLeg K col t 3)

/-- The sorted-leg intertwiner `ι_z` of the tetrahedron `t`. -/
noncomputable def tetIota (K : Complex4 V) (col : Finset V → ℕ) (t : K.tets) (z : ℕ) : (Fin 4 → ℤ) → ℝ :=
  fourJT (tetLeg K col t 0) (tetLeg K col t 1) (tetLeg K col t 2) (tetLeg K col t 3) z

/-- **A spanning family for the tetrahedron invariants**: every invariant tensor on the legs of each tetrahedron is the sum of
its components along `ψ t`, `u = Σ_{k ∈ B t} ⟨ψ_k, u⟩ ψ_k`. Any orthonormal basis of the invariants is one, and so is any
orthonormal basis of all tensors on the legs: the `ψ_k` need not be invariant. -/
def SpansInv (K : Complex4 V) (col : Finset V → ℕ) (B : K.tets → Finset ℕ) (ψ : K.tets → ℕ → (Fin 4 → ℤ) → ℝ) : Prop :=
  ∀ t u, IsInv ![tetLeg K col t 0, tetLeg K col t 1, tetLeg K col t 2, tetLeg K col t 3] ![false, false, false, false] u →
    ∀ μ ∈ tetBox4 K col t, u μ = ∑ k ∈ B t, (∑ ν ∈ tetBox4 K col t, ψ t k ν * u ν) * ψ t k μ

/-- **The transition matrix in the basis `ψ`** at the node `a` of `s`: `Σ_z ⟨ψ_k, ι_z⟩ nodeT(z, x)`. -/
noncomputable def nodeTB (K : Complex4 V) (col : Finset V → ℕ) (ψ : K.tets → ℕ → (Fin 4 → ℤ) → ℝ)
    (p : K.simps × Fin 5) (k x : ℕ) : ℝ :=
  ∑ z ∈ tetBoxI K col (incTet K p),
    (∑ μ ∈ tetBox4 K col (incTet K p), ψ (incTet K p) k μ * tetIota K col (incTet K p) z μ) *
      nodeT (complexJ K col p.1) p.2 z x

/-- **The EPRL vertex with the tetrahedra labelled in the basis `ψ`**. -/
noncomputable def vertexIB (γ : ℝ) (K : Complex4 V) (col : Finset V → ℕ) (ψ : K.tets → ℕ → (Fin 4 → ℤ) → ℝ)
    (i : K.tets → ℕ) (s : K.simps) : ℂ :=
  ∑ x ∈ Fintype.piFinset (posBox (complexJ K col s)),
    (∏ a, (nodeTB K col ψ (s, a) (i (incTet K (s, a))) (x a) : ℂ)) * simpEL γ (edgeSpins (complexJ K col s)) x

/-- **The EPRL state sum with the tetrahedra labelled in the bases `ψ`** (labels in the boxes `B`), for each colouring. -/
noncomputable def amplitudeIB (γ : ℝ) (K : Complex4 V) (cut : Finset V → ℕ) (B : (Finset V → ℕ) → K.tets → Finset ℕ)
    (ψ : (Finset V → ℕ) → K.tets → ℕ → (Fin 4 → ℤ) → ℝ) : ℂ :=
  ∑ c ∈ K.tris.pi (fun f => range (cut f + 1)),
    (∏ f ∈ K.tris, (EPRL.faceAmp γ (Lightlike.PR.extS K.tris c f) : ℂ)) *
      (∏ _t ∈ K.tets, (EPRL.edgeAmp : ℂ)) *
      ∑ i ∈ Fintype.piFinset (B (Lightlike.PR.extS K.tris c)),
        ∏ s : K.simps, vertexIB γ K (Lightlike.PR.extS K.tris c) (ψ (Lightlike.PR.extS K.tris c)) i s

/-- The transition matrix vanishes at a sorted label with no intertwiner. -/
lemma nodeT_incTet_eq_zero (K : Complex4 V) (col : Finset V → ℕ) (p : K.simps × Fin 5) {z : ℕ}
    (hz : ¬(Tri (tetLeg K col (incTet K p) 0) (tetLeg K col (incTet K p) 1) z ∧
      Tri z (tetLeg K col (incTet K p) 2) (tetLeg K col (incTet K p) 3))) (x : ℕ) :
    nodeT (complexJ K col p.1) p.2 z x = 0 := by
  unfold nodeT
  refine sum_eq_zero fun m _ => ?_
  have h0 : nodeI (complexJ K col p.1) p.2 z m = 0 := by
    by_contra h
    unfold nodeI at h
    have hs := fourRecoupling_support h
    have hl : ∀ k : Fin 4, complexJ K col p.1 p.2 (p.2.succAbove k) = tetLeg K col (incTet K p) k :=
      fun k => complexJ_succAbove K col p.1 p.2 k
    rw [hl 0, hl 1, hl 2, hl 3] at hs
    exact hz ⟨hs.1, hs.2.1⟩
  rw [h0, zero_mul, zero_mul]

/-- **The kernel of a tetrahedron does not depend on the basis**: for two incidences `p₁, p₂` of `t`,
`Σ_k nodeTB(p₁; k, x₁) nodeTB(p₂; k, x₂) = Σ_z nodeT(p₁; z, x₁) nodeT(p₂; z, x₂)`. -/
theorem sum_nodeTB_mul (K : Complex4 V) (col : Finset V → ℕ) (B : K.tets → Finset ℕ)
    (ψ : K.tets → ℕ → (Fin 4 → ℤ) → ℝ) (hψ : SpansInv K col B ψ) {t : K.tets} {p₁ p₂ : K.simps × Fin 5}
    (h₁ : incTet K p₁ = t) (h₂ : incTet K p₂ = t) (x₁ x₂ : ℕ) :
    ∑ k ∈ B t, nodeTB K col ψ p₁ k x₁ * nodeTB K col ψ p₂ k x₂ =
      ∑ z ∈ tetBoxI K col t, nodeT (complexJ K col p₁.1) p₁.2 z x₁ * nodeT (complexJ K col p₂.1) p₂.2 z x₂ := by
  subst h₁
  set N₁ := fun z => nodeT (complexJ K col p₁.1) p₁.2 z x₁
  set N₂ := fun z => nodeT (complexJ K col p₂.1) p₂.2 z x₂
  set C := fun k z => ∑ μ ∈ tetBox4 K col (incTet K p₁), ψ (incTet K p₁) k μ * tetIota K col (incTet K p₁) z μ
  have hB₁ : ∀ k, nodeTB K col ψ p₁ k x₁ = ∑ z ∈ tetBoxI K col (incTet K p₁), C k z * N₁ z := fun k => rfl
  have hB₂ : ∀ k, nodeTB K col ψ p₂ k x₂ = ∑ z ∈ tetBoxI K col (incTet K p₁), C k z * N₂ z := by
    intro k; unfold nodeTB; rw [h₂]
  -- Parseval: Σ_k C k z C k z' = ⟨ι_z, ι_z'⟩
  have hgram : ∀ z z', ∑ k ∈ B (incTet K p₁), C k z * C k z' =
      ∑ μ ∈ tetBox4 K col (incTet K p₁), tetIota K col (incTet K p₁) z μ * tetIota K col (incTet K p₁) z' μ := by
    intro z z'
    exact sum_inner_mul_inner_of_span _ _ (ψ (incTet K p₁)) _ _
      (hψ _ _ (isInv_fourJT _ _ _ _ z))
  have hι : ∀ z z', ∑ μ ∈ tetBox4 K col (incTet K p₁),
      tetIota K col (incTet K p₁) z μ * tetIota K col (incTet K p₁) z' μ =
        if z = z' ∧ Tri (tetLeg K col (incTet K p₁) 0) (tetLeg K col (incTet K p₁) 1) z ∧
          Tri z (tetLeg K col (incTet K p₁) 2) (tetLeg K col (incTet K p₁) 3) then 1 else 0 :=
    fun z z' => sum_box4_fourJT _ _ _ _ z z'
  calc ∑ k ∈ B (incTet K p₁), nodeTB K col ψ p₁ k x₁ * nodeTB K col ψ p₂ k x₂
      = ∑ k ∈ B (incTet K p₁), ∑ z ∈ tetBoxI K col (incTet K p₁), ∑ z' ∈ tetBoxI K col (incTet K p₁),
          (C k z * C k z') * (N₁ z * N₂ z') := by
        refine sum_congr rfl fun k _ => ?_
        rw [hB₁, hB₂, sum_mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = ∑ z ∈ tetBoxI K col (incTet K p₁), ∑ z' ∈ tetBoxI K col (incTet K p₁),
          (∑ k ∈ B (incTet K p₁), C k z * C k z') * (N₁ z * N₂ z') := by
        rw [sum_comm]
        refine sum_congr rfl fun z _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun z' _ => by rw [sum_mul]
    _ = ∑ z ∈ tetBoxI K col (incTet K p₁), ∑ z' ∈ tetBoxI K col (incTet K p₁),
          (if z = z' ∧ Tri (tetLeg K col (incTet K p₁) 0) (tetLeg K col (incTet K p₁) 1) z ∧
            Tri z (tetLeg K col (incTet K p₁) 2) (tetLeg K col (incTet K p₁) 3) then (1 : ℝ) else 0) *
            (N₁ z * N₂ z') := by
        simp only [hgram, hι]
    _ = ∑ z ∈ tetBoxI K col (incTet K p₁), N₁ z * N₂ z := by
        refine sum_congr rfl fun z hz => ?_
        rw [sum_eq_single z (fun z' _ hne => by rw [if_neg (fun h => hne h.1.symm), zero_mul])
          (fun h => absurd hz h)]
        by_cases ha : Tri (tetLeg K col (incTet K p₁) 0) (tetLeg K col (incTet K p₁) 1) z ∧
            Tri z (tetLeg K col (incTet K p₁) 2) (tetLeg K col (incTet K p₁) 3)
        · rw [if_pos ⟨rfl, ha⟩, one_mul]
        · rw [if_neg (fun h => ha h.2), zero_mul]
          simp only [N₁, nodeT_incTet_eq_zero K col p₁ ha x₁, zero_mul]

/-- **The label sum of the vertices does not depend on the basis**, for one colouring of a closed complex. -/
theorem sum_prod_vertexIB_eq (γ : ℝ) (K : Complex4 V) (hK : K.IsClosed4) (col : Finset V → ℕ) (B : K.tets → Finset ℕ)
    (ψ : K.tets → ℕ → (Fin 4 → ℤ) → ℝ) (hψ : SpansInv K col B ψ) :
    ∑ i ∈ Fintype.piFinset B, ∏ s : K.simps, vertexIB γ K col ψ i s =
      ∑ i ∈ Fintype.piFinset (tetBoxI K col), ∏ s : K.simps, vertexI γ K col i s := by
  unfold vertexIB vertexI
  refine sum_prod_vertex_eq (S := K.simps) (T := K.tets) (incTet K) (fun s => posBox (complexJ K col s))
    (fun s x => simpEL γ (edgeSpins (complexJ K col s)) x) B (tetBoxI K col)
    (nodeTB K col ψ) (fun p z x => nodeT (complexJ K col p.1) p.2 z x) ?_
  intro t y
  have h2 : (univ.filter (fun p : K.simps × Fin 5 => incTet K p = t)).card = 2 := by
    have h := fiberOf_card K hK t
    unfold fiberOf at h
    convert h
  obtain ⟨p₁, p₂, hne, hf⟩ := Finset.card_eq_two.1 h2
  have hm₁ : p₁ ∈ univ.filter (fun p : K.simps × Fin 5 => incTet K p = t) := by
    rw [hf]; exact mem_insert_self _ _
  have hm₂ : p₂ ∈ univ.filter (fun p : K.simps × Fin 5 => incTet K p = t) := by
    rw [hf]; exact mem_insert_of_mem (mem_singleton_self _)
  have hp₁ : incTet K p₁ = t := (mem_filter.1 hm₁).2
  have hp₂ : incTet K p₂ = t := (mem_filter.1 hm₂).2
  simp only [hf, prod_pair hne]
  exact_mod_cast sum_nodeTB_mul K col B ψ hψ hp₁ hp₂ (y p₁) (y p₂)

/-- **Basis independence of the EPRL state sum**: for a closed complex and any families `ψ` spanning the invariants of the
tetrahedra, the state sum with the tetrahedra labelled in `ψ` is `amplitudeI`. -/
theorem amplitudeIB_eq_amplitudeI (γ : ℝ) (K : Complex4 V) (hK : K.IsClosed4) (cut : Finset V → ℕ)
    (B : (Finset V → ℕ) → K.tets → Finset ℕ) (ψ : (Finset V → ℕ) → K.tets → ℕ → (Fin 4 → ℤ) → ℝ)
    (hψ : ∀ col, SpansInv K col (B col) (ψ col)) :
    amplitudeIB γ K cut B ψ = amplitudeI γ K cut := by
  unfold amplitudeIB amplitudeI
  refine sum_congr rfl fun c _ => ?_
  rw [sum_prod_vertexIB_eq γ K hK _ (B _) (ψ _) (hψ _)]

/-- **Non-vacuity**: the family `ψ = -ι` spans the tetrahedron invariants. -/
lemma spansInv_neg_iota (K : Complex4 V) (col : Finset V → ℕ) :
    SpansInv K col (tetBoxI K col) (fun t k μ => -tetIota K col t k μ) := by
  intro t u hu μ _
  rw [eq_sum_fourJ hu μ]
  refine sum_congr rfl fun k _ => ?_
  simp only [tetIota, tetBox4, neg_mul, sum_neg_distrib, mul_neg, neg_neg]

/-- The state sum with the tetrahedra labelled by `-ι` is `amplitudeI`. -/
theorem amplitudeIB_neg_iota (γ : ℝ) (K : Complex4 V) (hK : K.IsClosed4) (cut : Finset V → ℕ) :
    amplitudeIB γ K cut (fun col => tetBoxI K col) (fun col t k μ => -tetIota K col t k μ) = amplitudeI γ K cut :=
  amplitudeIB_eq_amplitudeI γ K hK cut _ _ fun col => spansInv_neg_iota K col

end Complex

namespace Trust

/-- **Control**: the spanning hypothesis is not free. On the boundary of the 5-simplex at the low-spin cutoff, removing the
labels of one tetrahedron gives the state sum `0`, while `amplitudeI` is `5`. -/
theorem amplitudeIB_drop_tet (t₀ : Lightlike.FourD.Tests.sphere6.tets) :
    amplitudeIB 1 Lightlike.FourD.Tests.sphere6 col0
        (fun col t => if t = t₀ then ∅ else tetBoxI Lightlike.FourD.Tests.sphere6 col t)
        (fun col => tetIota Lightlike.FourD.Tests.sphere6 col) = 0 ∧
      amplitudeI 1 Lightlike.FourD.Tests.sphere6 col0 = 5 := by
  refine ⟨?_, amplitudeI_sphere6_low_spin⟩
  unfold amplitudeIB
  refine sum_eq_zero fun c _ => ?_
  rw [Fintype.piFinset_eq_empty.2 ⟨t₀, if_pos rfl⟩, sum_empty, mul_zero]

end Trust

end Lightlike.SpinFoam.EPRLStateSum
