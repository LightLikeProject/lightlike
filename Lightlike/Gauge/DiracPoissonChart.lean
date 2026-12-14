import Lightlike.Gauge.DiracChart
import Lightlike.Gauge.DiracPoisson
import Lightlike.Gauge.GaugeFlow

/-!
# Physlib's Poisson bracket is first order, and the constraint surface's tangent cone

On the flat phase space `X × X` of Physlib (`Lightlike.Gauge.Constraints`), the partial gradients of a function `f`
that is differentiable on `X × X` are the Riesz images of the two blocks of its derivative, so the pairing of
`phaseGrad f` with a vector `v` is `df (v)`, and Physlib's Poisson bracket is `physBr f g x = Ω (df x, dg x)` for
the canonical bilinear form `Ω` on the dual of `X × X`.

* `phaseRiesz`, `pairing_phaseRiesz`, `phaseGrad_eq_phaseRiesz`, `pairing_phaseGrad_eq_fderiv`: the bridge from the
  partial gradients to the derivative on `X × X`;
* `poissonForm`, `physBr_eq_poissonForm`: the Poisson bracket is a first-order bracket `B x (df x) (dg x)`;
* `Stage.consistent_iff_of_zeroSet_eq_of_differentiable`, `zeroSet_stages_eq_of_differentiable`: the chart independence
  of `DiracChart` with the first-order hypothesis needed only for differentiable arguments;
* `zeroSet_stages_eq_physBr`: for Physlib's bracket, with no bracket hypothesis, two admissible selection rules give
  the same constraint surface at every stage;
* `tangentCone_constraintSet_eq`, `hamField_mem_tangentCone_of_firstClass`,
  `gradForm_hamField_eq_zero_of_mem_tangentCone`: for regular constraints the tangent cone of the constraint surface
  is the common kernel of the `dφ_b`; the Hamiltonian field of a first-class constraint lies in it and is
  `Ω`-orthogonal to it.
-/

open InnerProductSpace
open ClassicalMechanics

namespace Lightlike.Gauge

section Bridge

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- **The Riesz map of the phase space in the splitting `(p, q)`**: a linear form `ξ` on `X × X` goes to the pair of
the Riesz vectors of its two blocks `ξ ∘ inl` and `ξ ∘ inr`. -/
noncomputable def phaseRiesz : (X × X →L[ℝ] ℝ) →ₗ[ℝ] X × X where
  toFun ξ := ((toDual ℝ X).symm (ξ.comp (ContinuousLinearMap.inl ℝ X X)),
    (toDual ℝ X).symm (ξ.comp (ContinuousLinearMap.inr ℝ X X)))
  map_add' ξ η := by simp [ContinuousLinearMap.add_comp]
  map_smul' c ξ := by simp [ContinuousLinearMap.smul_comp]

/-- **The pairing with `phaseRiesz ξ` is `ξ`**: `⟨(Rξ)_p, v_p⟩ + ⟨(Rξ)_q, v_q⟩ = ξ (v)`. -/
theorem pairing_phaseRiesz (ξ : X × X →L[ℝ] ℝ) (v : X × X) : pairing (phaseRiesz ξ) v = ξ v := by
  simp only [pairing, phaseRiesz, LinearMap.coe_mk, AddHom.coe_mk, toDual_symm_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
  rw [← map_add]
  simp

/-- **`phaseRiesz` is injective**: the pairing recovers the linear form. -/
theorem phaseRiesz_injective : Function.Injective (phaseRiesz : (X × X →L[ℝ] ℝ) →ₗ[ℝ] X × X) := by
  intro ξ η h
  refine ContinuousLinearMap.ext fun v => ?_
  rw [← pairing_phaseRiesz ξ v, ← pairing_phaseRiesz η v, h]

omit [CompleteSpace X] in
/-- **The `p`-partial map has the derivative `df ∘ inl`** at a point where `z ↦ f z.1 z.2` is differentiable. -/
theorem hasFDerivAt_partial_fst (f : X → X → ℝ) {x : X × X}
    (hf : DifferentiableAt ℝ (fun z : X × X => f z.1 z.2) x) :
    HasFDerivAt (fun p' => f p' x.2)
      ((fderiv ℝ (fun z : X × X => f z.1 z.2) x).comp (ContinuousLinearMap.inl ℝ X X)) x.1 := by
  have h2 : HasFDerivAt (fun p' : X => (p', x.2)) (ContinuousLinearMap.inl ℝ X X) x.1 := by
    exact (hasFDerivAt_id x.1).prodMk (hasFDerivAt_const x.2 x.1)
  exact hf.hasFDerivAt.comp x.1 h2

omit [CompleteSpace X] in
/-- **The `q`-partial map has the derivative `df ∘ inr`** at a point where `z ↦ f z.1 z.2` is differentiable. -/
theorem hasFDerivAt_partial_snd (f : X → X → ℝ) {x : X × X}
    (hf : DifferentiableAt ℝ (fun z : X × X => f z.1 z.2) x) :
    HasFDerivAt (fun q' => f x.1 q')
      ((fderiv ℝ (fun z : X × X => f z.1 z.2) x).comp (ContinuousLinearMap.inr ℝ X X)) x.2 := by
  have h2 : HasFDerivAt (fun q' : X => (x.1, q')) (ContinuousLinearMap.inr ℝ X X) x.2 := by
    exact (hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id x.2)
  exact hf.hasFDerivAt.comp x.2 h2

/-- **The partial gradients are the Riesz image of the derivative**: if `z ↦ f z.1 z.2` is differentiable at `x`,
then `(∇_p f, ∇_q f) = phaseRiesz (df x)`. -/
theorem phaseGrad_eq_phaseRiesz (f : X → X → ℝ) {x : X × X}
    (hf : DifferentiableAt ℝ (fun z : X × X => f z.1 z.2) x) :
    phaseGrad f x.1 x.2 = phaseRiesz (fderiv ℝ (fun z : X × X => f z.1 z.2) x) := by
  refine Prod.ext ?_ ?_
  · show gradient (fun p' => f p' x.2) x.1 = _
    rw [gradient, (hasFDerivAt_partial_fst f hf).fderiv]
    rfl
  · show gradient (fun q' => f x.1 q') x.2 = _
    rw [gradient, (hasFDerivAt_partial_snd f hf).fderiv]
    rfl

/-- **The pairing with the partial gradients is the derivative on `X × X`** (LL-0350): if `z ↦ f z.1 z.2` is
differentiable at `x`, then `⟨∇_p f, v_p⟩ + ⟨∇_q f, v_q⟩ = df x (v)`. -/
theorem pairing_phaseGrad_eq_fderiv (f : X → X → ℝ) {x : X × X}
    (hf : DifferentiableAt ℝ (fun z : X × X => f z.1 z.2) x) (v : X × X) :
    pairing (phaseGrad f x.1 x.2) v = fderiv ℝ (fun z : X × X => f z.1 z.2) x v := by
  rw [phaseGrad_eq_phaseRiesz f hf, pairing_phaseRiesz]

/-- **The canonical bilinear form on the dual of `X × X`**: `Ω` of the Riesz images,
`poissonForm ξ η = ⟨(Rξ)_q, (Rη)_p⟩ - ⟨(Rξ)_p, (Rη)_q⟩`. -/
noncomputable def poissonForm : (X × X →L[ℝ] ℝ) →ₗ[ℝ] (X × X →L[ℝ] ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.compl₁₂ gradForm phaseRiesz phaseRiesz

/-- **The Poisson bracket is a first-order bracket**: for functions on `X × X` differentiable at `x`,
`{f, g}(x) = Ω (df x, dg x)` (the bracket of `DiracPoisson.physBr`). -/
theorem physBr_eq_poissonForm (f g : X × X → ℝ) {x : X × X} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : physBr f g x = poissonForm (fderiv ℝ f x) (fderiv ℝ g x) := by
  have hf' : phaseGrad (fun p q => f (p, q)) x.1 x.2 = phaseRiesz (fderiv ℝ f x) :=
    phaseGrad_eq_phaseRiesz (fun p q => f (p, q)) hf
  have hg' : phaseGrad (fun p q => g (p, q)) x.1 x.2 = phaseRiesz (fderiv ℝ g x) :=
    phaseGrad_eq_phaseRiesz (fun p q => g (p, q)) hg
  show poissonBracket (fun p q => f (p, q)) (fun p q => g (p, q)) x.1 x.2 = _
  rw [poissonBracket_eq_gradForm, hf', hg']
  rfl

/-- **The first-order form in the shape of `DiracChart`**: the form `poissonForm`, independent of the point, as a
map `E → (E →L[ℝ] ℝ) →ₗ[ℝ] ((E →L[ℝ] ℝ) → ℝ)` linear in the first slot. -/
noncomputable def poissonFormFun (_ : X × X) : (X × X →L[ℝ] ℝ) →ₗ[ℝ] (X × X →L[ℝ] ℝ) → ℝ where
  toFun ξ := fun η => poissonForm ξ η
  map_add' ξ ξ' := by ext η; simp
  map_smul' c ξ := by ext η; simp

/-- **`physBr` is `B x (df x) (dg x)` for the canonical `B`**, in the shape of the hypothesis of
`DiracChart.zeroSet_stages_eq`, required only for functions differentiable at `x`. -/
theorem physBr_eq_poissonFormFun (f g : X × X → ℝ) (x : X × X) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : physBr f g x = poissonFormFun x (fderiv ℝ f x) (fderiv ℝ g x) :=
  physBr_eq_poissonForm f g hf hg

end Bridge

section Chart

variable {E : Type*} {M : ℕ} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Consistency depends only on the conormal space, for a bracket first order on differentiable functions**: as
`Stage.consistent_iff_of_zeroSet_eq`, but `br f g x = B x (df x) (dg x)` is required only for `f`, `g` differentiable
at `x`, and the Hamiltonian and the primary constraints are differentiable. -/
theorem Stage.consistent_iff_of_zeroSet_eq_of_differentiable (br : (E → ℝ) → (E → ℝ) → E → ℝ)
    (φ : Fin M → E → ℝ) (H : E → ℝ) (B : E → (E →L[ℝ] ℝ) →ₗ[ℝ] (E →L[ℝ] ℝ) → ℝ)
    (hB : ∀ f g x, DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
      br f g x = B x (fderiv ℝ f x) (fderiv ℝ g x))
    (hH : Differentiable ℝ H) (hφ : ∀ a, Differentiable ℝ (φ a))
    (S S' : Stage E) (hZ : zeroSet S.Φ = zeroSet S'.Φ) {x : E} (hx : x ∈ zeroSet S.Φ)
    (hS : ∀ i, HasStrictFDerivAt (S.Φ i) (fderiv ℝ (S.Φ i) x) x)
    (hS' : ∀ j, HasStrictFDerivAt (S'.Φ j) (fderiv ℝ (S'.Φ j) x) x)
    (hind : LinearIndependent ℝ fun i => fderiv ℝ (S.Φ i) x)
    (hind' : LinearIndependent ℝ fun j => fderiv ℝ (S'.Φ j) x) :
    S.Consistent br φ H x ↔ S'.Consistent br φ H x := by
  have hx' : x ∈ zeroSet S'.Φ := hZ ▸ hx
  have hker : ∀ v, (∀ i, fderiv ℝ (S.Φ i) x v = 0) ↔ ∀ j, fderiv ℝ (S'.Φ j) x v = 0 := fun v => by
    rw [← mem_tangentCone_zeroSet_iff hS hind hx v, ← mem_tangentCone_zeroSet_iff hS' hind' hx' v]
    show v ∈ tangentConeAt ℝ (zeroSet S.Φ) x ↔ v ∈ tangentConeAt ℝ (zeroSet S'.Φ) x
    rw [hZ]
  have hSd : ∀ i, DifferentiableAt ℝ (S.Φ i) x := fun i => (hS i).hasFDerivAt.differentiableAt
  have hSd' : ∀ j, DifferentiableAt ℝ (S'.Φ j) x := fun j => (hS' j).hasFDerivAt.differentiableAt
  let L : (Fin M → ℝ) → (E →L[ℝ] ℝ) →ₗ[ℝ] ℝ := fun u =>
    (LinearMap.proj (fderiv ℝ H x)).comp (B x) + ∑ a, u a • (LinearMap.proj (fderiv ℝ (φ a) x)).comp (B x)
  have hL : ∀ (T : Stage E), (∀ i, DifferentiableAt ℝ (T.Φ i) x) → ∀ (u : Fin M → ℝ) (i : Fin T.n),
      br (T.Φ i) H x + ∑ a, br (T.Φ i) (φ a) x * u a = L u (fderiv ℝ (T.Φ i) x) := fun T hT u i => by
    have e1 : br (T.Φ i) H x = B x (fderiv ℝ (T.Φ i) x) (fderiv ℝ H x) := hB _ _ x (hT i) (hH x)
    have e2 : ∀ a, br (T.Φ i) (φ a) x = B x (fderiv ℝ (T.Φ i) x) (fderiv ℝ (φ a) x) := fun a =>
      hB _ _ x (hT i) (hφ a x)
    simp only [L, e1, e2, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, smul_eq_mul, mul_comm]
  have htransfer : ∀ (T T' : Stage E), (∀ i, DifferentiableAt ℝ (T.Φ i) x) →
      (∀ j, DifferentiableAt ℝ (T'.Φ j) x) →
      (∀ v, (∀ i, fderiv ℝ (T.Φ i) x v = 0) → ∀ j, fderiv ℝ (T'.Φ j) x v = 0) →
        T.Consistent br φ H x → T'.Consistent br φ H x := fun T T' hT hT' hk ⟨u, hu⟩ => by
    refine ⟨u, fun j => ?_⟩
    obtain ⟨c, hc⟩ := exists_coeff_of_ker (ξ := fun i => fderiv ℝ (T.Φ i) x) fun v hv => hk v hv j
    rw [hL T' hT', hc, map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul, ← hL T hT, hu i, smul_zero]
  exact ⟨htransfer S S' hSd hSd' fun v hv => (hker v).mp hv,
    htransfer S' S hSd' hSd fun v hv => (hker v).mpr hv⟩

/-- **The constraint surfaces do not depend on the charts, for a bracket first order on differentiable functions**: as
`zeroSet_stages_eq`, with `br f g x = B x (df x) (dg x)` required only for `f`, `g` differentiable at `x`, and the
Hamiltonian and the primary constraints differentiable. -/
theorem zeroSet_stages_eq_of_differentiable (br : (E → ℝ) → (E → ℝ) → E → ℝ) (φ : Fin M → E → ℝ)
    (H : E → ℝ)
    (B : E → (E →L[ℝ] ℝ) →ₗ[ℝ] (E →L[ℝ] ℝ) → ℝ)
    (hB : ∀ f g x, DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
      br f g x = B x (fderiv ℝ f x) (fderiv ℝ g x))
    (hH : Differentiable ℝ H) (hφ : ∀ a, Differentiable ℝ (φ a))
    (sel sel' : ∀ S : Stage E, Sel S M) (S₀ : Stage E)
    (hreg : ∀ k, IsRegularStage (stages br φ H sel S₀ k).Φ)
    (hreg' : ∀ k, IsRegularStage (stages br φ H sel' S₀ k).Φ)
    (hdiff : ∀ k, ∀ x ∈ zeroSet (stages br φ H sel S₀ k).Φ, ∀ i,
      HasStrictFDerivAt ((stages br φ H sel S₀ k).Φ i) (fderiv ℝ ((stages br φ H sel S₀ k).Φ i) x) x)
    (hdiff' : ∀ k, ∀ x ∈ zeroSet (stages br φ H sel' S₀ k).Φ, ∀ i,
      HasStrictFDerivAt ((stages br φ H sel' S₀ k).Φ i) (fderiv ℝ ((stages br φ H sel' S₀ k).Φ i) x) x)
    (hadm : ∀ k, ∀ x ∈ zeroSet (stages br φ H sel S₀ k).Φ,
      (sel (stages br φ H sel S₀ k)).Admissible br φ x)
    (hadm' : ∀ k, ∀ x ∈ zeroSet (stages br φ H sel' S₀ k).Φ,
      (sel' (stages br φ H sel' S₀ k)).Admissible br φ x) :
    ∀ k, zeroSet (stages br φ H sel S₀ k).Φ = zeroSet (stages br φ H sel' S₀ k).Φ := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    show zeroSet (appendStage (stages br φ H sel S₀ k).Φ
        ((stages br φ H sel S₀ k).chiFun br φ H (sel (stages br φ H sel S₀ k)))) =
      zeroSet (appendStage (stages br φ H sel' S₀ k).Φ
        ((stages br φ H sel' S₀ k).chiFun br φ H (sel' (stages br φ H sel' S₀ k))))
    rw [zeroSet_appendStage, zeroSet_appendStage]
    ext x
    simp only [Set.mem_inter_iff]
    constructor
    · rintro ⟨hx, hχ⟩
      have hx' : x ∈ zeroSet (stages br φ H sel' S₀ k).Φ := ih ▸ hx
      refine ⟨hx', ?_⟩
      have hc := ((stages br φ H sel S₀ k).chiFun_zero_iff br φ H (hadm k x hx)).mp hχ
      have hc' := ((stages br φ H sel S₀ k).consistent_iff_of_zeroSet_eq_of_differentiable br φ H B hB hH hφ _ ih
        hx (hdiff k x hx) (hdiff' k x hx') (hreg k x hx) (hreg' k x hx')).mp hc
      exact ((stages br φ H sel' S₀ k).chiFun_zero_iff br φ H (hadm' k x hx')).mpr hc'
    · rintro ⟨hx', hχ⟩
      have hx : x ∈ zeroSet (stages br φ H sel S₀ k).Φ := ih.symm ▸ hx'
      refine ⟨hx, ?_⟩
      have hc' := ((stages br φ H sel' S₀ k).chiFun_zero_iff br φ H (hadm' k x hx')).mp hχ
      have hc := ((stages br φ H sel S₀ k).consistent_iff_of_zeroSet_eq_of_differentiable br φ H B hB hH hφ _ ih
        hx (hdiff k x hx) (hdiff' k x hx') (hreg k x hx) (hreg' k x hx')).mpr hc'
      exact ((stages br φ H sel S₀ k).chiFun_zero_iff br φ H (hadm k x hx)).mpr hc

end Chart

section PhysBr

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  {M : ℕ}

/-- **The constraint surfaces of the Dirac algorithm for Physlib's Poisson bracket do not depend on the charts**
(LL-0350): for `br = physBr` on `X × X`, with no hypothesis on the bracket (it is first order,
`physBr_eq_poissonForm`), a differentiable Hamiltonian and differentiable primary constraints, regular and strictly
differentiable stages and selection rules admissible on them, every stage of the algorithm has the same zero set. -/
theorem zeroSet_stages_eq_physBr (φ : Fin M → X × X → ℝ) (H : X × X → ℝ) (hH : Differentiable ℝ H)
    (hφ : ∀ a, Differentiable ℝ (φ a)) (sel sel' : ∀ S : Stage (X × X), Sel S M) (S₀ : Stage (X × X))
    (hreg : ∀ k, IsRegularStage (stages physBr φ H sel S₀ k).Φ)
    (hreg' : ∀ k, IsRegularStage (stages physBr φ H sel' S₀ k).Φ)
    (hdiff : ∀ k, ∀ x ∈ zeroSet (stages physBr φ H sel S₀ k).Φ, ∀ i,
      HasStrictFDerivAt ((stages physBr φ H sel S₀ k).Φ i) (fderiv ℝ ((stages physBr φ H sel S₀ k).Φ i) x) x)
    (hdiff' : ∀ k, ∀ x ∈ zeroSet (stages physBr φ H sel' S₀ k).Φ, ∀ i,
      HasStrictFDerivAt ((stages physBr φ H sel' S₀ k).Φ i)
        (fderiv ℝ ((stages physBr φ H sel' S₀ k).Φ i) x) x)
    (hadm : ∀ k, ∀ x ∈ zeroSet (stages physBr φ H sel S₀ k).Φ,
      (sel (stages physBr φ H sel S₀ k)).Admissible physBr φ x)
    (hadm' : ∀ k, ∀ x ∈ zeroSet (stages physBr φ H sel' S₀ k).Φ,
      (sel' (stages physBr φ H sel' S₀ k)).Admissible physBr φ x) :
    ∀ k, zeroSet (stages physBr φ H sel S₀ k).Φ = zeroSet (stages physBr φ H sel' S₀ k).Φ :=
  zeroSet_stages_eq_of_differentiable physBr φ H poissonFormFun
    (fun f g x hf hg => physBr_eq_poissonFormFun f g x hf hg) hH hφ sel sel' S₀ hreg hreg' hdiff hdiff' hadm hadm'

end PhysBr

section TangentCone

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] {m : ℕ}

/-- **The phase gradients of strictly differentiable constraints are independent iff the derivatives are**: the Riesz
map `phaseRiesz` is injective, so independence of the `phaseGrad (φ b) x` gives independence of the `d(φ_b) x`. -/
theorem linearIndependent_fderiv_of_phaseGrad (φ : Fin m → X → X → ℝ) {x : X × X}
    (hd : ∀ b, DifferentiableAt ℝ (fun z : X × X => φ b z.1 z.2) x)
    (hind : LinearIndependent ℝ fun b => phaseGrad (φ b) x.1 x.2) :
    LinearIndependent ℝ fun b => fderiv ℝ (fun z : X × X => φ b z.1 z.2) x := by
  refine LinearIndependent.of_comp (phaseRiesz : (X × X →L[ℝ] ℝ) →ₗ[ℝ] X × X) ?_
  convert hind using 1
  funext b
  exact (phaseGrad_eq_phaseRiesz (φ b) (hd b)).symm

/-- **The tangent cone of the constraint surface** (LL-0354): at a point `x` of the surface of constraints that are
strictly differentiable with independent phase gradients, the tangent cone is the common kernel of the `dφ_b`,
`{v | ∀ b, ⟨∇_p φ_b, v_p⟩ + ⟨∇_q φ_b, v_q⟩ = 0}`. -/
theorem tangentCone_constraintSet_eq (φ : Fin m → X → X → ℝ) {x : X × X} (hx : x ∈ constraintSet φ)
    (hS : ∀ b, HasStrictFDerivAt (fun z : X × X => φ b z.1 z.2) (fderiv ℝ (fun z : X × X => φ b z.1 z.2) x) x)
    (hind : LinearIndependent ℝ fun b => phaseGrad (φ b) x.1 x.2) :
    tangentConeAt ℝ (constraintSet φ) x = {v | ∀ b, pairing (phaseGrad (φ b) x.1 x.2) v = 0} := by
  have hd : ∀ b, DifferentiableAt ℝ (fun z : X × X => φ b z.1 z.2) x := fun b =>
    (hS b).hasFDerivAt.differentiableAt
  ext v
  have h := mem_tangentCone_zeroSet_iff (Φ := fun b (z : X × X) => φ b z.1 z.2) hS
    (linearIndependent_fderiv_of_phaseGrad φ hd hind) hx v
  rw [show constraintSet φ = {y : X × X | ∀ b, φ b y.1 y.2 = 0} from rfl, h]
  simp only [Set.mem_ofPred_eq, pairing_phaseGrad_eq_fderiv _ (hd _)]

/-- **The tangent cone of the constraint surface of regular constraints**: `IsRegularConstraints` (smooth, with
independent phase gradients on the surface) gives the strict differentiability and independence needed in
`tangentCone_constraintSet_eq`. -/
theorem tangentCone_constraintSet_eq_of_isRegular (φ : Fin m → X → X → ℝ) (hreg : IsRegularConstraints φ)
    {x : X × X} (hx : x ∈ constraintSet φ) :
    tangentConeAt ℝ (constraintSet φ) x = {v | ∀ b, pairing (phaseGrad (φ b) x.1 x.2) v = 0} :=
  tangentCone_constraintSet_eq φ hx
    (fun b => ((hreg.1 b).contDiffAt.hasStrictFDerivAt (by simp))) (hreg.2 x hx)

/-- **The Hamiltonian field of a first-class constraint is tangent to the constraint surface** (LL-0354): for
constraints that are first class and regular at a point `x` of the surface, `X_{φ_a}(x)` lies in the tangent cone of
the surface at `x`. -/
theorem hamField_mem_tangentCone_of_firstClass (φ : Fin m → X → X → ℝ) (hfc : IsFirstClass φ)
    {x : X × X} (hx : x ∈ constraintSet φ)
    (hS : ∀ b, HasStrictFDerivAt (fun z : X × X => φ b z.1 z.2) (fderiv ℝ (fun z : X × X => φ b z.1 z.2) x) x)
    (hind : LinearIndependent ℝ fun b => phaseGrad (φ b) x.1 x.2) (a : Fin m) :
    hamField (φ a) x.1 x.2 ∈ tangentConeAt ℝ (constraintSet φ) x := by
  rw [tangentCone_constraintSet_eq φ hx hS hind]
  exact fun b => pairing_hamField_eq_zero_of_firstClass φ hfc hx a b

/-- **The Hamiltonian field of a constraint is `Ω`-orthogonal to the tangent cone of the surface** (LL-0354): for
constraints regular at `x` on the surface, `Ω (X_{φ_a}(x), v) = 0` for every `v` in the tangent cone at `x`. -/
theorem gradForm_hamField_eq_zero_of_mem_tangentCone (φ : Fin m → X → X → ℝ) {x : X × X}
    (hx : x ∈ constraintSet φ)
    (hS : ∀ b, HasStrictFDerivAt (fun z : X × X => φ b z.1 z.2) (fderiv ℝ (fun z : X × X => φ b z.1 z.2) x) x)
    (hind : LinearIndependent ℝ fun b => phaseGrad (φ b) x.1 x.2) {v : X × X}
    (hv : v ∈ tangentConeAt ℝ (constraintSet φ) x) (a : Fin m) :
    gradForm (hamField (φ a) x.1 x.2) v = 0 := by
  rw [tangentCone_constraintSet_eq φ hx hS hind] at hv
  exact gradForm_hamField_eq_zero φ x.1 x.2 v hv a

end TangentCone

end Lightlike.Gauge
