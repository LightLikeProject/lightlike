import Lightlike.OperatorAlgebras.StoneVN
import Lightlike.OperatorAlgebras.WeylAlgebra

/-!
# The Stone-von Neumann theorem for an arbitrary finite-dimensional symplectic space

`StoneVN.lean` proves the Stone-von Neumann theorem (Dereziński, Theorem 4, p. 12) for the symplectic space
`(h, Im⟪·,·⟫)` of a finite-dimensional complex inner product space `h`. Here it is extended to an arbitrary
finite-dimensional real symplectic space `(V, ω)`.

* `exists_linearEquiv_symp` (linear Darboux theorem): a finite-dimensional real symplectic space `(V, ω)` is
  isomorphic to `(ℂ^d, Im⟪·,·⟫)`, i.e. there is a real linear isomorphism `T : V ≃ ℂ^d` with
  `ω x y = Im⟪T x, T y⟫`.
* `SympCCRRep ω K`: a regular representation of the Weyl relations of `(V, ω)` on `K`, and its transport
  `SympCCRRep.toCCRRep` along such a `T` to a representation of the Weyl relations of `ℂ^d`.
* `stone_von_neumann_symplectic`: every regular representation of the Weyl relations of `(V, ω)` is a Hilbert sum
  of closed invariant subspaces, on each of which it is unitarily equivalent to the Fock representation
  (composed with `T`); `stone_von_neumann_symplectic_of_equiv` is the same for any fixed `T`.
* `stone_von_neumann_irreducible_symplectic` (and `_of_equiv` for a fixed `T`): an irreducible one on a nonzero space
  is unitarily equivalent to the Fock representation; `SympCCRRep.unitarilyEquivalent_of_isIrreducible`: any two
  such are unitarily equivalent (Dereziński, Corollary 1).
* `SympCCRRep.isIrreducible_iff_finrank_vnRange`: on a nonzero space it is irreducible iff the multiplicity space
  (the range of the Gaussian projection) is one-dimensional.
-/

universe u uK

namespace Lightlike.OperatorAlgebras

open Module
open scoped InnerProductSpace ComplexConjugate

section Darboux

/-- The standard symplectic form `∑ᵢ Im(conj xᵢ · yᵢ)` on `ℂ^d`, viewed as a real vector space. -/
noncomputable def stdSymp {d : ℕ} (x y : Fin d → ℂ) : ℝ := ∑ i, (conj (x i) * y i).im

/-- `ℂ^d` has real dimension `2d`. -/
lemma finrank_fin_complex (d : ℕ) : finrank ℝ (Fin d → ℂ) = 2 * d := by
  rw [Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex, mul_comm]

/-- **Linear Darboux theorem, on `ℂ^d` as a plain function space**: by induction on the dimension, splitting off a
hyperbolic plane `span {e, f}` with `ω e f = 1` and its `ω`-orthogonal complement. -/
theorem exists_linearEquiv_stdSymp_aux (n : ℕ) :
    ∀ (V : Type u) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V], finrank ℝ V = n →
      ∀ ω : LinearMap.BilinForm ℝ V, IsSymplecticForm ω →
        ∃ (d : ℕ) (T : V ≃ₗ[ℝ] (Fin d → ℂ)), ∀ x y, ω x y = stdSymp (T x) (T y) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ hn ω hω
  rcases subsingleton_or_nontrivial V with hV | hV
  · refine ⟨0, LinearEquiv.ofFinrankEq _ _ ?_, fun x y => ?_⟩
    · rw [Module.finrank_zero_of_subsingleton, finrank_fin_complex]
    · rw [Subsingleton.elim x 0]; simp [stdSymp]
  obtain ⟨e, he⟩ := exists_ne (0 : V)
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ω e ψ ≠ 0 := by
    by_contra hc
    push Not at hc
    exact he (hω.nondeg e hc)
  set f : V := (ω e ψ)⁻¹ • ψ with hf_def
  have hef : ω e f = 1 := by simp [f, hψ]
  have hfe : ω f e = -1 := by rw [hω.antisymm, hef]
  have hee := hω.self_eq_zero e
  have hff := hω.self_eq_zero f
  -- the `ω`-orthogonal complement of the hyperbolic plane
  let L : V →ₗ[ℝ] ℝ × ℝ := (ω e).prod (ω f)
  let U : Submodule ℝ V := LinearMap.ker L
  have hmemU : ∀ v, v ∈ U ↔ ω e v = 0 ∧ ω f v = 0 := fun v => by
    simp [U, L]
  have hLsurj : LinearMap.range L = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨a, b⟩
    refine ⟨-b • e + a • f, ?_⟩
    simp [L, hee, hff, hef, hfe]
  have hU : finrank ℝ U + 2 = n := by
    have := LinearMap.finrank_range_add_finrank_ker L
    rw [hLsurj, finrank_top, Module.finrank_prod, Module.finrank_self] at this
    have hk : finrank ℝ (LinearMap.ker L) = finrank ℝ U := rfl
    omega
  let ωU : LinearMap.BilinForm ℝ U := ω.compl₁₂ U.subtype U.subtype
  have hωU : IsSymplecticForm ωU := by
    refine ⟨fun φ ψ => hω.antisymm _ _, fun φ hφ => ?_⟩
    have hφU := (hmemU φ).1 φ.2
    have hz : ∀ v, ω φ v = 0 := fun v => by
      have hpv : v + ω f v • e - ω e v • f ∈ U := by
        rw [hmemU]
        constructor
        · simp [hee, hef]
        · simp [hff, hfe]
      have h1 := hφ ⟨_, hpv⟩
      simp only [ωU, LinearMap.compl₁₂_apply, Submodule.coe_subtype, map_add, map_sub, map_smul,
        smul_eq_mul] at h1
      rw [hω.antisymm φ e, hω.antisymm φ f, hφU.1, hφU.2] at h1
      simpa using h1
    exact Subtype.ext (hω.nondeg _ hz)
  obtain ⟨d, TU, hTU⟩ := ih (finrank ℝ U) (by omega) U rfl ωU hωU
  -- the projection onto the complement, `v ↦ v + ω(f, v) e - ω(e, v) f`
  let p : V →ₗ[ℝ] U := LinearMap.codRestrict U
    (LinearMap.id + (ω f).smulRight e - (ω e).smulRight f) (fun v => by
      rw [hmemU]
      constructor
      · simp [hee, hef]
      · simp [hff, hfe])
  have hp : ∀ v, (p v : V) = v + ω f v • e - ω e v • f := fun v => rfl
  -- the first coordinate `-ω(f, v) + i ω(e, v)`
  let zL : V →ₗ[ℝ] ℂ := (-(ω f)).smulRight (1 : ℂ) + (ω e).smulRight Complex.I
  have hzL : ∀ v, zL v = ((-ω f v : ℝ) : ℂ) + (ω e v : ℂ) * Complex.I := fun v => by
    simp [zL, Complex.real_smul]
  let TL : V →ₗ[ℝ] (Fin (d + 1) → ℂ) := LinearMap.pi fun i =>
    Fin.cases (motive := fun _ => V →ₗ[ℝ] ℂ) zL (fun j => (LinearMap.proj j).comp (TU.toLinearMap.comp p)) i
  have hTL0 : ∀ v, TL v 0 = zL v := fun v => rfl
  have hTLs : ∀ v (j : Fin d), TL v j.succ = TU (p v) j := fun v j => rfl
  have hinj : Function.Injective TL := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h0 := congrFun hv 0
    rw [hTL0, hzL] at h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp at hre him
    have hpv : p v = 0 := by
      apply TU.injective
      ext j
      have := congrFun hv j.succ
      rw [hTLs] at this
      simpa using this
    have := hp v
    rw [hpv, hre, him] at this
    simpa using this.symm
  have hdim : finrank ℝ V = finrank ℝ (Fin (d + 1) → ℂ) := by
    rw [finrank_fin_complex, hn, ← hU, TU.finrank_eq, finrank_fin_complex]
    ring
  let T := LinearMap.linearEquivOfInjective TL hinj hdim
  have hT : ∀ v, T v = TL v := fun v => rfl
  refine ⟨d + 1, T, fun x y => ?_⟩
  rw [hT, hT, stdSymp, Fin.sum_univ_succ, hTL0, hTL0]
  simp only [hTLs]
  rw [← stdSymp, ← hTU]
  simp only [ωU, LinearMap.compl₁₂_apply, Submodule.coe_subtype, hp, hzL]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul]
  rw [hω.antisymm x e, hω.antisymm x f, hee, hff, hef, hfe]
  simp [Complex.mul_im]

/-- **Linear Darboux theorem**: a finite-dimensional real symplectic space `(V, ω)` is isomorphic to
`(ℂ^d, Im⟪·,·⟫)`: there is a real linear isomorphism `T : V ≃ ℂ^d` with `ω x y = Im⟪T x, T y⟫`. -/
theorem exists_linearEquiv_symp {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {ω : LinearMap.BilinForm ℝ V} (hω : IsSymplecticForm ω) :
    ∃ (d : ℕ) (T : V ≃ₗ[ℝ] EuclideanSpace ℂ (Fin d)), ∀ x y, ω x y = symp _ (T x) (T y) := by
  obtain ⟨d, T, hT⟩ := exists_linearEquiv_stdSymp_aux _ V rfl ω hω
  refine ⟨d, T.trans (WithLp.linearEquiv 2 ℝ (Fin d → ℂ)).symm, fun x y => ?_⟩
  rw [hT, symp, PiLp.inner_apply, Complex.im_sum, stdSymp]
  simp only [RCLike.inner_apply']
  rfl

end Darboux

section Rep

variable {V : Type u} [AddCommGroup V] [Module ℝ V] {ω : LinearMap.BilinForm ℝ V}
variable {K : Type uK} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

variable (ω K) in
/-- **A regular representation of the Weyl relations** of a real symplectic space `(V, ω)` on a Hilbert space `K`:
unitaries `W v` with `W 0 = 1`, `W v ∘ W w = exp(-i ω(v, w) / 2) • W (v + w)`, and `t ↦ W (t • v) ψ` continuous. -/
structure SympCCRRep where
  /-- The Weyl unitary of a vector `v`. -/
  W : V → (K ≃ₗᵢ[ℂ] K)
  /-- `W 0 = 1`. -/
  W_zero : W 0 = LinearIsometryEquiv.refl ℂ K
  /-- The Weyl relation. -/
  weyl : ∀ v w ψ, W v (W w ψ) = Complex.exp (-(Complex.I * (ω v w / 2 : ℝ))) • W (v + w) ψ
  /-- Strong continuity along every real line. -/
  continuous_line : ∀ (v : V) (ψ : K), Continuous fun t : ℝ => W (t • v) ψ

/-- **Irreducibility**: the only closed subspaces invariant under all `W v` are `0` and `K`. -/
def SympCCRRep.IsIrreducible (R : SympCCRRep ω K) : Prop :=
  ∀ M : Submodule ℂ K, IsClosed (M : Set K) → (∀ v, ∀ w ∈ M, R.W v w ∈ M) → M = ⊥ ∨ M = ⊤

variable {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]

/-- **Transport** of a representation of the Weyl relations of `(V, ω)` along a symplectic isomorphism
`T : (V, ω) ≃ (h, Im⟪·,·⟫)`: the representation `f ↦ W (T⁻¹ f)` of the Weyl relations of `h`. -/
noncomputable def SympCCRRep.toCCRRep (R : SympCCRRep ω K) (T : V ≃ₗ[ℝ] h)
    (hT : ∀ x y, ω x y = symp h (T x) (T y)) : CCRRep h K where
  W f := R.W (T.symm f)
  W_zero := by simpa using R.W_zero
  weyl f g ψ := by
    rw [R.weyl, hT, T.apply_symm_apply, T.apply_symm_apply, map_add]
  continuous_line f ψ := by
    have : ∀ t : ℝ, T.symm ((t : ℂ) • f) = t • T.symm f := fun t => by
      rw [← map_smul, Complex.coe_smul]
    simpa only [this] using R.continuous_line (T.symm f) ψ

/-- The transported representation at `T v` is the original one at `v`. -/
lemma SympCCRRep.toCCRRep_W (R : SympCCRRep ω K) (T : V ≃ₗ[ℝ] h) (hT : ∀ x y, ω x y = symp h (T x) (T y))
    (v : V) : (R.toCCRRep T hT).W (T v) = R.W v := by
  simp [SympCCRRep.toCCRRep]

/-- A subspace is invariant under the transported representation iff it is invariant under the original one. -/
lemma SympCCRRep.invariant_iff (R : SympCCRRep ω K) (T : V ≃ₗ[ℝ] h) (hT : ∀ x y, ω x y = symp h (T x) (T y))
    (M : Submodule ℂ K) : (∀ f, ∀ w ∈ M, (R.toCCRRep T hT).W f w ∈ M) ↔ ∀ v, ∀ w ∈ M, R.W v w ∈ M := by
  constructor
  · intro hM v w hw
    simpa [R.toCCRRep_W] using hM (T v) w hw
  · intro hM f w hw
    exact hM (T.symm f) w hw

/-- The transported representation is irreducible iff the original one is. -/
lemma SympCCRRep.isIrreducible_toCCRRep_iff (R : SympCCRRep ω K) (T : V ≃ₗ[ℝ] h)
    (hT : ∀ x y, ω x y = symp h (T x) (T y)) : (R.toCCRRep T hT).IsIrreducible ↔ R.IsIrreducible := by
  simp only [CCRRep.IsIrreducible, SympCCRRep.IsIrreducible, R.invariant_iff T hT]

end Rep

section StoneVonNeumann

variable {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {ω : LinearMap.BilinForm ℝ V}
variable {K : Type uK} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [FiniteDimensional ℝ V] in
/-- **The Stone-von Neumann theorem for a fixed identification** (Dereziński, Theorem 4, p. 12: "Suppose that we fix an
identification of `Y` with `X^# ⊕ X`"): for a regular representation `W` of the Weyl relations of a real symplectic
space `(V, ω)` on a Hilbert space `K` and any symplectic isomorphism `T : (V, ω) ≃ (ℂ^d, Im⟪·,·⟫)`, there is a Hilbert
sum decomposition of `K` into closed `W`-invariant subspaces `M i`, on each of which `W` is unitarily equivalent to the
Fock representation `v ↦ fockW (T v)`. -/
theorem stone_von_neumann_symplectic_of_equiv (R : SympCCRRep ω K) {d : ℕ}
    (T : V ≃ₗ[ℝ] EuclideanSpace ℂ (Fin d)) (hT : ∀ x y, ω x y = symp _ (T x) (T y)) :
    ∃ (ι : Type uK) (M : ι → Submodule ℂ K),
      (∀ i, IsClosed (M i : Set K) ∧ ∀ v, ∀ w ∈ M i, R.W v w ∈ M i) ∧
      IsHilbertSum ℂ (fun i => M i) (fun i => (M i).subtypeₗᵢ) ∧
      ∀ i, ∃ U : M i ≃ₗᵢ[ℂ] FockSpace (EuclideanSpace ℂ (Fin d)),
        ∀ v φ, ((U.symm (fockW (T v) φ) : M i) : K) = R.W v (U.symm φ) := by
  set R' := R.toCCRRep T hT
  obtain ⟨ι, g, -, hsum, hS⟩ := stone_von_neumann R'
  refine ⟨ι, fun i => orbitSpan R' (g i), fun i => ⟨isClosed_orbitSpan R' (g i),
    (R.invariant_iff T hT _).1 (orbitSpan_invariant R' (g i))⟩, hsum, fun i => ?_⟩
  obtain ⟨S, hS⟩ := hS i
  have : CompleteSpace (orbitSpan R' (g i)) := (isClosed_orbitSpan R' (g i)).completeSpace_coe
  refine ⟨fockUnitary S (fockRepOf _), fun v φ => ?_⟩
  set U := fockUnitary S (fockRepOf (EuclideanSpace ℂ (Fin d)))
  have hU := (fockUnitary_spec S (fockRepOf (EuclideanSpace ℂ (Fin d)))).2 (T v) (U.symm φ)
  rw [LinearIsometryEquiv.apply_symm_apply] at hU
  have : U.symm (fockW (T v) φ) = S.W (T v) (U.symm φ) := by
    rw [LinearIsometryEquiv.symm_apply_eq]
    exact hU.symm
  rw [this, hS]
  show R'.W (T v) _ = _
  rw [R.toCCRRep_W]

/-- **The Stone-von Neumann theorem for a finite-dimensional symplectic space** (Dereziński, Theorem 4, p. 12;
Faulhuber, Theorems 7.32 and 7.35): for a regular representation `W` of the Weyl relations of a finite-dimensional real
symplectic space `(V, ω)` on a Hilbert space `K` there are a symplectic isomorphism `T : (V, ω) ≃ (ℂ^d, Im⟪·,·⟫)` and
a Hilbert sum decomposition of `K` into closed `W`-invariant subspaces `M i`, on each of which `W` is unitarily
equivalent to the Fock representation `v ↦ fockW (T v)`. -/
theorem stone_von_neumann_symplectic (hω : IsSymplecticForm ω) (R : SympCCRRep ω K) :
    ∃ (d : ℕ) (T : V ≃ₗ[ℝ] EuclideanSpace ℂ (Fin d)), (∀ x y, ω x y = symp _ (T x) (T y)) ∧
      ∃ (ι : Type uK) (M : ι → Submodule ℂ K),
        (∀ i, IsClosed (M i : Set K) ∧ ∀ v, ∀ w ∈ M i, R.W v w ∈ M i) ∧
        IsHilbertSum ℂ (fun i => M i) (fun i => (M i).subtypeₗᵢ) ∧
        ∀ i, ∃ U : M i ≃ₗᵢ[ℂ] FockSpace (EuclideanSpace ℂ (Fin d)),
          ∀ v φ, ((U.symm (fockW (T v) φ) : M i) : K) = R.W v (U.symm φ) := by
  obtain ⟨d, T, hT⟩ := exists_linearEquiv_symp hω
  exact ⟨d, T, hT, stone_von_neumann_symplectic_of_equiv R T hT⟩

omit [FiniteDimensional ℝ V] in
/-- **An irreducible regular representation is unitarily equivalent to the Fock representation, for a fixed
identification** (Dereziński, Corollary 1, p. 12): for an irreducible regular representation `W` of the Weyl relations
of `(V, ω)` on a nonzero Hilbert space `K` and any symplectic isomorphism `T : (V, ω) ≃ (ℂ^d, Im⟪·,·⟫)` there is a
unitary `U : K ≃ F(ℂ^d)` with `U ∘ W v = fockW (T v) ∘ U`. -/
theorem stone_von_neumann_irreducible_symplectic_of_equiv [Nontrivial K] (R : SympCCRRep ω K)
    (hR : R.IsIrreducible) {d : ℕ} (T : V ≃ₗ[ℝ] EuclideanSpace ℂ (Fin d))
    (hT : ∀ x y, ω x y = symp _ (T x) (T y)) :
    ∃ U : K ≃ₗᵢ[ℂ] FockSpace (EuclideanSpace ℂ (Fin d)), ∀ v ψ, U (R.W v ψ) = fockW (T v) (U ψ) := by
  obtain ⟨U, hU⟩ := stone_von_neumann_irreducible (R.toCCRRep T hT) ((R.isIrreducible_toCCRRep_iff T hT).2 hR)
  refine ⟨U, fun v ψ => ?_⟩
  rw [← hU, R.toCCRRep_W]

/-- **An irreducible regular representation of the Weyl relations of a finite-dimensional symplectic space on a nonzero
Hilbert space is unitarily equivalent to the Fock representation** (Dereziński, Corollary 1, p. 12; Faulhuber,
Theorem 7.32): for a symplectic isomorphism `T : (V, ω) ≃ (ℂ^d, Im⟪·,·⟫)` there is a unitary `U : K ≃ F(ℂ^d)` with
`U ∘ W v = fockW (T v) ∘ U`. -/
theorem stone_von_neumann_irreducible_symplectic [Nontrivial K] (hω : IsSymplecticForm ω) (R : SympCCRRep ω K)
    (hR : R.IsIrreducible) :
    ∃ (d : ℕ) (T : V ≃ₗ[ℝ] EuclideanSpace ℂ (Fin d)), (∀ x y, ω x y = symp _ (T x) (T y)) ∧
      ∃ U : K ≃ₗᵢ[ℂ] FockSpace (EuclideanSpace ℂ (Fin d)), ∀ v ψ, U (R.W v ψ) = fockW (T v) (U ψ) := by
  obtain ⟨d, T, hT⟩ := exists_linearEquiv_symp hω
  exact ⟨d, T, hT, stone_von_neumann_irreducible_symplectic_of_equiv R hR T hT⟩

/-- **Any two irreducible regular representations of the Weyl relations of a finite-dimensional symplectic space on
nonzero Hilbert spaces are unitarily equivalent** (Dereziński, Corollary 1, p. 12). -/
theorem SympCCRRep.unitarilyEquivalent_of_isIrreducible {K₂ : Type uK} [NormedAddCommGroup K₂]
    [InnerProductSpace ℂ K₂] [CompleteSpace K₂] [Nontrivial K] [Nontrivial K₂] (hω : IsSymplecticForm ω)
    (R₁ : SympCCRRep ω K) (R₂ : SympCCRRep ω K₂) (h₁ : R₁.IsIrreducible) (h₂ : R₂.IsIrreducible) :
    ∃ U : K ≃ₗᵢ[ℂ] K₂, ∀ v ψ, U (R₁.W v ψ) = R₂.W v (U ψ) := by
  obtain ⟨d, T, hT⟩ := exists_linearEquiv_symp hω
  obtain ⟨U₁, hU₁⟩ := stone_von_neumann_irreducible_symplectic_of_equiv R₁ h₁ T hT
  obtain ⟨U₂, hU₂⟩ := stone_von_neumann_irreducible_symplectic_of_equiv R₂ h₂ T hT
  refine ⟨U₁.trans U₂.symm, fun v ψ => ?_⟩
  simp only [LinearIsometryEquiv.trans_apply, hU₁, LinearIsometryEquiv.symm_apply_eq, hU₂,
    LinearIsometryEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ V] in
/-- **Dereziński, Theorem 4, p. 12, for a finite-dimensional symplectic space: the representation is irreducible iff
the multiplicity space is one-dimensional**: for any symplectic isomorphism `T : (V, ω) ≃ (ℂ^d, Im⟪·,·⟫)`, the
multiplicity space is the range of the Gaussian projection of the transported representation. Stated for `K ≠ 0`
(for `K = 0` the printed claim fails, see `Errata`). -/
theorem SympCCRRep.isIrreducible_iff_finrank_vnRange [Nontrivial K] (R : SympCCRRep ω K) {d : ℕ}
    (T : V ≃ₗ[ℝ] EuclideanSpace ℂ (Fin d)) (hT : ∀ x y, ω x y = symp _ (T x) (T y)) :
    R.IsIrreducible ↔ finrank ℂ (vnRange (R.toCCRRep T hT)) = 1 := by
  rw [← R.isIrreducible_toCCRRep_iff T hT, Lightlike.OperatorAlgebras.isIrreducible_iff_finrank_vnRange]

end StoneVonNeumann

end Lightlike.OperatorAlgebras
