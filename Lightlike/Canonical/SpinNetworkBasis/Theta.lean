import Lightlike.Canonical.SpinNetworkBasis.Span
import Lightlike.SpinFoam.Tetrahedron

/-!
# Trust check: the intertwiners of the theta graph

The theta graph has two vertices `0, 1` and three edges, all from `0` to `1` (`thetaSrc`, `thetaTgt`). For spins
`n = (n₀, n₁, n₂)` (doubled), the space of intertwiners at each vertex (`vertexIntSpace`, the coefficient tensors
satisfying `IsVertexInt`) has dimension `1` when the triple is admissible (`Tri`: even sum and the triangle
inequalities) and `0` otherwise (`finrank_vertexIntSpace_theta`). At the vertex `1` the intertwiners are the
invariant vectors of `⊗_e V_{n_e/2}`, a line spanned by a unit vector `u` for an admissible triple and `0` otherwise
(`avgP_three_rank_one`, from `∫ χ_{n₀} χ_{n₁} χ_{n₂} = 1` or `0`); at the vertex `0`, where the three edges leave,
they are the complex conjugates of these, since `D(g)ᴴ = D(g⁻¹)` on `SU(2)`.
-/

open Matrix

namespace Lightlike.Canonical.SpinNetworkBasis

open Lightlike Lightlike.Spin4 Lightlike.SpinFoam Lightlike.Pentagon

noncomputable section

variable {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E] (src tgt : E → V)

/-- The intertwiners at the vertex `v` for the colouring `n`, as a subspace of the coefficient tensors. -/
def vertexIntSpace (n : E → ℕ) (v : V) : Submodule ℂ (OutIdx src n v → InIdx tgt n v → ℂ) where
  carrier := {ι | IsVertexInt src tgt n v ι}
  add_mem' := by
    intro a b ha hb g k l
    simp only [Set.mem_ofPred_eq, IsVertexInt] at ha hb ⊢
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [ha g k l, hb g k l]
  zero_mem' := by
    intro g k l
    simp
  smul_mem' := by
    intro c a ha g k l
    simp only [Set.mem_ofPred_eq, IsVertexInt] at ha ⊢
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← ha g k l, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- The theta graph: two vertices, three edges from `0` to `1`. -/
abbrev thetaSrc : Fin 3 → Fin 2 := fun _ => 0

/-- The theta graph: two vertices, three edges from `0` to `1`. -/
abbrev thetaTgt : Fin 3 → Fin 2 := fun _ => 1

variable (n : Fin 3 → ℕ)

/-- The edge indices entering `1` are the indices of all edges. -/
def thetaIn : InIdx thetaTgt n 1 ≃ LIdx n where
  toFun b := fun e => b ⟨e, rfl⟩
  invFun c := fun e => c e.1
  left_inv _ := rfl
  right_inv _ := rfl

/-- The edge indices leaving `0` are the indices of all edges. -/
def thetaOut : OutIdx thetaSrc n 0 ≃ LIdx n where
  toFun a := fun e => a ⟨e, rfl⟩
  invFun c := fun e => c e.1
  left_inv _ := rfl
  right_inv _ := rfl

lemma thetaOut1_eq (a b : OutIdx thetaSrc n 1) : a = b := funext fun e => absurd e.2 (by simp)

lemma thetaIn0_eq (a b : InIdx thetaTgt n 0) : a = b := funext fun e => absurd e.2 (by simp)

lemma prod_thetaIn (F : {e : Fin 3 // thetaTgt e = 1} → ℂ) : ∏ e, F e = ∏ e : Fin 3, F ⟨e, rfl⟩ :=
  Fintype.prod_equiv (Equiv.subtypeUnivEquiv fun _ => rfl) _ _ fun _ => rfl

lemma prod_thetaOut (F : {e : Fin 3 // thetaSrc e = 0} → ℂ) : ∏ e, F e = ∏ e : Fin 3, F ⟨e, rfl⟩ :=
  Fintype.prod_equiv (Equiv.subtypeUnivEquiv fun _ => rfl) _ _ fun _ => rfl

lemma prod_empty_out1 (F : {e : Fin 3 // thetaSrc e = 1} → ℂ) : ∏ e, F e = 1 :=
  Finset.prod_eq_one fun e _ => absurd e.2 (by simp)

lemma prod_empty_in0 (F : {e : Fin 3 // thetaTgt e = 0} → ℂ) : ∏ e, F e = 1 :=
  Finset.prod_eq_one fun e _ => absurd e.2 (by simp)

/-- `D(g⁻¹) = D(g)ᴴ` on `SU(2)`. -/
lemma spinEntry_inv (m : ℕ) (g : SU2) (a b : Fin (m + 1)) :
    spinEntry m g⁻¹ a b = star (spinEntry m g b a) := by
  have h : SU2.spinMat m ((g⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) = (SU2.spinMat m (g : Matrix (Fin 2) (Fin 2) ℂ))ᴴ := by
    rw [SU2.spinMat_conjTranspose]; congr 1
  simp only [spinEntry, h, conjTranspose_apply]

/-- **At the vertex `1`, the intertwiners are the invariant vectors of `⊗_e V_{n_e/2}`.** -/
lemma mem_theta1_iff (ι : OutIdx thetaSrc n 1 → InIdx thetaTgt n 1 → ℂ) :
    ι ∈ vertexIntSpace thetaSrc thetaTgt n 1 ↔
      IsInvariantN n (fun c => ι (fun _ => 0) ((thetaIn n).symm c)) := by
  have hsum : ∀ (g : SU2) (k : OutIdx thetaSrc n 1) (l : InIdx thetaTgt n 1),
      ∑ i, ∑ j, ι i j * (∏ e : {e // thetaSrc e = 1}, spinEntry (n e) g (i e) (k e)) *
        (∏ e : {e // thetaTgt e = 1}, spinEntry (n e) g⁻¹ (l e) (j e)) =
      (rhoN n ((g⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
        fun c => ι (fun _ => 0) ((thetaIn n).symm c)) (thetaIn n l) := by
    intro g k l
    rw [Fintype.sum_eq_single (fun _ => 0) fun i hi => absurd (thetaOut1_eq n i _) hi]
    simp only [prod_empty_out1, mul_one, mulVec, dotProduct, rhoN, Matrix.of_apply]
    rw [← (thetaIn n).symm.sum_comp]
    refine Fintype.sum_congr _ _ fun j => ?_
    rw [prod_thetaIn, mul_comm]
    rfl
  constructor
  · intro h g
    funext c
    have := h g⁻¹ (fun _ => 0) ((thetaIn n).symm c)
    rw [hsum, inv_inv] at this
    simpa using this
  · intro h g k l
    rw [hsum, h, thetaOut1_eq n k (fun _ => 0)]
    rfl

/-- **At the vertex `0`, the intertwiners are the conjugates of the invariant vectors.** -/
lemma mem_theta0_iff (ι : OutIdx thetaSrc n 0 → InIdx thetaTgt n 0 → ℂ) :
    ι ∈ vertexIntSpace thetaSrc thetaTgt n 0 ↔
      IsInvariantN n (fun c => star (ι ((thetaOut n).symm c) (fun _ => 0))) := by
  have hsum : ∀ (g : SU2) (k : OutIdx thetaSrc n 0) (l : InIdx thetaTgt n 0),
      ∑ i, ∑ j, ι i j * (∏ e : {e // thetaSrc e = 0}, spinEntry (n e) g (i e) (k e)) *
        (∏ e : {e // thetaTgt e = 0}, spinEntry (n e) g⁻¹ (l e) (j e)) =
      star ((rhoN n ((g⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
        fun c => star (ι ((thetaOut n).symm c) (fun _ => 0))) (thetaOut n k)) := by
    intro g k l
    rw [Finset.sum_congr rfl fun i _ => Fintype.sum_eq_single (fun _ => 0) fun j hj =>
      absurd (thetaIn0_eq n j _) hj]
    simp only [prod_empty_in0, mul_one, mulVec, dotProduct, rhoN, Matrix.of_apply, star_sum, star_mul',
      star_star, star_prod]
    rw [← (thetaOut n).symm.sum_comp]
    refine Fintype.sum_congr _ _ fun i => ?_
    rw [prod_thetaOut, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [show SU2.spinMat (n e) ((g⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) = spinEntry (n e) g⁻¹ from rfl,
      spinEntry_inv, star_star]
    rfl
  constructor
  · intro h g
    funext c
    have := h g⁻¹ ((thetaOut n).symm c) (fun _ => 0)
    rw [hsum, inv_inv] at this
    have h2 := congrArg star this
    rw [star_star] at h2
    simpa using h2
  · intro h g k l
    rw [hsum, h, thetaIn0_eq n l (fun _ => 0)]
    simp


/-- The invariant vector of three spins: a unit vector for an admissible triple, `0` otherwise
(`avgP_three_rank_one`). -/
def thetaU : LIdx n → ℂ := (avgP_three_rank_one n).choose

lemma avgP_eq_thetaU : avgP n = vecMulVec (thetaU n) (star (thetaU n)) := (avgP_three_rank_one n).choose_spec.1

/-- Every invariant vector of three spins is a multiple of `thetaU`. -/
lemma eq_smul_thetaU {w : LIdx n → ℂ} (hw : IsInvariantN n w) : w = (star (thetaU n) ⬝ᵥ w) • thetaU n := by
  have h := avgP_mulVec_of_invariant hw
  rw [avgP_eq_thetaU, Matrix.vecMulVec_mulVec, op_smul_eq_smul] at h
  exact h.symm

lemma isInvariantN_thetaU : IsInvariantN n (thetaU n) := by
  by_cases hT : Tri (n 0) (n 1) (n 2)
  · have h1 := (avgP_three_rank_one n).choose_spec.2.1 hT
    change star (thetaU n) ⬝ᵥ thetaU n = 1 at h1
    have h : avgP n *ᵥ thetaU n = thetaU n := by
      rw [avgP_eq_thetaU, Matrix.vecMulVec_mulVec, op_smul_eq_smul]
      change (star (thetaU n) ⬝ᵥ thetaU n) • thetaU n = thetaU n
      rw [h1, one_smul]
    rw [← h]; exact isInvariantN_avgP_mulVec _
  · rw [show thetaU n = 0 from (avgP_three_rank_one n).choose_spec.2.2 hT]
    intro g; simp

lemma thetaU_ne_zero_iff : thetaU n ≠ 0 ↔ Tri (n 0) (n 1) (n 2) := by
  constructor
  · intro h; by_contra hT; exact h ((avgP_three_rank_one n).choose_spec.2.2 hT)
  · intro hT h0
    have h1 := (avgP_three_rank_one n).choose_spec.2.1 hT
    change star (thetaU n) ⬝ᵥ thetaU n = 1 at h1
    rw [h0] at h1; simp at h1

/-- The intertwiner at the vertex `1` from `thetaU`. -/
def thetaInt1 : OutIdx thetaSrc n 1 → InIdx thetaTgt n 1 → ℂ := fun _ b => thetaU n (thetaIn n b)

/-- The intertwiner at the vertex `0`: the conjugate of `thetaU`. -/
def thetaInt0 : OutIdx thetaSrc n 0 → InIdx thetaTgt n 0 → ℂ := fun a _ => star (thetaU n (thetaOut n a))

lemma vertexIntSpace_theta1 : vertexIntSpace thetaSrc thetaTgt n 1 = ℂ ∙ thetaInt1 n := by
  ext ι
  rw [mem_theta1_iff, Submodule.mem_span_singleton]
  constructor
  · intro h
    refine ⟨star (thetaU n) ⬝ᵥ fun c => ι (fun _ => 0) ((thetaIn n).symm c), ?_⟩
    funext a b
    have hb := congrFun (eq_smul_thetaU n h) (thetaIn n b)
    simp only [Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul] at hb
    rw [thetaOut1_eq n a (fun _ => 0)]
    simp only [Pi.smul_apply, smul_eq_mul, thetaInt1]
    exact hb.symm
  · rintro ⟨c, rfl⟩
    have : (fun x => (c • thetaInt1 n) (fun _ => 0) ((thetaIn n).symm x)) = c • thetaU n := by
      funext x; simp [thetaInt1]
    rw [this]
    intro g
    rw [mulVec_smul, isInvariantN_thetaU n g]

lemma vertexIntSpace_theta0 : vertexIntSpace thetaSrc thetaTgt n 0 = ℂ ∙ thetaInt0 n := by
  ext ι
  rw [mem_theta0_iff, Submodule.mem_span_singleton]
  constructor
  · intro h
    refine ⟨star (star (thetaU n) ⬝ᵥ fun c => star (ι ((thetaOut n).symm c) (fun _ => 0))), ?_⟩
    funext a b
    have ha := congrFun (eq_smul_thetaU n h) (thetaOut n a)
    simp only [Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul] at ha
    rw [thetaIn0_eq n b (fun _ => 0)]
    simp only [Pi.smul_apply, smul_eq_mul, thetaInt0]
    have := congrArg star ha
    rw [star_star, star_mul'] at this
    exact this.symm
  · rintro ⟨c, rfl⟩
    have : (fun x => star ((c • thetaInt0 n) ((thetaOut n).symm x) (fun _ => 0))) = star c • thetaU n := by
      funext x; simp [thetaInt0]
    rw [this]
    intro g
    rw [mulVec_smul, isInvariantN_thetaU n g]

/-- **The intertwiners of the theta graph**: at each vertex the space of intertwiners for the spins
`(n₀, n₁, n₂)` (doubled) has dimension `1` if the triple is admissible and `0` otherwise. -/
theorem finrank_vertexIntSpace_theta (v : Fin 2) :
    Module.finrank ℂ (vertexIntSpace thetaSrc thetaTgt n v) = if Tri (n 0) (n 1) (n 2) then 1 else 0 := by
  have hU := thetaU_ne_zero_iff n
  fin_cases v
  · show Module.finrank ℂ (vertexIntSpace thetaSrc thetaTgt n 0) = _
    rw [vertexIntSpace_theta0]
    have h0 : thetaInt0 n = 0 ↔ thetaU n = 0 := by
      constructor
      · intro h; funext c
        have := congrFun (congrFun h ((thetaOut n).symm c)) (fun _ => 0)
        simpa [thetaInt0] using this
      · intro h; funext a b; simp [thetaInt0, h]
    by_cases hT : Tri (n 0) (n 1) (n 2)
    · rw [finrank_span_singleton (fun h => hU.2 hT (h0.1 h))]; simp [hT]
    · rw [h0.2 (not_not.1 (mt hU.1 hT)), Submodule.span_singleton_eq_bot.2 rfl, finrank_bot]; simp [hT]
  · show Module.finrank ℂ (vertexIntSpace thetaSrc thetaTgt n 1) = _
    rw [vertexIntSpace_theta1]
    have h1 : thetaInt1 n = 0 ↔ thetaU n = 0 := by
      constructor
      · intro h; funext c
        have := congrFun (congrFun h (fun _ => 0)) ((thetaIn n).symm c)
        simpa [thetaInt1] using this
      · intro h; funext a b; simp [thetaInt1, h]
    by_cases hT : Tri (n 0) (n 1) (n 2)
    · rw [finrank_span_singleton (fun h => hU.2 hT (h1.1 h))]; simp [hT]
    · rw [h1.2 (not_not.1 (mt hU.1 hT)), Submodule.span_singleton_eq_bot.2 rfl, finrank_bot]; simp [hT]

end

end Lightlike.Canonical.SpinNetworkBasis
