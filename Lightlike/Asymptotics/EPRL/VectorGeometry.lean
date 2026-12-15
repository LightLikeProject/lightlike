import Lightlike.Asymptotics.EPRL.EprlHighDecay
import Lightlike.Asymptotics.EPRL.GluingSolutions
import Lightlike.Asymptotics.EPRL.EPRLFormula

/-!
# Vector geometries: the coherent EPRL integral with one solution class

Case 2 of Theorem 1 of Barrett, Dowdall, Fairbairn, Gomes and Hellmann (arXiv:0902.1170, eq. (21) and
(69)) for `0 < γ < 1`, under a named hypothesis.

* `IsVectorGeometry`: the source's definition (section 4). `IsVectorGeometry.exists_solution`: a
  vector geometry solves the orientation equations (45), through the lift of `SO(3)` to `SU(2)`
  (`exists_su2_bloch_rot`); `IsVectorGeometry.closure`: its boundary data close.
* `SolvesOrientation`: the equations (45) in the frame of the coherent amplitude, derived from the
  gluing condition (`norm_cohAmp_eq_one_iff_orientation`).
* `OneSolutionClass`: the conclusion of the source's Lemma 4, type 2 (one solution class of (45) up
  to `U_a ↦ ε_a Y U_a`). The source derives it for a vector geometry that is not a non-degenerate
  4-geometry from its Theorem 2 (bivector geometry), Theorem 3 (reconstruction) and the rigidity of
  simplices with congruent faces; none of these is formalized here, so it enters as a hypothesis.
* `coh15j_oneClass`: stationary phase for one class (the sixteen sign points of `asymptotics_finite_max`).
* `eprlCoh_vectorGeometry`: `|f4| = (2π/λ)^12 N + O(λ^{−13})`.
-/

open Matrix Finset Quaternion
namespace Lightlike.Asymptotics.EPRL
open Lightlike.Spin4 Lightlike.SU2 Lightlike.Oscillatory
open scoped ContDiff

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace

/-- The rotation `h ∈ SO(3)`, written in `vec3` coordinates `(k, j, i)`, extended by `1` on the real
axis, as a `4 × 4` matrix in the basis `1, i, j, k`. -/
def so3Block (h : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, h 2 2, h 2 1, h 2 0; 0, h 1 2, h 1 1, h 1 0; 0, h 0 2, h 0 1, h 0 0]

lemma so3Block_mem (h : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    so3Block (h : Matrix (Fin 3) (Fin 3) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  obtain ⟨hU, hdet⟩ := Matrix.mem_specialUnitaryGroup_iff.mp h.2
  have hT : (h : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * h = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hU
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have e : ∀ i j, ((h : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * h) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j :=
    fun i j => by rw [hT]
  simp only [mul_apply, transpose_apply, Fin.sum_univ_three, one_apply] at e
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [so3Block, mul_apply, Fin.sum_univ_four, one_apply] <;>
      first
        | (have h1 := e 0 0; simp at h1; linarith)
        | (have h1 := e 1 1; simp at h1; linarith)
        | (have h1 := e 2 2; simp at h1; linarith)
        | (have h1 := e 0 1; simp at h1; linarith)
        | (have h1 := e 0 2; simp at h1; linarith)
        | (have h1 := e 1 2; simp at h1; linarith)
  · rw [Matrix.det_fin_three] at hdet
    simp [so3Block, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    linarith


lemma rotI_re (r : ℍ) : (rotI r).re = 0 := by
  rw [rotI, mul_quatI_mul_star]

/-- **Every rotation of `ℝ³` lifts to `SU(2)`** on normals: for `h ∈ SO(3)` there is `U ∈ SU(2)` with
`ν(U g) = h ν(g)` for every `g ∈ SU(2)` (`ν` the Bloch vector). Through the double cover
`Spin(4) → SO(4)` (`toSO4_surjective`) applied to `h` extended by `1` on the real axis. -/
theorem exists_su2_bloch_rot (h : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ U : SU2, ∀ g : SU2, bloch ((U * g : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      (h : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ bloch (g : Matrix (Fin 2) (Fin 2) ℂ) := by
  set M : SO4Mat := ⟨so3Block h, so3Block_mem h⟩
  set f := SO4MatEquiv.symm M
  obtain ⟨G, hG⟩ := toSO4_surjective f
  have hM : LinearMap.toMatrix basisH basisH (f : ℍ ≃ₗᵢ[ℝ] ℍ).toLinearEquiv.toLinearMap =
      so3Block (h : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [← SO4MatEquiv_apply, MulEquiv.apply_symm_apply]
  have hf : ∀ x, basisH.equivFun ((f : ℍ ≃ₗᵢ[ℝ] ℍ) x) =
      so3Block (h : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ basisH.equivFun x := fun x => by
    rw [← hM]; exact equivFun_apply_eq_mulVec _ x
  set p : ℍ := (quatEquiv.symm G.1 : ℍ)
  set q : ℍ := (quatEquiv.symm G.2 : ℍ)
  have hx : ∀ x, (f : ℍ ≃ₗᵢ[ℝ] ℍ) x = p * x * star q := fun x => by rw [← hG]; rfl
  -- `f 1 = 1`, so `q = p`
  have h1 : (f : ℍ ≃ₗᵢ[ℝ] ℍ) 1 = 1 := by
    apply basisH.equivFun.injective
    rw [hf, basisH_equivFun]
    ext i; fin_cases i <;> simp [so3Block, mulVec, dotProduct, Fin.sum_univ_four]
  have hpq : q = p := by
    have e1 : p * star q = 1 := by rw [← mul_one p, ← hx]; simpa using h1
    have hq : star q * q = 1 := Unitary.star_mul_self_of_mem (quatEquiv.symm G.2).2
    calc q = (p * star q) * q := by rw [e1, one_mul]
      _ = p := by rw [mul_assoc, hq, mul_one]
  refine ⟨G.1, fun g => ?_⟩
  set r : ℍ := (quatEquiv.symm g : ℍ)
  have hG1 : ((G.1 : SU2) : Matrix (Fin 2) (Fin 2) ℂ) = toMat p := by
    rw [← coe_quatEquiv, MulEquiv.apply_symm_apply]
  have hg : ((g : SU2) : Matrix (Fin 2) (Fin 2) ℂ) = toMat r := by
    rw [← coe_quatEquiv, MulEquiv.apply_symm_apply]
  rw [Submonoid.coe_mul, hG1, hg, ← map_mul, bloch_toMat, bloch_toMat, rotI_mul]
  have key := hf (rotI r)
  rw [hx, hpq, basisH_equivFun, basisH_equivFun, rotI_re] at key
  ext i
  have k1 := congrFun key 1
  have k2 := congrFun key 2
  have k3 := congrFun key 3
  simp [so3Block, mulVec, dotProduct, Fin.sum_univ_four] at k1 k2 k3
  fin_cases i <;> simp [vec3, mulVec, dotProduct, Fin.sum_univ_three] <;> linarith


/-- **The orientation equations (45)** of Barrett, Dowdall, Fairbairn, Gomes and Hellmann,
`U_a n_ab = −U_b n_ba`, in the frame of the coherent amplitude: the normal `n_ab` of the edge `e = ab`
at its source node is the Bloch vector of `g e 0`, and `n_ba` at its target node that of `g e 1`
(`prop` pairs `J g_ab e₀` with `g_ba e₀`). -/
def SolvesOrientation (g : Fin 10 → Fin 2 → SU2) (U : Fin 5 → SU2) : Prop :=
  ∀ e, bloch ((U (edgeSrc e) * g e 0 : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
    -bloch ((U (edgeTgt e) * g e 1 : SU2) : Matrix (Fin 2) (Fin 2) ℂ)

/-- The gluing condition of the coherent amplitude at the edge `e` is the orientation equation (45)
at `e` (derived from `frameSrc = X_a g_ab ε`, `frameTgt = X_b g_ba` and `ν(A ε) = −ν(A)`). -/
lemma glued_iff_orientation (g : Fin 10 → Fin 2 → SU2) (X : Fin 5 → SU2) (e : Fin 10) :
    bloch (frameSrc (fun e s => (g e s).2) X e : Matrix (Fin 2) (Fin 2) ℂ) =
        bloch (frameTgt (fun e s => (g e s).2) X e : Matrix (Fin 2) (Fin 2) ℂ) ↔
      bloch ((X (edgeSrc e) * g e 0 : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
        -bloch ((X (edgeTgt e) * g e 1 : SU2) : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hs : frameSrc (g := fun e s => (g e s : Matrix (Fin 2) (Fin 2) ℂ)) (fun e s => (g e s).2) X e =
      X (edgeSrc e) * g e 0 * epsSU2 := rfl
  have ht : frameTgt (g := fun e s => (g e s : Matrix (Fin 2) (Fin 2) ℂ)) (fun e s => (g e s).2) X e =
      X (edgeTgt e) * g e 1 := rfl
  rw [hs, ht, bloch_mul_epsSU2, neg_eq_iff_eq_neg]

/-- **`|F_n(X)| = 1` exactly when `X` solves the orientation equations (45)** on the edges with
nonzero spin. -/
theorem norm_cohAmp_eq_one_iff_orientation (n : Fin 10 → ℕ) (g : Fin 10 → Fin 2 → SU2) (X : Fin 5 → SU2) :
    ‖cohAmp n (fun e s => (g e s : Matrix (Fin 2) (Fin 2) ℂ)) (fun a => (X a : Matrix (Fin 2) (Fin 2) ℂ))‖ = 1 ↔
      ∀ e, n e ≠ 0 → bloch ((X (edgeSrc e) * g e 0 : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
        -bloch ((X (edgeTgt e) * g e 1 : SU2) : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [norm_cohAmp_eq_one_iff n (fun e s => (g e s).2) X]
  exact forall_congr' fun e => imp_congr_right fun _ => glued_iff_orientation g X e

/-- **A vector geometry** (Barrett, Dowdall, Fairbairn, Gomes and Hellmann, section 4): unit vectors
`v_ab ∈ ℝ³`, one per triangle, with `v_ba = −v_ab` (here `v e` at the source node of `e` and `−v e`
at its target), closure `Σ_{b ≠ a} k_ab v_ab = 0` at every node, and rotations `h_a ∈ SO(3)` with
`n_ab = h_a v_ab` (`n_ab` the Bloch vector of `g e 0` at the source node, of `g e 1` at the target). -/
def IsVectorGeometry (k : Fin 10 → ℕ) (g : Fin 10 → Fin 2 → SU2) : Prop :=
  ∃ v : Fin 10 → Fin 3 → ℝ, (∀ e, v e ⬝ᵥ v e = 1) ∧
    (∀ a : Fin 5, ∑ e, (if edgeSrc e = a then (k e : ℝ) • v e
      else if edgeTgt e = a then -((k e : ℝ) • v e) else 0) = 0) ∧
    ∃ h : Fin 5 → Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ e,
      bloch ((g e 0 : SU2) : Matrix (Fin 2) (Fin 2) ℂ) = (h (edgeSrc e) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v e ∧
      bloch ((g e 1 : SU2) : Matrix (Fin 2) (Fin 2) ℂ) = (h (edgeTgt e) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (-v e)

/-- **A vector geometry solves the orientation equations (45)**: with `U_a` lifting `h_a⁻¹`,
`U_a n_ab = v_ab = −v_ba = −U_b n_ba`. -/
theorem IsVectorGeometry.exists_solution {k : Fin 10 → ℕ} {g : Fin 10 → Fin 2 → SU2}
    (hv : IsVectorGeometry k g) : ∃ U : Fin 5 → SU2, SolvesOrientation g U := by
  obtain ⟨v, -, -, h, hh⟩ := hv
  choose U hU using fun a => exists_su2_bloch_rot (h a)⁻¹
  have hinv : ∀ a (w : Fin 3 → ℝ), ((h a)⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) *ᵥ
      ((h a : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ w) = w := fun a w => by
    rw [mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one, one_mulVec]
  refine ⟨U, fun e => ?_⟩
  rw [hU, hU, (hh e).1, (hh e).2, hinv, hinv, neg_neg]

/-- With a vector geometry, `|F_n| = 1` at some point, for every `n`. -/
theorem IsVectorGeometry.exists_norm_cohAmp_eq_one {k : Fin 10 → ℕ} {g : Fin 10 → Fin 2 → SU2}
    (hv : IsVectorGeometry k g) (n : Fin 10 → ℕ) :
    ∃ X : Fin 5 → SU2, ‖cohAmp n (fun e s => (g e s : Matrix (Fin 2) (Fin 2) ℂ))
      (fun a => (X a : Matrix (Fin 2) (Fin 2) ℂ))‖ = 1 := by
  obtain ⟨U, hU⟩ := hv.exists_solution
  exact ⟨U, (norm_cohAmp_eq_one_iff_orientation n g U).mpr fun e _ => hU e⟩


/-- The orientation equations are invariant under a common left rotation. -/
lemma SolvesOrientation.mul_left {g : Fin 10 → Fin 2 → SU2} {U : Fin 5 → SU2} (hU : SolvesOrientation g U)
    (Y : SU2) : SolvesOrientation g fun a => Y * U a := by
  intro e
  have h1 : bloch ((U (edgeSrc e) * g e 0 : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      bloch ((U (edgeTgt e) * g e 1 * epsSU2 : SU2) : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [bloch_mul_epsSU2]; exact hU e
  have h2 := bloch_mul_left_eq Y h1
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, bloch_mul_epsSU2] at h2
  simp only [mul_assoc] at h2 ⊢
  exact h2

/-- A vector geometry has a solution of (45) in the gauge `U₄ = 1`. -/
theorem IsVectorGeometry.exists_solution_gauge {k : Fin 10 → ℕ} {g : Fin 10 → Fin 2 → SU2}
    (hv : IsVectorGeometry k g) : ∃ U : Fin 5 → SU2, SolvesOrientation g U ∧ U 4 = 1 := by
  obtain ⟨U, hU⟩ := hv.exists_solution
  exact ⟨_, hU.mul_left (U 4)⁻¹, inv_mul_cancel _⟩

/-- **Closure of the boundary data of a vector geometry**: `Σ_b k_ab n_ab = 0` at every node, since
`n_ab = h_a v_ab` and the `v_ab` close. -/
theorem IsVectorGeometry.closure {k : Fin 10 → ℕ} {g : Fin 10 → Fin 2 → SU2}
    (hv : IsVectorGeometry k g) (a : Fin 5) :
    ∑ e, (k e : ℝ) • nodeNormal (fun e s => (g e s : Matrix (Fin 2) (Fin 2) ℂ)) a e = 0 := by
  obtain ⟨v, -, hcl, h, hh⟩ := hv
  have he : ∀ e, (k e : ℝ) • nodeNormal (fun e s => (g e s : Matrix (Fin 2) (Fin 2) ℂ)) a e =
      (h a : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (if edgeSrc e = a then (k e : ℝ) • v e
        else if edgeTgt e = a then -((k e : ℝ) • v e) else 0) := fun e => by
    unfold nodeNormal
    by_cases hs : edgeSrc e = a
    · simp only [hs, ite_true]
      rw [(hh e).1, hs, mulVec_smul]
    · by_cases ht : edgeTgt e = a
      · simp only [hs, ht, ite_true, ite_false]
        rw [(hh e).2, ht, mulVec_neg, mulVec_neg, mulVec_smul, smul_neg]
      · simp only [hs, ht, ite_false, smul_zero, mulVec_zero]
  rw [Finset.sum_congr rfl fun e _ => he e, ← Matrix.mulVec_sum, hcl a, mulVec_zero]

/-- **One solution class** (Barrett, Dowdall, Fairbairn, Gomes and Hellmann, Lemma 4, type 2):
any two solutions of (45) differ by the symmetries `U_a ↦ ε_a Y U_a`, `Y ∈ SU(2)`, `ε_a = ±1`. -/
def OneSolutionClass (g : Fin 10 → Fin 2 → SU2) : Prop :=
  ∀ U U' : Fin 5 → SU2, SolvesOrientation g U → SolvesOrientation g U' →
    ∃ Y : SU2, ∀ a, (U' a : Matrix (Fin 2) (Fin 2) ℂ) = Y * U a ∨
      (U' a : Matrix (Fin 2) (Fin 2) ℂ) = -((Y : Matrix (Fin 2) (Fin 2) ℂ) * U a)

/-- The sixteen sign points of the class `c` in the gauge `X₄ = 1`. -/
noncomputable def classMax (c : Fin 5 → SU2) : Finset (Fin 4 → SU2) :=
  (Finset.univ : Finset (Fin 4 → Bool)).image (signPt c)

lemma signPt_injective (c : Fin 5 → SU2) : Function.Injective (signPt c) := by
  intro s s' h
  have hi : ∀ i : Fin 4, (if s i then -(c i.castSucc : Matrix (Fin 2) (Fin 2) ℂ)
      else c i.castSucc) = if s' i then -(c i.castSucc : Matrix (Fin 2) (Fin 2) ℂ)
      else c i.castSucc := fun i => by
    rw [← coe_signPt, ← coe_signPt, h]
  have hdet : ∀ i : Fin 5, (c i : Matrix (Fin 2) (Fin 2) ℂ) ≠ -(c i : Matrix (Fin 2) (Fin 2) ℂ) :=
    fun i hh => by
      have h0 : (c i : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
        have := congr_arg (fun M => M + (c i : Matrix (Fin 2) (Fin 2) ℂ)) hh
        simp only [neg_add_cancel] at this
        rw [← two_smul ℂ] at this
        exact (smul_eq_zero.mp this).resolve_left two_ne_zero
      have hd : (c i : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := (c i).2.2
      rw [h0] at hd
      simp at hd
  funext i
  have := hi i
  by_cases h1 : s i = true <;> by_cases h2 : s' i = true
  · simp [h1, h2]
  · exfalso; simp only [h1, h2, ite_true] at this
    exact hdet i.castSucc (neg_eq_iff_eq_neg.mp this)
  · exfalso; simp only [h1, h2, ite_true] at this
    exact hdet i.castSucc this
  · simp [h1, h2]

/-- **The maximum set for one solution class**: if every edge has a nonzero spin, `c` solves (45)
with `c₄ = 1`, and (45) has one solution class, then `|F(Y, 1)| = 1` exactly at the sixteen sign
points of `c`. -/
lemma mem_classMax_iff (n : Fin 10 → ℕ) (g : Fin 10 → Fin 2 → SU2) (hn : ∀ e, n e ≠ 0)
    (hev : ∀ a, Even (∑ k, k5Spins n a k)) (hone : OneSolutionClass g) (c : Fin 5 → SU2)
    (hc : SolvesOrientation g c) (hc4 : c 4 = 1) (Y : Fin 4 → SU2) :
    Y ∈ classMax c ↔ ‖gaugeF n (fun e s => (g e s : Matrix (Fin 2) (Fin 2) ℂ)) Y‖ = 1 := by
  classical
  have hc4' : (c 4 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by rw [hc4]; rfl
  constructor
  · intro hY
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hY
    rw [gaugeF_signPt n _ hev c hc4' s]
    exact (norm_cohAmp_eq_one_iff_orientation n g c).mpr fun e _ => hc e
  · intro hY
    set X : Fin 5 → SU2 := Fin.snoc Y 1 with hX
    have hXs : SolvesOrientation g X := fun e =>
      (norm_cohAmp_eq_one_iff_orientation n g X).mp hY e (hn e)
    obtain ⟨Y0, hY0⟩ := hone c X hc hXs
    have h4 : (X 4 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      show ((Fin.snoc Y (1 : SU2) : Fin 5 → SU2) (Fin.last 4) : Matrix (Fin 2) (Fin 2) ℂ) = 1
      rw [Fin.snoc_last]; rfl
    have hY0' : (Y0 : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨ (Y0 : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
      rcases hY0 4 with h | h <;> rw [h4, hc4', Matrix.mul_one] at h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, neg_neg])
    have hXc : ∀ a, (X a : Matrix (Fin 2) (Fin 2) ℂ) = c a ∨
        (X a : Matrix (Fin 2) (Fin 2) ℂ) = -(c a : Matrix (Fin 2) (Fin 2) ℂ) := fun a => by
      rcases hY0' with h1 | h1 <;> rcases hY0 a with h | h
      · rw [h1, Matrix.one_mul] at h; exact Or.inl h
      · rw [h1, Matrix.one_mul] at h; exact Or.inr h
      · rw [h1, neg_one_mul] at h; exact Or.inr h
      · rw [h1, neg_one_mul, neg_neg] at h; exact Or.inl h
    refine Finset.mem_image.mpr ⟨fun i => decide ((X i.castSucc : Matrix (Fin 2) (Fin 2) ℂ) =
      -(c i.castSucc : Matrix (Fin 2) (Fin 2) ℂ)), Finset.mem_univ _, funext fun i => Subtype.ext ?_⟩
    have hXi : (X i.castSucc : Matrix (Fin 2) (Fin 2) ℂ) = Y i := by rw [hX, Fin.snoc_castSucc]
    rw [coe_signPt, ← hXi]
    by_cases hd : (X i.castSucc : Matrix (Fin 2) (Fin 2) ℂ) = -(c i.castSucc : Matrix (Fin 2) (Fin 2) ℂ)
    · simp [hd]
    · simp only [hd, decide_false, Bool.false_eq_true, ite_false]
      exact ((hXc i.castSucc).resolve_right hd).symm


/-- **A solution of (45) is a critical point** when the data close for the spins `n`: the amplitude
is stationary in the exponential chart (`stationary_iff_closure`). -/
lemma critical_of_solves (n : Fin 10 → ℕ) (g : Fin 10 → Fin 2 → SU2) (c : Fin 5 → SU2)
    (hc : SolvesOrientation g c)
    (hcl : ∀ a, ∑ e, (n e : ℝ) • nodeNormal (fun e s => (g e s : Matrix (Fin 2) (Fin 2) ℂ)) a e = 0) :
    ∀ l : Fin 12, Lightlike.Oscillatory.coordDeriv (fun θ => cohAmp n
      (fun e s => (g e s : Matrix (Fin 2) (Fin 2) ℂ)) (chart (fun a => (c a : Matrix (Fin 2) (Fin 2) ℂ)) θ))
      l 0 = 0 :=
  (stationary_iff_closure n (fun e s => (g e s).2) c
    (fun e _ => (glued_iff_orientation g c e).mpr (hc e))).mpr hcl

/-- **Stationary phase for one solution class**: if every edge has a nonzero spin, the spins have
even node sums, the data close, `c` solves (45) with `c₄ = 1`, (45) has one solution class and the
Hessian at `c` is nondegenerate, then
`coh15j (λ n) g = F_n(c)^λ (2π/λ)^6 2^4 (4π)^{−8} det(−H)^{−1/2} + O(λ^{−7})`. -/
theorem coh15j_oneClass (n : Fin 10 → ℕ) (g : Fin 10 → Fin 2 → SU2) (hn : ∀ e, n e ≠ 0)
    (hev : ∀ a, Even (∑ k, k5Spins n a k))
    (hcl : ∀ a, ∑ e, (n e : ℝ) • nodeNormal (fun e s => (g e s : Matrix (Fin 2) (Fin 2) ℂ)) a e = 0)
    (hone : OneSolutionClass g) (c : Fin 5 → SU2) (hc : SolvesOrientation g c) (hc4 : c 4 = 1)
    (hnd : (-hessAmp n (fun e s => (g e s : Matrix (Fin 2) (Fin 2) ℂ))
      (fun a => (c a : Matrix (Fin 2) (Fin 2) ℂ))).det ≠ 0) :
    (fun lam : ℕ => coh15j (lam • n) (fun e s => (g e s : Matrix (Fin 2) (Fin 2) ℂ)) -
        cohAmp n (fun e s => (g e s : Matrix (Fin 2) (Fin 2) ℂ)) (fun a => (c a : Matrix (Fin 2) (Fin 2) ℂ)) ^ lam *
          ((((2 * Real.pi / lam) ^ 6 * 2 ^ 4 / (4 * Real.pi) ^ 8 : ℝ) : ℂ) *
            invSqrtDet (-hessAmp n (fun e s => (g e s : Matrix (Fin 2) (Fin 2) ℂ))
              (fun a => (c a : Matrix (Fin 2) (Fin 2) ℂ)))))
      =O[Filter.atTop] fun lam : ℕ => ((lam : ℝ) ^ 7)⁻¹ := by
  classical
  set G : BdryData := fun e s => (g e s : Matrix (Fin 2) (Fin 2) ℂ) with hG
  have hg : IsSU2Data G := fun e s => (g e s).2
  have hc4' : (c 4 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by rw [hc4]; rfl
  have hcrit := critical_of_solves n g c hc hcl
  have hfun : ∀ s, (fun q => gaugeF n G (chartMap (signPt c s) q)) =
      fun q => cohAmp n G (qchart (fun a => (c a : Matrix (Fin 2) (Fin 2) ℂ)) q) := fun s =>
    funext (gaugeF_chartMap_signPt n G hev c hc4' s)
  have hmem : ∀ p ∈ classMax c, ∃ s, p = signPt c s := fun p hp => by
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hp; exact ⟨s, rfl⟩
  have hmain := asymptotics_finite_max (gaugeF n G) (continuous_cohF4 n G)
    (fun Y => norm_cohAmp_le n hg (Fin.snoc Y 1)) (classMax c)
    (fun Y hY => (mem_classMax_iff n g hn hev hone c hc hc4 Y).mpr hY)
    (fun p hp => (mem_classMax_iff n g hn hev hone c hc hc4 p).mp hp)
    (fun p hp => by
      obtain ⟨s, rfl⟩ := hmem p hp
      rw [hfun s]; exact (contDiff_cohAmp' n G).comp (contDiff_qchart _))
    (fun p hp => by
      obtain ⟨s, rfl⟩ := hmem p hp
      rw [hfun s]; exact fderiv_eq_zero_of_coordDeriv (coordDeriv_qchart_eq_zero n G _ hcrit))
    (fun p hp => by
      obtain ⟨s, rfl⟩ := hmem p hp
      rw [neg_hess_signPt n G hev c hc4' s, Matrix.det_smul, Matrix.det_submatrix_equiv_self]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hnd)
  refine hmain.congr_left fun lam => ?_
  have hcoh : coh15j (lam • n) G = ∫ Y : Fin 4 → SU2, gaugeF n G Y ^ lam ∂(haarN (N := 4)) := by
    rw [coh15j_eq_gaugeFixed]
    congr 1
    funext Y
    exact cohF_smul n _ lam _
  have hterm : ∀ s, gaugeF n G (signPt c s) ^ lam *
      ((((2 * Real.pi / lam) ^ (((12 : ℕ) : ℝ) / 2) : ℝ) *
        invSqrtDet (-((gaugeF n G (signPt c s))⁻¹ •
          hessMat (fun q => gaugeF n G (chartMap (signPt c s) q)) 0)) *
        (haarDensity4 (reshape.symm 0) : ℂ))) =
      cohAmp n G (fun a => (c a : Matrix (Fin 2) (Fin 2) ℂ)) ^ lam *
        ((((2 * Real.pi / lam) ^ 6 * (1 / 4096) * (1 / (2 * Real.pi ^ 2)) ^ 4 : ℝ) : ℂ) *
          invSqrtDet (-hessAmp n G (fun a => (c a : Matrix (Fin 2) (Fin 2) ℂ)))) := fun s => by
    rw [neg_hess_signPt n G hev c hc4' s, gaugeF_signPt n G hev c hc4' s, haarDensity4_zero]
    have h4 : ((4 : ℂ)) = ((4 : ℝ) : ℂ) := by norm_num
    rw [h4, invSqrtDet_smul_pos _ (by norm_num : (0 : ℝ) < 4), invSqrtDet_submatrix, sq4]
    have h6 : ((12 : ℕ) : ℝ) / 2 = ((6 : ℕ) : ℝ) := by norm_num
    rw [h6, Real.rpow_natCast]
    push_cast
    ring
  have hsum : ∑ p ∈ classMax c, gaugeF n G p ^ lam *
      ((((2 * Real.pi / lam) ^ (((12 : ℕ) : ℝ) / 2) : ℝ) *
        invSqrtDet (-((gaugeF n G p)⁻¹ • hessMat (fun q => gaugeF n G (chartMap p q)) 0)) *
        (haarDensity4 (reshape.symm 0) : ℂ))) =
      cohAmp n G (fun a => (c a : Matrix (Fin 2) (Fin 2) ℂ)) ^ lam *
        ((((2 * Real.pi / lam) ^ 6 * 2 ^ 4 / (4 * Real.pi) ^ 8 : ℝ) : ℂ) *
          invSqrtDet (-hessAmp n G (fun a => (c a : Matrix (Fin 2) (Fin 2) ℂ)))) := by
    unfold classMax
    rw [Finset.sum_image (fun x _ y _ h => signPt_injective c h)]
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← const_identity ((2 * Real.pi / lam) ^ 6)]
    push_cast
    ring
  show _ = _
  rw [hcoh, hsum]


lemma inv_pow_succ_isBigO (k : ℕ) :
    (fun lam : ℕ => ((lam : ℝ) ^ (k + 1))⁻¹) =O[Filter.atTop] fun lam : ℕ => ((lam : ℝ) ^ k)⁻¹ := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with lam hlam
  have hl : (1 : ℝ) ≤ lam := by exact_mod_cast hlam
  have hk : (0 : ℝ) < (lam : ℝ) ^ k := by positivity
  rw [norm_inv, norm_inv, norm_pow, norm_pow, Real.norm_natCast, one_mul, pow_succ]
  exact inv_anti₀ hk (le_mul_of_one_le_right hk.le hl)

/-- The leading term of `coh15j_oneClass` is `O(λ^{−6})`. -/
lemma leading_isBigO (F I : ℂ) (hF : ‖F‖ = 1) :
    (fun lam : ℕ => F ^ lam * ((((2 * Real.pi / lam) ^ 6 * 2 ^ 4 / (4 * Real.pi) ^ 8 : ℝ) : ℂ) * I))
      =O[Filter.atTop] fun lam : ℕ => ((lam : ℝ) ^ 6)⁻¹ := by
  refine Asymptotics.IsBigO.of_bound ((2 * Real.pi) ^ 6 * 2 ^ 4 / (4 * Real.pi) ^ 8 * ‖I‖)
    (Filter.Eventually.of_forall fun lam => ?_)
  rw [norm_mul, norm_pow, hF, one_pow, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), norm_inv, norm_pow, Real.norm_natCast, div_pow]
  apply le_of_eq
  ring

/-- **The coherent EPRL integral for a vector geometry with one solution class** (`0 < γ < 1`): with
`n`, `m` positive multiples of the vector-geometry spins `k`, `|f4| = (2π/λ)^12 N + O(λ^{−13})`, with
`N = 2^8 (4π)^{−16} |det(−H_n)|^{−1/2} |det(−H_m)|^{−1/2}` written through `invSqrtDet`. -/
theorem eprlCoh_vectorGeometry (k n m : Fin 10 → ℕ) (g : Fin 10 → Fin 2 → SU2)
    (hv : IsVectorGeometry k g) (hk : ∀ e, k e ≠ 0) {rn rm : ℝ} (hrn : 0 < rn) (hrm : 0 < rm)
    (hnk : ∀ e, (n e : ℝ) = rn * k e) (hmk : ∀ e, (m e : ℝ) = rm * k e)
    (hevn : ∀ a, Even (∑ l, k5Spins n a l)) (hevm : ∀ a, Even (∑ l, k5Spins m a l))
    (hone : OneSolutionClass g) (c : Fin 5 → SU2) (hc : SolvesOrientation g c) (hc4 : c 4 = 1)
    (hdn : (-hessAmp n (fun e s => (g e s : Matrix (Fin 2) (Fin 2) ℂ))
      (fun a => (c a : Matrix (Fin 2) (Fin 2) ℂ))).det ≠ 0)
    (hdm : (-hessAmp m (fun e s => (g e s : Matrix (Fin 2) (Fin 2) ℂ))
      (fun a => (c a : Matrix (Fin 2) (Fin 2) ℂ))).det ≠ 0) :
    (fun lam : ℕ => ‖eprlCoh (lam • n) (lam • m) (fun e s => (g e s : Matrix (Fin 2) (Fin 2) ℂ))‖ -
        (2 * Real.pi / lam) ^ 12 * (2 ^ 8 / (4 * Real.pi) ^ 16 *
          ‖invSqrtDet (-hessAmp n (fun e s => (g e s : Matrix (Fin 2) (Fin 2) ℂ))
            (fun a => (c a : Matrix (Fin 2) (Fin 2) ℂ)))‖ *
          ‖invSqrtDet (-hessAmp m (fun e s => (g e s : Matrix (Fin 2) (Fin 2) ℂ))
            (fun a => (c a : Matrix (Fin 2) (Fin 2) ℂ)))‖))
      =O[Filter.atTop] fun lam : ℕ => ((lam : ℝ) ^ 13)⁻¹ := by
  set G : BdryData := fun e s => (g e s : Matrix (Fin 2) (Fin 2) ℂ) with hG
  set C : ℕ → ℝ := fun lam => (2 * Real.pi / lam) ^ 6 * 2 ^ 4 / (4 * Real.pi) ^ 8 with hC
  have hne : ∀ (j : Fin 10 → ℕ) (r : ℝ), 0 < r → (∀ e, (j e : ℝ) = r * k e) → ∀ e, j e ≠ 0 :=
    fun j r hr hj e h0 => by
      have := hj e; rw [h0, Nat.cast_zero] at this
      exact hk e (by exact_mod_cast (mul_eq_zero.mp this.symm).resolve_left hr.ne')
  have hcl : ∀ (j : Fin 10 → ℕ) (r : ℝ), (∀ e, (j e : ℝ) = r * k e) →
      ∀ a, ∑ e, (j e : ℝ) • nodeNormal G a e = 0 := fun j r hj a => by
    simp_rw [hj, mul_smul]
    rw [← Finset.smul_sum, hv.closure a, smul_zero]
  have hF : ∀ j : Fin 10 → ℕ, (∀ e, j e ≠ 0) →
      ‖cohAmp j G (fun a => (c a : Matrix (Fin 2) (Fin 2) ℂ))‖ = 1 := fun j hj =>
    (norm_cohAmp_eq_one_iff_orientation j g c).mpr fun e _ => hc e
  set In := invSqrtDet (-hessAmp n G (fun a => (c a : Matrix (Fin 2) (Fin 2) ℂ)))
  set Im := invSqrtDet (-hessAmp m G (fun a => (c a : Matrix (Fin 2) (Fin 2) ℂ)))
  set Fn := cohAmp n G (fun a => (c a : Matrix (Fin 2) (Fin 2) ℂ))
  set Fm := cohAmp m G (fun a => (c a : Matrix (Fin 2) (Fin 2) ℂ))
  set A : ℕ → ℂ := fun lam => Fn ^ lam * (((C lam : ℝ) : ℂ) * In)
  set B : ℕ → ℂ := fun lam => Fm ^ lam * (((C lam : ℝ) : ℂ) * Im)
  have h1 := coh15j_oneClass n g (hne n rn hrn hnk) hevn (hcl n rn hnk) hone c hc hc4 hdn
  have h2 := coh15j_oneClass m g (hne m rm hrm hmk) hevm (hcl m rm hmk) hone c hc hc4 hdm
  change (fun lam : ℕ => coh15j (lam • n) G - A lam) =O[Filter.atTop] _ at h1
  change (fun lam : ℕ => coh15j (lam • m) G - B lam) =O[Filter.atTop] _ at h2
  have hA : A =O[Filter.atTop] fun lam : ℕ => ((lam : ℝ) ^ 6)⁻¹ :=
    leading_isBigO Fn In (hF n (hne n rn hrn hnk))
  have hB : B =O[Filter.atTop] fun lam : ℕ => ((lam : ℝ) ^ 6)⁻¹ :=
    leading_isBigO Fm Im (hF m (hne m rm hrm hmk))
  have h76 := inv_pow_succ_isBigO 6
  have hP1 : (fun lam : ℕ => coh15j (lam • n) G) =O[Filter.atTop] fun lam : ℕ => ((lam : ℝ) ^ 6)⁻¹ := by
    exact ((h1.trans h76).add hA).congr_left fun lam => sub_add_cancel _ _
  have hprod : (fun lam : ℕ => coh15j (lam • n) G * coh15j (lam • m) G - A lam * B lam)
      =O[Filter.atTop] fun lam : ℕ => ((lam : ℝ) ^ 13)⁻¹ := by
    have e : (fun lam : ℕ => coh15j (lam • n) G * coh15j (lam • m) G - A lam * B lam) =
        fun lam => coh15j (lam • n) G * (coh15j (lam • m) G - B lam) +
          (coh15j (lam • n) G - A lam) * B lam := by
      funext lam; ring
    have e13 : (fun lam : ℕ => ((lam : ℝ) ^ 6)⁻¹ * ((lam : ℝ) ^ 7)⁻¹) = fun lam : ℕ => ((lam : ℝ) ^ 13)⁻¹ := by
      funext lam; rw [← mul_inv, ← pow_add]
    have e13' : (fun lam : ℕ => ((lam : ℝ) ^ 7)⁻¹ * ((lam : ℝ) ^ 6)⁻¹) = fun lam : ℕ => ((lam : ℝ) ^ 13)⁻¹ := by
      funext lam; rw [← mul_inv, ← pow_add]
    rw [e]
    refine Asymptotics.IsBigO.add ?_ ?_
    · rw [← e13]; exact hP1.mul h2
    · rw [← e13']; exact h1.mul hB
  have hAB : ∀ lam : ℕ, ‖A lam * B lam‖ = (2 * Real.pi / lam) ^ 12 * (2 ^ 8 / (4 * Real.pi) ^ 16 * ‖In‖ * ‖Im‖) :=
    fun lam => by
      have hFn : ‖Fn‖ = 1 := hF n (hne n rn hrn hnk)
      have hFm : ‖Fm‖ = 1 := hF m (hne m rm hrm hmk)
      simp only [A, B, norm_mul, norm_pow, hFn, hFm, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs, hC]
      rw [abs_of_nonneg (by positivity)]
      ring
  refine Asymptotics.IsBigO.trans ?_ hprod
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun lam => ?_)
  rw [one_mul, Real.norm_eq_abs, ← hAB, eprlCoh_eq_mul]
  exact abs_norm_sub_norm_le _ _

end Lightlike.Asymptotics.EPRL
