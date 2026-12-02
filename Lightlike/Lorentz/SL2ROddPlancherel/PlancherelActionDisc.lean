import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.PlancherelAction
import Lightlike.Lorentz.SL2RPlancherel.DiscreteSchurAll

/-!
# The discrete parts of the left and right actions of `SL(2,ℝ)` on the Plancherel target

On the discrete part `DSpace = ℓ²(ℕ × ℕ × ℕ)` of the Plancherel target (entry `(ν, j, l)`: the `(j, l)` matrix
coefficient of `D_{ν+2}` in the orthonormal `K`-type basis `kUnit`), a continuous unitary family `D n` of
representations on the Bergman spaces acts

* on the left, on the first matrix index: `(discEquiv D hD g C)(ν, j, l) = ∑_k ⟨ê_j, D_{ν+2}(g) ê_k⟩ C(ν, k, l)`
  (`discEquiv_apply`), the matrix of `D(g) D(F)`;
* on the right, on the second matrix index: `(discREquiv D hD g C)(ν, j, l) = ∑_k C(ν, j, k) ⟨ê_k, D_{ν+2}(g⁻¹) ê_l⟩`
  (`discREquiv_apply`), the matrix of `D(F) D(g)⁻¹`.

Both are linear isometric equivalences of `DSpace` and representations of `SL(2,ℝ)` (`discEquiv_mul`, `discEquiv_one`,
`discREquiv_mul`, `discREquiv_one`); they are used for `D = discreteSeries` and `D = discreteSeriesMinus`.  The
isometry is column by column (resp. row by row): the matrix of a unitary operator in a Hilbert basis acts
isometrically on `ℓ²` (`tsum_norm_sq_hbMatrix`), and the products of matrices are the matrices of the products
(`hbMatrix_comp`).  The right action is the left action of the conjugate matrices on the exchanged indices.
-/

open MeasureTheory Set Filter Topology Complex Lightlike.Lorentz.SL2R
open scoped InnerProductSpace ComplexConjugate ENNReal

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

/-! ### Matrices acting on the middle index -/

/-- A family of matrices `A ν`, indexed by `ℕ × ℕ`, acting isometrically on square-summable vectors. -/
def IsIsoMatFam (A : ℕ → ℕ → ℕ → ℂ) : Prop :=
  ∀ (ν : ℕ) (v : ℕ → ℂ), Summable (fun k => ‖v k‖ ^ 2) →
    (∀ j, Summable fun k => A ν j k * v k) ∧ Summable (fun j => ‖∑' k, A ν j k * v k‖ ^ 2) ∧
      ∑' j, ‖∑' k, A ν j k * v k‖ ^ 2 = ∑' k, ‖v k‖ ^ 2

lemma summable_colD (C : DSpace) (ν l : ℕ) : Summable fun k => ‖C (ν, k, l)‖ ^ 2 :=
  (summable_norm_sq_l2 C).comp_injective fun k k' h => by simpa using h

lemma summable_rowD (C : DSpace) (ν j : ℕ) : Summable fun k => ‖C (ν, j, k)‖ ^ 2 :=
  (summable_norm_sq_l2 C).comp_injective fun k k' h => by simpa using h

/-- The reindexing `((ν, l), j) ↦ (ν, j, l)` of `ℕ × ℕ × ℕ`. -/
def reidxD : (ℕ × ℕ) × ℕ ≃ ℕ × ℕ × ℕ where
  toFun x := (x.1.1, x.2, x.1.2)
  invFun q := ((q.1, q.2.2), q.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

lemma isoMat_sum {A : ℕ → ℕ → ℕ → ℂ} (hA : IsIsoMatFam A) (C : DSpace) :
    Summable (fun q : ℕ × ℕ × ℕ => ‖∑' k, A q.1 q.2.1 k * C (q.1, k, q.2.2)‖ ^ 2) ∧
      ∑' q : ℕ × ℕ × ℕ, ‖∑' k, A q.1 q.2.1 k * C (q.1, k, q.2.2)‖ ^ 2 = ∑' q, ‖C q‖ ^ 2 := by
  set F : ℕ × ℕ × ℕ → ℝ := fun q => ‖∑' k, A q.1 q.2.1 k * C (q.1, k, q.2.2)‖ ^ 2 with hFdef
  set f : ℕ × ℕ × ℕ → ℝ := fun q => ‖C q‖ ^ 2 with hfdef
  have hf : Summable f := summable_norm_sq_l2 C
  have hfe : Summable fun p => f (reidxD p) := reidxD.summable_iff.2 hf
  have hfe' := (summable_prod_of_nonneg (f := fun p => f (reidxD p)) (fun _ => by positivity)).1 hfe
  have hcol := fun x : ℕ × ℕ => hA x.1 (fun k => C (x.1, k, x.2)) (summable_colD C x.1 x.2)
  have hFe : Summable fun p => F (reidxD p) := by
    refine (summable_prod_of_nonneg (fun _ => by positivity)).2 ⟨fun x => (hcol x).2.1, ?_⟩
    have e : (fun x : ℕ × ℕ => ∑' j, F (reidxD (x, j))) = fun x => ∑' k, f (reidxD (x, k)) :=
      funext fun x => (hcol x).2.2
    rw [e]
    exact hfe'.2
  have hF : Summable F := reidxD.summable_iff.1 hFe
  refine ⟨hF, ?_⟩
  calc ∑' q, F q = ∑' p, F (reidxD p) := (reidxD.tsum_eq F).symm
    _ = ∑' (x) (j), F (reidxD (x, j)) := hFe.tsum_prod' fun x => (hcol x).2.1
    _ = ∑' (x) (k), f (reidxD (x, k)) := tsum_congr fun x => (hcol x).2.2
    _ = ∑' p, f (reidxD p) := (hfe.tsum_prod' hfe'.1).symm
    _ = ∑' q, f q := reidxD.tsum_eq f

/-- **A family of isometric matrices acting on the middle index of `DSpace`**:
`(C ↦ (ν, j, l) ↦ ∑_k A ν j k C(ν, k, l))`, a linear isometry. -/
def matOpL (A : ℕ → ℕ → ℕ → ℂ) (hA : IsIsoMatFam A) : DSpace →ₗᵢ[ℂ] DSpace where
  toFun C := ⟨fun q => ∑' k, A q.1 q.2.1 k * C (q.1, k, q.2.2), memℓp_two_of_summable_sq (isoMat_sum hA C).1⟩
  map_add' C C' := by
    ext1; funext q
    change ∑' k, A q.1 q.2.1 k * (C + C') (q.1, k, q.2.2) =
      ∑' k, A q.1 q.2.1 k * C (q.1, k, q.2.2) + ∑' k, A q.1 q.2.1 k * C' (q.1, k, q.2.2)
    simp only [lp.coeFn_add, Pi.add_apply, mul_add]
    exact (((hA q.1 _ (summable_colD C q.1 q.2.2)).1 q.2.1).hasSum.add
      ((hA q.1 _ (summable_colD C' q.1 q.2.2)).1 q.2.1).hasSum).tsum_eq
  map_smul' c C := by
    ext1; funext q
    change ∑' k, A q.1 q.2.1 k * (c • C) (q.1, k, q.2.2) = c * ∑' k, A q.1 q.2.1 k * C (q.1, k, q.2.2)
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← tsum_mul_left]
    exact tsum_congr fun k => by ring
  norm_map' C := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_sq_l2, norm_sq_l2]
    exact (isoMat_sum hA C).2

lemma matOpL_apply {A : ℕ → ℕ → ℕ → ℂ} (hA : IsIsoMatFam A) (C : DSpace) (q : ℕ × ℕ × ℕ) :
    matOpL A hA C q = ∑' k, A q.1 q.2.1 k * C (q.1, k, q.2.2) := rfl

/-- The exchange of the two matrix indices of `DSpace`. -/
def swapD : DSpace ≃ₗᵢ[ℂ] DSpace where
  toFun C := ⟨fun q => C (q.1, q.2.2, q.2.1), memℓp_two_of_summable_sq
    ((summable_norm_sq_l2 C).comp_injective fun q q' h => by
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1))⟩
  invFun C := ⟨fun q => C (q.1, q.2.2, q.2.1), memℓp_two_of_summable_sq
    ((summable_norm_sq_l2 C).comp_injective fun q q' h => by
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1))⟩
  map_add' C C' := rfl
  map_smul' z C := rfl
  left_inv C := by ext1; funext q; rfl
  right_inv C := by ext1; funext q; rfl
  norm_map' C := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_sq_l2, norm_sq_l2]
    let e : ℕ × ℕ × ℕ ≃ ℕ × ℕ × ℕ :=
      { toFun := fun q => (q.1, q.2.2, q.2.1), invFun := fun q => (q.1, q.2.2, q.2.1),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact e.tsum_eq (fun q => ‖C q‖ ^ 2)

lemma swapD_apply (C : DSpace) (q : ℕ × ℕ × ℕ) : swapD C q = C (q.1, q.2.2, q.2.1) := rfl

/-! ### The matrices of the discrete series -/

variable (D : (n : ℕ) → ContRepresentation ℂ SL2R (holoSubmodule n))

/-- The matrix entry `⟨ê_j, D_{ν+2}(g) ê_k⟩` in the orthonormal `K`-type basis. -/
def discMat (g : SL2R) (ν j k : ℕ) : ℂ :=
  ⟪kUnit (show 2 ≤ ν + 2 by omega) j, D (ν + 2) g (kUnit (show 2 ≤ ν + 2 by omega) k)⟫_ℂ

lemma discMat_eq_hb (g : SL2R) (ν j k : ℕ) :
    discMat D g ν j k = ⟪kBasis (show 2 ≤ ν + 2 by omega) j,
      (D (ν + 2) g : holoSubmodule (ν + 2) →L[ℂ] holoSubmodule (ν + 2)) (kBasis (show 2 ≤ ν + 2 by omega) k)⟫_ℂ := by
  rw [discMat, kBasis_apply, kBasis_apply]

variable (hD : ∀ (n : ℕ) (g : SL2R) (v : holoSubmodule n), ‖D n g v‖ = ‖v‖)

include hD in
lemma isIsoMatFam_discMat (g : SL2R) : IsIsoMatFam (discMat D g) := by
  intro ν v hv
  simp only [discMat_eq_hb]
  have h := tsum_norm_sq_hbMatrix (kBasis (show 2 ≤ ν + 2 by omega)) (D (ν + 2) g) (hD (ν + 2) g) hv
  exact ⟨fun j => (hbMatrix_hasSum (kBasis (show 2 ≤ ν + 2 by omega)) (D (ν + 2) g) (l2OfSummable hv) j).summable,
    h.1, h.2⟩

/-- The left action of `D(g)` on the discrete part, a linear isometry. -/
def discOp (g : SL2R) : DSpace →ₗᵢ[ℂ] DSpace := matOpL (discMat D g) (isIsoMatFam_discMat D hD g)

lemma discMat_mul_vec (g h : SL2R) (ν j : ℕ) {v : ℕ → ℂ} (hv : Summable fun k => ‖v k‖ ^ 2) :
    ∑' k, discMat D (g * h) ν j k * v k = ∑' c, discMat D g ν j c * ∑' d, discMat D h ν c d * v d := by
  simp only [discMat_eq_hb]
  rw [hbMatrix_comp (kBasis (show 2 ≤ ν + 2 by omega)) (D (ν + 2) g) (D (ν + 2) h) hv j]
  refine tsum_congr fun d => ?_
  rw [map_mul]
  rfl

lemma discMat_mul (g h : SL2R) (C : DSpace) (ν j l : ℕ) :
    ∑' k, discMat D (g * h) ν j k * C (ν, k, l) =
      ∑' c, discMat D g ν j c * ∑' d, discMat D h ν c d * C (ν, d, l) :=
  discMat_mul_vec D g h ν j (summable_colD C ν l)

lemma discMat_one (ν j k : ℕ) : discMat D 1 ν j k = if j = k then 1 else 0 := by
  rw [discMat, map_one]
  exact (orthonormal_iff_ite.1 (kUnit_orthonormal (show 2 ≤ ν + 2 by omega))) j k

lemma discOp_mul (g h : SL2R) (C : DSpace) : discOp D hD (g * h) C = discOp D hD g (discOp D hD h C) := by
  ext1; funext q
  exact discMat_mul D g h C q.1 q.2.1 q.2.2

lemma discOp_one (C : DSpace) : discOp D hD 1 C = C := by
  ext1; funext q
  change ∑' k, discMat D 1 q.1 q.2.1 k * C (q.1, k, q.2.2) = C q
  simp only [discMat_one, ite_mul, one_mul, zero_mul]
  rw [tsum_eq_single q.2.1 fun k hk => by simp [Ne.symm hk]]
  simp

/-- **The left action of `SL(2,ℝ)` on the discrete part of the Plancherel target**:
`(ν, j, l) ↦ ∑_k ⟨ê_j, D_{ν+2}(g) ê_k⟩ C(ν, k, l)`, a linear isometric equivalence. -/
def discEquiv (g : SL2R) : DSpace ≃ₗᵢ[ℂ] DSpace :=
  isoOfInv (discOp D hD g) (discOp D hD g⁻¹)
    (fun C => by rw [← discOp_mul, mul_inv_cancel, discOp_one])
    (fun C => by rw [← discOp_mul, inv_mul_cancel, discOp_one])

lemma discEquiv_apply (g : SL2R) (C : DSpace) (q : ℕ × ℕ × ℕ) :
    discEquiv D hD g C q = ∑' k, ⟪kUnit (show 2 ≤ q.1 + 2 by omega) q.2.1,
      D (q.1 + 2) g (kUnit (show 2 ≤ q.1 + 2 by omega) k)⟫_ℂ * C (q.1, k, q.2.2) := rfl

lemma discEquiv_mul (g h : SL2R) (C : DSpace) :
    discEquiv D hD (g * h) C = discEquiv D hD g (discEquiv D hD h C) := discOp_mul D hD g h C

lemma discEquiv_one (C : DSpace) : discEquiv D hD 1 C = C := discOp_one D hD C

/-! ### The right action -/

/-- The conjugate matrix entry `conj ⟨ê_l, D_{ν+2}(g) ê_k⟩ = ⟨ê_k, D_{ν+2}(g⁻¹) ê_l⟩`. -/
def discMatR (g : SL2R) (ν l k : ℕ) : ℂ := conj (discMat D g ν l k)

lemma discMatR_tsum (g : SL2R) (ν l : ℕ) (v : ℕ → ℂ) :
    ∑' k, discMatR D g ν l k * v k = conj (∑' k, discMat D g ν l k * conj (v k)) := by
  rw [Complex.conj_tsum]
  exact tsum_congr fun k => by simp [discMatR]

include hD in
lemma isIsoMatFam_discMatR (g : SL2R) : IsIsoMatFam (discMatR D g) := by
  intro ν v hv
  have hv' : Summable fun k => ‖conj (v k)‖ ^ 2 := by simpa using hv
  obtain ⟨h1, h2, h3⟩ := isIsoMatFam_discMat D hD g ν _ hv'
  refine ⟨fun j => ?_, ?_, ?_⟩
  · have := (h1 j).hasSum.mapL Complex.conjCLE.toContinuousLinearMap
    refine this.summable.congr fun k => ?_
    simp [discMatR]
  · simpa only [discMatR_tsum, Complex.norm_conj] using h2
  · simpa only [discMatR_tsum, Complex.norm_conj] using h3

include hD in
lemma discMatR_eq (g : SL2R) (ν l k : ℕ) :
    discMatR D g ν l k = ⟪kUnit (show 2 ≤ ν + 2 by omega) k,
      D (ν + 2) g⁻¹ (kUnit (show 2 ≤ ν + 2 by omega) l)⟫_ℂ := by
  set e := kUnit (show 2 ≤ ν + 2 by omega)
  let L : holoSubmodule (ν + 2) →ₗᵢ[ℂ] holoSubmodule (ν + 2) := ⟨(D (ν + 2) g : _ →ₗ[ℂ] _), hD (ν + 2) g⟩
  have hv : D (ν + 2) g (D (ν + 2) g⁻¹ (e l)) = e l := by
    change (D (ν + 2) g * D (ν + 2) g⁻¹) (e l) = e l
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  have h1 : ⟪e k, D (ν + 2) g⁻¹ (e l)⟫_ℂ = ⟪D (ν + 2) g (e k), e l⟫_ℂ := by
    rw [← L.inner_map_map (e k) (D (ν + 2) g⁻¹ (e l))]
    change ⟪D (ν + 2) g (e k), D (ν + 2) g (D (ν + 2) g⁻¹ (e l))⟫_ℂ = _
    rw [hv]
  rw [h1, discMatR, discMat]
  exact inner_conj_symm (D (ν + 2) g (e k)) (e l)

/-- The right action of `D(g)⁻¹` on the discrete part, a linear isometry: the left action of the conjugate matrices
on the exchanged indices. -/
def discOpR (g : SL2R) : DSpace →ₗᵢ[ℂ] DSpace :=
  swapD.toLinearIsometry.comp ((matOpL (discMatR D g) (isIsoMatFam_discMatR D hD g)).comp swapD.toLinearIsometry)

lemma discOpR_apply' (g : SL2R) (C : DSpace) (q : ℕ × ℕ × ℕ) :
    discOpR D hD g C q = ∑' k, discMatR D g q.1 q.2.2 k * C (q.1, q.2.1, k) := rfl

lemma discOpR_mul (g h : SL2R) (C : DSpace) :
    discOpR D hD (g * h) C = discOpR D hD g (discOpR D hD h C) := by
  ext1; funext q
  obtain ⟨ν, j, l⟩ := q
  change ∑' k, discMatR D (g * h) ν l k * C (ν, j, k) =
    ∑' c, discMatR D g ν l c * ∑' d, discMatR D h ν c d * C (ν, j, d)
  have hrow : Summable fun k => ‖conj (C (ν, j, k))‖ ^ 2 := by simpa using summable_rowD C ν j
  rw [discMatR_tsum, discMatR_tsum]
  congr 1
  have e : ∀ c, conj (∑' d, discMatR D h ν c d * C (ν, j, d)) = ∑' d, discMat D h ν c d * conj (C (ν, j, d)) :=
    fun c => by rw [discMatR_tsum, Complex.conj_conj]
  simp only [e]
  exact discMat_mul_vec D g h ν l hrow

lemma discMatR_one (ν l k : ℕ) : discMatR D 1 ν l k = if l = k then 1 else 0 := by
  rw [discMatR, discMat_one]
  split_ifs <;> simp

lemma discOpR_one (C : DSpace) : discOpR D hD 1 C = C := by
  ext1; funext q
  change ∑' k, discMatR D 1 q.1 q.2.2 k * C (q.1, q.2.1, k) = C q
  simp only [discMatR_one, ite_mul, one_mul, zero_mul]
  rw [tsum_eq_single q.2.2 fun k hk => by simp [Ne.symm hk]]
  simp

/-- **The right action of `SL(2,ℝ)` on the discrete part of the Plancherel target**:
`(ν, j, l) ↦ ∑_k C(ν, j, k) ⟨ê_k, D_{ν+2}(g⁻¹) ê_l⟩`, a linear isometric equivalence. -/
def discREquiv (g : SL2R) : DSpace ≃ₗᵢ[ℂ] DSpace :=
  isoOfInv (discOpR D hD g) (discOpR D hD g⁻¹)
    (fun C => by rw [← discOpR_mul, mul_inv_cancel, discOpR_one])
    (fun C => by rw [← discOpR_mul, inv_mul_cancel, discOpR_one])

lemma discREquiv_apply (g : SL2R) (C : DSpace) (q : ℕ × ℕ × ℕ) :
    discREquiv D hD g C q = ∑' k, C (q.1, q.2.1, k) * ⟪kUnit (show 2 ≤ q.1 + 2 by omega) k,
      D (q.1 + 2) g⁻¹ (kUnit (show 2 ≤ q.1 + 2 by omega) q.2.2)⟫_ℂ := by
  change ∑' k, discMatR D g q.1 q.2.2 k * C (q.1, q.2.1, k) = _
  exact tsum_congr fun k => by rw [discMatR_eq D hD, mul_comm]

lemma discREquiv_mul (g h : SL2R) (C : DSpace) :
    discREquiv D hD (g * h) C = discREquiv D hD g (discREquiv D hD h C) := discOpR_mul D hD g h C

lemma discREquiv_one (C : DSpace) : discREquiv D hD 1 C = C := discOpR_one D hD C

/-! ### The two discrete series -/

lemma discreteSeriesMinus_norm' (n : ℕ) (g : SL2R) (v : holoSubmodule n) : ‖discreteSeriesMinus n g v‖ = ‖v‖ :=
  discreteSeries_norm n (flipHom g) v

end Lightlike.Lorentz.SL2ROddPlancherel
