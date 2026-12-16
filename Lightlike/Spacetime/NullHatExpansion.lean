import Lightlike.Spacetime.NullFrameExpansion

/-!
# Kar–SenGupta's hatted expansion of a null geodesic field

Kar and SenGupta (Section D, before their eq. (17)) build, for a null vector field `k` and an auxiliary vector `N`,
the transverse metric `h_ab = g_ab + k_a N_b + k_b N_a` and the tensor `B̂_ab = ∇_b k_a`, and call the trace
`Θ̂ = h^{ab} B̂_ab` the expansion. Here `h^{ab}` is formed in the model coordinates of `T_xM = ℝⁿ` with the inverse
of the Gram matrix `G_ab = g(∂_a, ∂_b)`: `h^{ab} = (G⁻¹ H G⁻¹)^{ab}`.

* `Penrose.hatTrace_eq`: for a nondegenerate symmetric form `g`, vectors `k`, `N` and a linear map `A`,
  `h^{ab} g(A ∂_b, ∂_a) = tr A + g(A N, k) + g(A k, N)`.
* `expansionM_eq_hatExpansion` (with the frame form `trappedExp_expansionM_eq`, from `Penrose.NullFrame.trace_eq`): for a smooth null field `V` (`g(V, V) = 0` near `x`) of the Levi-Civita connection
  with `∇_V V = 0` at `x`, `Θ̂ = tr ∇V = expansionM`, for every `N`. Kar–SenGupta's `N` (null, `k·N = −1`) is a special
  case: the two extra terms vanish for any `N` (`trappedExp_cov_null` and the geodesic equation).
-/

open Finset Matrix

namespace Lightlike.Penrose

variable {n : ℕ}

/-- The Gram matrix `G_ab = g(∂_a, ∂_b)` of a bilinear form on `ℝⁿ`. -/
def gramMatrix (g : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix₂' ℝ g

/-- Kar–SenGupta's transverse metric `h_ab = g_ab + k_a N_b + k_b N_a`, with `k_a = g(k, ∂_a)`, `N_a = g(N, ∂_a)`. -/
def transverseMatrix (g : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ) (k N : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun a b => g (Pi.single a 1) (Pi.single b 1) + g k (Pi.single a 1) * g N (Pi.single b 1) +
    g k (Pi.single b 1) * g N (Pi.single a 1)

/-- `B̂_ab = g(A ∂_b, ∂_a)`; for `A = ∇k` this is `∇_b k_a`. -/
def derivMatrix (g : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ) (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun a b => g (A (Pi.single b 1)) (Pi.single a 1)

/-- The **hatted trace** `Θ̂ = h^{ab} B̂_ab`, the indices of `h` raised with the inverse Gram matrix. -/
noncomputable def hatTrace (g : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ) (k N : Fin n → ℝ)
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) : ℝ :=
  ∑ a, ∑ b, ((gramMatrix g)⁻¹ * transverseMatrix g k N * (gramMatrix g)⁻¹) a b * derivMatrix g A a b

lemma sum_mul_entries (X Y : Matrix (Fin n) (Fin n) ℝ) : ∑ a, ∑ b, X a b * Y a b = trace (Xᵀ * Y) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

variable {g : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ}

lemma apply_eq_dotProduct (u w : Fin n → ℝ) : g u w = u ⬝ᵥ (gramMatrix g *ᵥ w) := by
  rw [gramMatrix, ← Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_toMatrix']

lemma apply_single (hB : ∀ u v, g u v = g v u) (u : Fin n → ℝ) (a : Fin n) :
    g u (Pi.single a 1) = (gramMatrix g *ᵥ u) a := by
  rw [hB, apply_eq_dotProduct, single_one_dotProduct]

lemma gramMatrix_transpose (hB : ∀ u v, g u v = g v u) : (gramMatrix g)ᵀ = gramMatrix g := by
  ext a b; simp only [transpose_apply, gramMatrix, LinearMap.toMatrix₂'_apply]; exact hB _ _

lemma isUnit_det_gramMatrix (hB : ∀ u v, g u v = g v u) (hnd : ∀ u, (∀ v, g u v = 0) → u = 0) :
    IsUnit (gramMatrix g).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  exact hv0 (hnd v fun w => by rw [hB, apply_eq_dotProduct, hv, dotProduct_zero])

/-- The transverse matrix is `G + kₗ Nₗᵀ + Nₗ kₗᵀ` with `kₗ = G k`, `Nₗ = G N`. -/
lemma transverseMatrix_eq (hB : ∀ u v, g u v = g v u) (k N : Fin n → ℝ) :
    transverseMatrix g k N = gramMatrix g + vecMulVec (gramMatrix g *ᵥ k) (gramMatrix g *ᵥ N) +
      vecMulVec (gramMatrix g *ᵥ N) (gramMatrix g *ᵥ k) := by
  ext a b
  simp only [transverseMatrix, Matrix.add_apply, vecMulVec_apply]
  rw [apply_single hB k a, apply_single hB N b, apply_single hB k b, apply_single hB N a]
  simp only [gramMatrix, LinearMap.toMatrix₂'_apply]
  ring

/-- For a symmetric `G`, `(G x)(G y)ᵀ = G (x yᵀ) G`. -/
lemma vecMulVec_mulVec_symm {G : Matrix (Fin n) (Fin n) ℝ} (hGt : Gᵀ = G) (x y : Fin n → ℝ) :
    vecMulVec (G *ᵥ x) (G *ᵥ y) = G * vecMulVec x y * G := by
  ext a b
  have hs : ∀ j, G b j = G j b := fun j => by rw [← transpose_apply G j b, hGt]
  simp only [vecMulVec_apply, Matrix.mul_apply, mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, hs]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- **The hatted trace**: `h^{ab} g(A ∂_b, ∂_a) = tr A + g(A N, k) + g(A k, N)` for a nondegenerate symmetric `g`. -/
theorem hatTrace_eq (hB : ∀ u v, g u v = g v u) (hnd : ∀ u, (∀ v, g u v = 0) → u = 0) (k N : Fin n → ℝ)
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    hatTrace g k N A = LinearMap.trace ℝ (Fin n → ℝ) A + g (A N) k + g (A k) N := by
  have hu := isUnit_det_gramMatrix hB hnd
  have hGt : (gramMatrix g)ᵀ = gramMatrix g := gramMatrix_transpose hB
  have hGit : ((gramMatrix g)⁻¹)ᵀ = (gramMatrix g)⁻¹ := by rw [transpose_nonsing_inv, hGt]
  have hinv : (gramMatrix g)⁻¹ * gramMatrix g = 1 := Matrix.nonsing_inv_mul _ hu
  have hinv' : gramMatrix g * (gramMatrix g)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  -- `B̂ = G M`, `M` the matrix of `A`
  have hD : derivMatrix g A = gramMatrix g * LinearMap.toMatrix' A := by
    ext a b
    simp only [derivMatrix]
    rw [hB, apply_eq_dotProduct, single_one_dotProduct]
    simp only [mulVec, dotProduct, Matrix.mul_apply, LinearMap.toMatrix'_apply]
  -- `G⁻¹ H G⁻¹ = G⁻¹ + k Nᵀ + N kᵀ`
  have e : ∀ x y : Fin n → ℝ,
      (gramMatrix g)⁻¹ * vecMulVec (gramMatrix g *ᵥ x) (gramMatrix g *ᵥ y) * (gramMatrix g)⁻¹ =
        vecMulVec x y := fun x y => by
    rw [vecMulVec_mulVec_symm hGt]
    simp only [Matrix.mul_assoc]
    rw [hinv', Matrix.mul_one, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  have hP : (gramMatrix g)⁻¹ * transverseMatrix g k N * (gramMatrix g)⁻¹ =
      (gramMatrix g)⁻¹ + vecMulVec k N + vecMulVec N k := by
    rw [transverseMatrix_eq hB, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      hinv, Matrix.one_mul, e, e]
  have hvv : ∀ x y : Fin n → ℝ,
      ∑ a, ∑ b, vecMulVec x y a b * (gramMatrix g * LinearMap.toMatrix' A) a b = g (A y) x := fun x y => by
    rw [hB, apply_eq_dotProduct, ← LinearMap.toMatrix'_mulVec A y, mulVec_mulVec]
    simp only [vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have htr : ∑ a, ∑ b, (gramMatrix g)⁻¹ a b * (gramMatrix g * LinearMap.toMatrix' A) a b =
      LinearMap.trace ℝ (Fin n → ℝ) A := by
    rw [sum_mul_entries, hGit, ← Matrix.mul_assoc, hinv, Matrix.one_mul,
      LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin n)), LinearMap.toMatrix_eq_toMatrix']
  unfold hatTrace
  rw [hP, hD]
  simp only [Matrix.add_apply, add_mul, sum_add_distrib]
  rw [htr, hvv, hvv]

end Lightlike.Penrose

/-! ## The hatted expansion of a null geodesic field, on a manifold -/

open Bundle Manifold Set VectorField NormedSpace FiberBundle Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Lightlike

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M]
  [IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M]

variable (cov : Connection 𝓘(ℝ, Fin n → ℝ) M)

/-- The metric at `x` as a bilinear form on the model space `ℝⁿ = T_xM`. -/
def modelMetricForm (g : NondegMetric 𝓘(ℝ, Fin n → ℝ) M) (x : M) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  metricForm g x

/-- A continuous linear map of `T_xM` as a linear map of the model space `ℝⁿ`. -/
def modelLinearMap {x : M}
    (A : TangentSpace 𝓘(ℝ, Fin n → ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  (A : TangentSpace 𝓘(ℝ, Fin n → ℝ) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℝ) x)

/-- **Kar–SenGupta's hatted expansion is `tr ∇V`**: for a smooth null field `V` (`g(V, V) = 0` near `x`) of the
Levi-Civita connection with `∇_V V = 0` at `x`, and any vector `N` at `x`, the trace `Θ̂ = h^{ab} B̂_ab` of
`B̂_ab = ∇_b V_a` against `h_ab = g_ab + V_a N_b + V_b N_a` (indices raised with `g⁻¹` in the model coordinates) is the
expansion `Θ = tr ∇V`. Kar–SenGupta's auxiliary `N` (null, `V·N = −1`, making `h` transverse) is a special case. -/
theorem expansionM_eq_hatExpansion (gL : LorentzianMetric 𝓘(ℝ, Fin n → ℝ) M n) [LocallySmoothConnection cov]
    (h : cov.IsLeviCivita gL.toNondegMetric) {V : Π p : M, TangentSpace 𝓘(ℝ, Fin n → ℝ) p}
    (hV : ContMDiff 𝓘(ℝ, Fin n → ℝ) (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, Fin n → ℝ)) ∞
      (fun q : M => (⟨q, V q⟩ : TangentBundle 𝓘(ℝ, Fin n → ℝ) M))) {x : M}
    (hnull : ∀ᶠ q in 𝓝 x, gL.g q (V q) (V q) = 0) (hgeo : cov V x (V x) = 0)
    (N : TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :
    expansionM cov V x =
      Penrose.hatTrace (modelMetricForm gL.toNondegMetric x) (V x) N (modelLinearMap (cov V x)) := by
  have hB : ∀ u v : Fin n → ℝ, modelMetricForm gL.toNondegMetric x u v =
      modelMetricForm gL.toNondegMetric x v u := fun u v => gL.symm x u v
  have hnd : ∀ u : Fin n → ℝ, (∀ v, modelMetricForm gL.toNondegMetric x u v = 0) → u = 0 :=
    fun u hu => gL.nondegenerate x u hu
  have e1 : modelMetricForm gL.toNondegMetric x (modelLinearMap (cov V x) N) (V x) = 0 :=
    trappedExp_cov_null cov gL h hV hnull N
  have e2 : modelMetricForm gL.toNondegMetric x (modelLinearMap (cov V x) (V x)) N = 0 := by
    show gL.g x (cov V x (V x)) N = 0
    rw [hgeo]; simp
  refine Eq.trans ?_ (Penrose.hatTrace_eq hB hnd (V x) N (modelLinearMap (cov V x))).symm
  rw [e1, e2, add_zero, add_zero]
  rfl

end Lightlike

end
