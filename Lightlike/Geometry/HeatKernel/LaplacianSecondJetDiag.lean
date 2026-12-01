import Mathlib
import Lightlike.Geometry.HeatKernel.LaplacianSecondJet
import Lightlike.Geometry.HeatKernel.TransportCoeffJet

/-!
# The second jet of the Laplacian of the world function at the diagonal

For a solution `s` of the eikonal equation on an open set `S ∋ p` with `∂s(p) = 0` and `∂²s(p) = 2 g(p)`, the second
derivatives of its coordinate Laplacian at `p` are explicit in the jet of the metric and the third and fourth derivatives
of `s`: `∂_a ∂_b Δs(p) = -xjetY H D E T S4 a b` (`Lightlike.laplacian_pd_pd_eq_xjetY`). Here `H = g(p)⁻¹`,
`D_{abc} = ∂_a g_{bc}(p)`, `E_{abcd} = ∂_a ∂_b g_{cd}(p)`, `T_{xyz} = ∂_x ∂_y ∂_z s(p)` and
`S4_{abcd} = ∂_a ∂_b ∂_c ∂_d s(p)`. The contraction with `H^{ab}` is then `4/3 R(p)`
(`Lightlike.sum_laplacian_pd_pd_eq_scalarCurvature`, from `Lightlike.sum_xjetY`, `Lightlike.sum_T4_alg` and
`Lightlike.scalarCurvature_eq_jetInv`). This is the L-h2a layer of `u₁(x, x) = R(x)/6`.

## References

* I. G. Avramidi, *Lectures in Quantum Gravity* (arXiv:2412.08690v3), §4.2.5, (4.79)–(4.98).
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Lightlike

variable {n : ℕ} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U S : Set (Fin n → ℝ)} {s : (Fin n → ℝ) → ℝ}

/-- The derivative of the inverse metric at `p` as a double sum: `∂_a g^{xy} = -Σ_{kl} g^{xk} ∂_a g_{kl} g^{ly}`. -/
lemma pd_inv_eq_sum (hg : IsCoordMetric g U) {p : Fin n → ℝ} (hp : p ∈ U) (a x y : Fin n) :
    pd a (fun z => (g z)⁻¹ x y) p =
      -∑ k, ∑ l, (g p)⁻¹ x k * pd a (fun z => g z k l) p * (g p)⁻¹ l y := by
  rw [pd_inv_matrix hg hp a x y]
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- The trace of `g⁻¹ ∂_a g g⁻¹ ∂_b g` as the atom `xatom_tr`. -/
lemma trace_eq_xatom_tr (H : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → Fin n → Fin n → ℝ) (a b : Fin n) :
    (H * Matrix.of (fun x y => D a x y) * H * Matrix.of (fun x y => D b x y)).trace = xatom_tr (fun i j => H i j) D a b := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul, xatom_tr]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)).trans Finset.sum_comm

/-- The derivative at `p` of the Christoffel symbols of the first kind. -/
lemma pd_christoffelFirst (hg : IsCoordMetric g U) {p : Fin n → ℝ} (hp : p ∈ U) (a b x y : Fin n) :
    pd a (christoffelFirst g b x y) p = 1 / 2 * (pd a (fun w => pd x (fun z => g z b y) w) p +
      pd a (fun w => pd y (fun z => g z b x) w) p - pd a (fun w => pd b (fun z => g z x y) w) p) := by
  have hU := hg.isOpen
  have hd : ∀ i j k, DifferentiableAt ℝ (fun w => pd i (fun z => g z j k) w) p := fun i j k =>
    differentiableAt_of_contDiffOn' (contDiffOn_pd (hg.smooth j k) hU i) hU hp
  unfold christoffelFirst
  rw [Regge.Conv3.pd_const_mul (f := fun w => pd x (fun z => g z b y) w + pd y (fun z => g z b x) w -
      pd b (fun z => g z x y) w) a _ (((hd _ _ _).add (hd _ _ _)).sub (hd _ _ _)),
    Regge.Conv3.pd_sub (f := fun w => pd x (fun z => g z b y) w + pd y (fun z => g z b x) w)
      (h := fun w => pd b (fun z => g z x y) w) a ((hd _ _ _).add (hd _ _ _)) (hd _ _ _),
    Regge.Conv3.pd_add (f := fun w => pd x (fun z => g z b y) w) (h := fun w => pd y (fun z => g z b x) w) a
      (hd _ _ _) (hd _ _ _)]

/-- **The second derivatives of `Δs` at the diagonal** in the jet arrays: `∂_a ∂_b Δs(p) = -xjetY … a b`. -/
theorem laplacian_pd_pd_eq_xjetY (hg : IsCoordMetric g U) (hS : IsOpen S) (hSU : S ⊆ U) (hs : ContDiffOn ℝ ∞ s S)
    {p : Fin n → ℝ} (hp : p ∈ S) (hs1 : ∀ i, pd i s p = 0)
    (hs2 : ∀ i j, pd i (pd j s) p = 2 * g p i j) (a b : Fin n) :
    pd a (pd b (coordLaplacian g s)) p =
      -xjetY (fun i j => (g p)⁻¹ i j) (fun a b c => pd a (fun z => g z b c) p)
        (fun a b c d => pd a (fun y => pd b (fun z => g z c d) y) p) (fun x y z => pd x (pd y (pd z s)) p)
        (fun a b c d => pd a (pd b (pd c (pd d s))) p) a b := by
  have hpU := hSU hp
  have hG : ∀ i j, ContDiffOn ℝ ∞ (fun z => (g z)⁻¹ i j) S := fun i j => (Regge.Conv3.cdo_inv g hg i j).mono hSU
  have hGam : ∀ k i j, ContDiffOn ℝ ∞ (christoffel g k i j) S := fun k i j => (hg.contDiffOn_christoffel k i j).mono hSU
  have hsi : ∀ i, ContDiffOn ℝ ∞ (pd i s) S := fun i => contDiffOn_pd hs hS i
  have hsij : ∀ i j, ContDiffOn ℝ ∞ (pd i (pd j s)) S := fun i j => contDiffOn_pd (hsi j) hS i
  have E := pdL_congr_on hS (laplacian_eq_explicit hg hS hSU hs) [a, b] p hp
  have hinner : ∀ i j, ContDiffOn ℝ ∞ (fun y => (g y)⁻¹ i j * pd i (pd j s) y -
      ∑ k, (g y)⁻¹ i j * (christoffel g k i j y * pd k s y)) S := fun i j =>
    ((hG i j).mul (hsij i j)).sub (ContDiffOn.sum fun k _ => (hG i j).mul ((hGam k i j).mul (hsi k)))
  rw [pdL_neg' (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => hinner i j) hS [a, b] p hp,
    pdL_sum _ (fun i _ => ContDiffOn.sum fun j _ => hinner i j) hS [a, b] p hp] at E
  simp only [pdL_sum _ (fun j _ => hinner _ j) hS [a, b] p hp, pdL_sub' ((hG _ _).mul (hsij _ _))
    (ContDiffOn.sum fun k _ => (hG _ _).mul ((hGam k _ _).mul (hsi k))) hS [a, b] p hp,
    pdL_sum _ (fun k _ => (hG _ _).mul ((hGam k _ _).mul (hsi k))) hS [a, b] p hp,
    pdL_mul (hG _ _) (hsij _ _) hS [a, b] p hp, pdL_mul (hG _ _) ((hGam _ _ _).mul (hsi _)) hS [a, b] p hp,
    pdL_mul (hGam _ _ _) (hsi _) hS _ p hp] at E
  simp only [splits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.cons_append, List.nil_append,
    pdL_nil, pdL_cons, hs1, hs2, mul_zero, add_zero, zero_add] at E
  change pd a (pd b (coordLaplacian g s)) p = _ at E
  rw [E]
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_pd_pd_inv_trace hg hpU,
    sum_mul_christoffel_mul_metric hg hpU, sum_pd_christoffel_mul_metric hg hpU]
  -- the atoms
  have hc4 : ∀ {F G : Fin n → Fin n → Fin n → Fin n → ℝ}, (∀ x y k l, F x y k l = G x y k l) →
      ∑ x, ∑ y, ∑ k, ∑ l, F x y k l = ∑ x, ∑ y, ∑ k, ∑ l, G x y k l := fun h =>
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun l _ => h x y k l
  have hc2 : ∀ {F G : Fin n → Fin n → ℝ}, (∀ x y, F x y = G x y) → ∑ x, ∑ y, F x y = ∑ x, ∑ y, G x y := fun h =>
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => h x y
  have P1 : ∀ a b, (((g p)⁻¹ * Matrix.of fun x y => pd a (fun z => g z x y) p) * (g p)⁻¹ *
      Matrix.of fun x y => pd b (fun z => g z x y) p).trace =
      xatom_tr (fun i j => (g p)⁻¹ i j) (fun a b c => pd a (fun z => g z b c) p) a b := fun a b =>
    trace_eq_xatom_tr (g p)⁻¹ (fun a b c => pd a (fun z => g z b c) p) a b
  have P3 : ((g p)⁻¹ * Matrix.of fun x y => pd a (fun z => pd b (fun w => g w x y) z) p).trace =
      xatom_trE (fun i j => (g p)⁻¹ i j) (fun a b c d => pd a (fun y => pd b (fun z => g z c d) y) p) a b := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, xatom_trE]
  have P4 : ∀ a b, ∑ x, ∑ x_1, pd a (fun z => (g z)⁻¹ x x_1) p * pd b (pd x (pd x_1 s)) p =
      -xatom_dT (fun i j => (g p)⁻¹ i j) (fun a b c => pd a (fun z => g z b c) p)
        (fun x y z => pd x (pd y (pd z s)) p) a b := fun a b => by
    unfold xatom_dT
    simp only [pd_inv_eq_sum hg hpU, neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]
  have P7 : ∀ a b, ∑ x, ∑ x_1, pd a (fun z => (g z)⁻¹ x x_1) p * (2 * christoffelFirst g b x x_1 p) =
      -xatom_dG (fun i j => (g p)⁻¹ i j) (fun a b c => pd a (fun z => g z b c) p) a b := fun a b => by
    unfold xatom_dG
    simp only [pd_inv_eq_sum hg hpU, christoffelFirst, neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]
    congr 1
    exact hc4 fun x y k l => by ring
  have P9 : ∀ a b, ∑ x, ∑ x_1, (g p)⁻¹ x x_1 * (2 * (pd a (christoffelFirst g b x x_1) p -
      ∑ k, christoffel g k x x_1 p * pd a (fun z => g z b k) p)) =
      xatom_dE (fun i j => (g p)⁻¹ i j) (fun a b c d => pd a (fun y => pd b (fun z => g z c d) y) p) a b -
        xatom_gD (fun i j => (g p)⁻¹ i j) (fun a b c => pd a (fun z => g z b c) p) a b := fun a b => by
    have e1 : ∀ x y, (g p)⁻¹ x y * (2 * (pd a (christoffelFirst g b x y) p -
        ∑ k, christoffel g k x y p * pd a (fun z => g z b k) p)) =
        (g p)⁻¹ x y * (pd a (fun w => pd x (fun z => g z b y) w) p + pd a (fun w => pd y (fun z => g z b x) w) p -
          pd a (fun w => pd b (fun z => g z x y) w) p) -
        ∑ k, ∑ l, (g p)⁻¹ x y * (g p)⁻¹ k l * (pd x (fun z => g z l y) p + pd y (fun z => g z l x) p -
          pd l (fun z => g z x y) p) * pd a (fun z => g z b k) p := fun x y => by
      have hB : (g p)⁻¹ x y * (2 * ∑ k, christoffel g k x y p * pd a (fun z => g z b k) p) =
          ∑ k, ∑ l, (g p)⁻¹ x y * (g p)⁻¹ k l * (pd x (fun z => g z l y) p + pd y (fun z => g z l x) p -
            pd l (fun z => g z x y) p) * pd a (fun z => g z b k) p := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold christoffel
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [← hB, pd_christoffelFirst hg hpU]
      ring
    rw [hc2 e1]
    simp only [Finset.sum_sub_distrib]
    unfold xatom_dE xatom_gD
    rfl
  have P11 : ∑ x, ∑ x_1, ∑ x_2, (g p)⁻¹ x x_1 * (christoffel g x_2 x x_1 p * pd a (pd b (pd x_2 s)) p) =
      1 / 2 * xatom_gT (fun i j => (g p)⁻¹ i j) (fun a b c => pd a (fun z => g z b c) p)
        (fun x y z => pd x (pd y (pd z s)) p) a b := by
    unfold xatom_gT
    simp only [christoffel, Finset.mul_sum, Finset.sum_mul]
    exact hc4 fun x y k l => by ring
  rw [P1 a b, P1 b a, P3, P4 a b, P4 b a, P7 a b, P7 b a, P9 a b, P9 b a, P11]
  have hS4 : ∑ x, ∑ x_1, (g p)⁻¹ x x_1 * pd a (pd b (pd x (pd x_1 s))) p =
      xatom_S4 (fun i j => (g p)⁻¹ i j) (fun a b c d => pd a (pd b (pd c (pd d s))) p) a b := rfl
  rw [hS4]
  have htrs : xatom_tr (fun i j => (g p)⁻¹ i j) (fun a b c => pd a (fun z => g z b c) p) b a =
      xatom_trs (fun i j => (g p)⁻¹ i j) (fun a b c => pd a (fun z => g z b c) p) a b := rfl
  have hdTs : xatom_dT (fun i j => (g p)⁻¹ i j) (fun a b c => pd a (fun z => g z b c) p)
      (fun x y z => pd x (pd y (pd z s)) p) b a = xatom_dTs (fun i j => (g p)⁻¹ i j)
      (fun a b c => pd a (fun z => g z b c) p) (fun x y z => pd x (pd y (pd z s)) p) a b := rfl
  have hdGs : xatom_dG (fun i j => (g p)⁻¹ i j) (fun a b c => pd a (fun z => g z b c) p) b a =
      xatom_dGs (fun i j => (g p)⁻¹ i j) (fun a b c => pd a (fun z => g z b c) p) a b := rfl
  have hdEs : xatom_dE (fun i j => (g p)⁻¹ i j) (fun a b c d => pd a (fun y => pd b (fun z => g z c d) y) p) b a =
      xatom_dEs (fun i j => (g p)⁻¹ i j) (fun a b c d => pd a (fun y => pd b (fun z => g z c d) y) p) a b := rfl
  have hgDs : xatom_gD (fun i j => (g p)⁻¹ i j) (fun a b c => pd a (fun z => g z b c) p) b a =
      xatom_gDs (fun i j => (g p)⁻¹ i j) (fun a b c => pd a (fun z => g z b c) p) a b := rfl
  rw [htrs, hdTs, hdGs, hdEs, hgDs]
  unfold xjetY
  ring

/-- **The contracted second jet of the Laplacian of the world function at the diagonal is `4/3 R`**:
`Σ_{ab} g^{ab}(p) ∂_a ∂_b Δs(p) = 4/3 R(p)` for a solution of the eikonal equation with `∂s(p) = 0` and
`∂²s(p) = 2 g(p)`. -/
theorem sum_laplacian_pd_pd_eq_scalarCurvature (hg : IsCoordMetric g U) (hS : IsOpen S) (hSU : S ⊆ U)
    (hs : ContDiffOn ℝ ∞ s S) (heik : ∀ y ∈ S, coordGradPair g s s y = 4 * s y) {p : Fin n → ℝ} (hp : p ∈ S)
    (hs1 : ∀ i, pd i s p = 0) (hs2 : ∀ i j, pd i (pd j s) p = 2 * g p i j) :
    ∑ a, ∑ b, (g p)⁻¹ a b * pd a (pd b (coordLaplacian g s)) p = 4 / 3 * scalarCurvature g p := by
  have hpU := hSU hp
  have hU := hg.isOpen
  have hgs : ∀ y ∈ U, ∀ b c, g y b c = g y c b := fun y hy b c => by
    have := congrFun (congrFun (hg.symm y hy) c) b
    rwa [Matrix.transpose_apply] at this
  have hH : ∀ i j, (g p)⁻¹ i j = (g p)⁻¹ j i := fun i j => by
    have hsymi : ((g p)⁻¹).transpose = (g p)⁻¹ := by rw [Matrix.transpose_nonsing_inv, hg.symm p hpU]
    have := congrFun (congrFun hsymi j) i
    rwa [Matrix.transpose_apply] at this
  have hD : ∀ a b c, pd a (fun y => g y b c) p = pd a (fun y => g y c b) p := fun a b c =>
    pd_congr_on hU hpU (fun y hy => hgs y hy b c) a
  have hE1 : ∀ a b c d, pd a (fun y => pd b (fun z => g z c d) y) p = pd b (fun y => pd a (fun z => g z c d) y) p :=
    fun a b c d => pd_pd_comm (hg.smooth c d) hU hpU a b
  have hE2 : ∀ a b c d, pd a (fun y => pd b (fun z => g z c d) y) p = pd a (fun y => pd b (fun z => g z d c) y) p :=
    fun a b c d => pd_congr_on hU hpU (fun y hy => pd_congr_on hU hy (fun z hz => hgs z hz c d) b) a
  have hT : ∀ x y z, pd x (pd y (pd z s)) p =
      pd x (fun w => g w y z) p + pd y (fun w => g w z x) p + pd z (fun w => g w x y) p := fun x y z =>
    thirdJet hg hS hSU hs heik hp hs1 hs2 x y z
  have hS4 : ∀ L L' : List (Fin n), L.Perm L' → pdL L s p = pdL L' s p := fun L L' h => pdL_perm hs hS h p hp
  have hT4 := sum_T4_alg (fun i j => (g p)⁻¹ i j) (fun a b c => pd a (fun z => g z b c) p)
    (fun a b c d => pd a (fun y => pd b (fun z => g z c d) y) p) (fun x y z => pd x (pd y (pd z s)) p)
    (fun a b c d => pd a (pd b (pd c (pd d s))) p) hH hD hE1 hE2 hT
    (fun a b c d => hS4 [a, b, c, d] [b, a, c, d] (List.Perm.swap b a [c, d]))
    (fun a b c d => hS4 [a, b, c, d] [a, c, b, d] (.cons a (List.Perm.swap c b [d])))
    (fun a b c d => hS4 [a, b, c, d] [a, b, d, c] (.cons a (.cons b (List.Perm.swap d c []))))
    (fun a b c d => eikonal_fourth hg hS hSU hs heik hp hs1 hs2 a b c d)
  have hX := sum_xjetY (fun i j => (g p)⁻¹ i j) (fun a b c => pd a (fun z => g z b c) p)
    (fun a b c d => pd a (fun y => pd b (fun z => g z c d) y) p) (fun x y z => pd x (pd y (pd z s)) p)
    (fun a b c d => pd a (pd b (pd c (pd d s))) p) hH hD hE1 hE2 hT hT4
  have hY : ∀ a b, (g p)⁻¹ a b * pd a (pd b (coordLaplacian g s)) p =
      -((fun i j => (g p)⁻¹ i j) a b * xjetY (fun i j => (g p)⁻¹ i j) (fun a b c => pd a (fun z => g z b c) p)
        (fun a b c d => pd a (fun y => pd b (fun z => g z c d) y) p) (fun x y z => pd x (pd y (pd z s)) p)
        (fun a b c d => pd a (pd b (pd c (pd d s))) p) a b) := fun a b => by
    rw [laplacian_pd_pd_eq_xjetY hg hS hSU hs hp hs1 hs2 a b, mul_neg]
  simp only [hY, Finset.sum_neg_distrib]
  rw [hX, scalarCurvature_eq_jetInv hg hpU]
  ring

end Lightlike
