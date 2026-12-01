import Mathlib
import Lightlike.Geometry.HeatKernel.LaplacianSecondJetDiag
import Lightlike.Geometry.HeatKernel.WorldFunctionPair
import Lightlike.Geometry.HeatKernel.HeatCoeffOneDiag

/-!
# The first heat-kernel coefficient at the diagonal is `R/6`

For the data of the Minakshisundaram–Pleijel construction in a chart (`Lightlike.exists_heatCoeffs`), the first heat
coefficient on the diagonal is a sixth of the scalar curvature: `u₁(p, p) = R(p)/6`
(`Lightlike.IsCoordMetric.heatCoeff_one_diag`). This holds in any signature, with `R` the coordinate scalar curvature
`Lightlike.scalarCurvature`.

The proof:
- `u₁(p, p) = -Δu₀(p)` (`IsCoordMetric.heatCoeff_one_diag_eq_neg_laplacian`).
- Differentiating the order-zero transport equation `½ g^{ij} ∂ᵢs ∂ⱼu₀ = h u₀`, `h = Δs/4 + n/2`, once and twice at
  `p` gives `∂u₀(p) = 0` and `∂_a ∂_b u₀(p) = ½ ∂_a ∂_b h(p)`
  (`Lightlike.IsCoordMetric.transport_zero_laplacian_diag`), using `h(p) = 0`, `∂h(p) = 0`
  (`Lightlike.laplacian_pd_eq_zero`), `∂s(p) = 0` and `∂²s(p) = 2 g(p)` (`IsCoordMetric.worldFunction_jet_two`).
- So `-Δu₀(p) = ⅛ g^{ab} ∂_a ∂_b Δs(p) = ⅛ · 4/3 R(p)` (`Lightlike.sum_laplacian_pd_pd_eq_scalarCurvature`).

## References

* I. G. Avramidi, *Lectures in Quantum Gravity* (arXiv:2412.08690v3), §4.2.5, (4.79)–(4.98): `[A₁] = R/6`.
* S. Minakshisundaram, Å. Pleijel, *Some properties of the eigenfunctions of the Laplace-operator on Riemannian
  manifolds*, Canad. J. Math. 1 (1949) 242–256.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Lightlike

variable {n : ℕ} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U S : Set (Fin n → ℝ)} {s : (Fin n → ℝ) → ℝ}

/-- **The Laplacian of the zeroth transport coefficient at the diagonal is `-R/6`**: for a solution `w` of the
order-zero transport equation with `w(p) = 1`, along a world function with `∂s(p) = 0`, `∂²s(p) = 2 g(p)` and vanishing
transport coefficient at `p`. -/
theorem IsCoordMetric.transport_zero_laplacian_diag (hg : IsCoordMetric g U) (hS : IsOpen S) (hSU : S ⊆ U)
    (hs : ContDiffOn ℝ ∞ s S) (heik : ∀ y ∈ S, coordGradPair g s s y = 4 * s y) {w : (Fin n → ℝ) → ℝ}
    (hw : ContDiffOn ℝ ∞ w S)
    (htr : ∀ y ∈ S, coordGradPair g s w y / 2 + ((0 : ℕ) - (coordLaplacian g s y / 4 + n / 2)) * w y = -0)
    {p : Fin n → ℝ} (hp : p ∈ S) (hs1 : ∀ i, pd i s p = 0) (hs2 : ∀ i j, pd i (pd j s) p = 2 * g p i j)
    (hw0 : w p = 1) (hh0 : coordLaplacian g s p / 4 + n / 2 = 0) :
    coordLaplacian g w p = -(scalarCurvature g p / 6) := by
  have hpU := hSU hp
  have hgS : IsCoordMetric g S :=
    ⟨hS, fun y hy => hg.symm y (hSU hy), fun y hy => hg.isUnit_det y (hSU hy), fun i j => (hg.smooth i j).mono hSU⟩
  have hG : ∀ i j, ContDiffOn ℝ ∞ (fun z => (g z)⁻¹ i j) S := fun i j => (Regge.Conv3.cdo_inv g hg i j).mono hSU
  have hsi : ∀ i, ContDiffOn ℝ ∞ (pd i s) S := fun i => contDiffOn_pd hs hS i
  have hwi : ∀ i, ContDiffOn ℝ ∞ (pd i w) S := fun i => contDiffOn_pd hw hS i
  set h : (Fin n → ℝ) → ℝ := fun y => coordLaplacian g s y / 4 + n / 2 with hhdef
  have hh : ContDiffOn ℝ ∞ h S := (hgS.contDiffOn_coordLaplacian hs).div_const 4 |>.add contDiffOn_const
  set F : (Fin n → ℝ) → ℝ := fun y => 1 / 2 * (∑ i, ∑ j, (g y)⁻¹ i j * pd i s y * pd j w y) - h y * w y with hF
  have hF0 : EqOn F 0 S := fun y hy => by
    have := htr y hy
    simp only [coordGradPair, Nat.cast_zero] at this
    simp only [hF, hhdef, Pi.zero_apply]
    linarith
  have hGs : ∀ i j, ContDiffOn ℝ ∞ (fun y => (g y)⁻¹ i j * pd i s y) S := fun i j => (hG i j).mul (hsi i)
  have hT : ∀ i j, ContDiffOn ℝ ∞ (fun y => (g y)⁻¹ i j * pd i s y * pd j w y) S := fun i j =>
    (hGs i j).mul (hwi j)
  have hSum : ContDiffOn ℝ ∞ (fun y => ∑ i, ∑ j, (g y)⁻¹ i j * pd i s y * pd j w y) S :=
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => hT i j
  have hexp : ∀ L : List (Fin n), pdL L F p = 1 / 2 * (∑ i, ∑ j,
      ((splits L).map fun AB => pdL AB.1 (fun y => (g y)⁻¹ i j * pd i s y) p * pdL AB.2 (pd j w) p).sum) -
      ((splits L).map fun AB => pdL AB.1 h p * pdL AB.2 w p).sum := by
    intro L
    rw [hF, pdL_sub' (contDiffOn_const.mul hSum) (hh.mul hw) hS L p hp, pdL_const_mul hSum hS _ L p hp,
      pdL_sum _ (fun i _ => ContDiffOn.sum fun j _ => hT i j) hS L p hp, pdL_mul hh hw hS L p hp]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pdL_sum _ (fun j _ => hT i j) hS L p hp]
    exact Finset.sum_congr rfl fun j _ => pdL_mul (hGs i j) (hwi j) hS L p hp
  have hz : ∀ L : List (Fin n), pdL L F p = 0 := fun L => pdL_eq_zero_of_eqOn hS hF0 L p hp
  have hU := hg.isOpen
  -- the derivatives of `h`
  have hΔ : ContDiffOn ℝ ∞ (coordLaplacian g s) S := hgS.contDiffOn_coordLaplacian hs
  have hpdh : ∀ b, EqOn (pd b h) (fun y => 1 / 4 * pd b (coordLaplacian g s) y) S := fun b y hy => by
    have hd := differentiableAt_of_contDiffOn' hΔ hS hy
    rw [hhdef, show (fun y => coordLaplacian g s y / 4 + (n : ℝ) / 2) =
      fun y => 1 / 4 * coordLaplacian g s y + (n : ℝ) / 2 from funext fun y => by ring,
      Regge.Conv3.pd_add b (hd.const_mul (1 / 4 : ℝ)) (differentiableAt_const _), pd_const, add_zero,
      Regge.Conv3.pd_const_mul b _ hd]
  have hh1 : ∀ b, pd b h p = 0 := fun b => by
    rw [hpdh b hp]
    beta_reduce
    rw [laplacian_pd_eq_zero hg hS hSU hs heik hp hs1 hs2 b, mul_zero]
  have hh2 : ∀ a b, pd a (pd b h) p = 1 / 4 * pd a (pd b (coordLaplacian g s)) p := fun a b => by
    rw [pd_congr_on hS hp (hpdh b) a, Regge.Conv3.pd_const_mul a _
      (differentiableAt_of_contDiffOn' (contDiffOn_pd hΔ hS b) hS hp)]
  have hhp : h p = 0 := hh0
  -- the first derivatives of `w` vanish at `p`
  have hw1 : ∀ a, pd a w p = 0 := by
    intro a
    have E := hexp [a]
    rw [hz [a]] at E
    simp only [pdL_mul (hG _ _) (hsi _) hS _ p hp, splits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.cons_append, List.nil_append, pdL_nil, pdL_cons, hs1, hs2, hh1, hhp, hw0, mul_zero, zero_mul, add_zero,
      zero_add, mul_one] at E
    have hc := sum_inv_mul_metric' hg hpU (fun j => pd j w p) a 2
    have e : ∑ i, ∑ j, (g p)⁻¹ i j * (2 * g p a i) * pd j w p =
        ∑ x, ∑ y, (g p)⁻¹ x y * (2 * g p a x * pd y w p) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e, hc] at E
    linarith
  -- the second derivatives of `w` at `p`
  have hw2 : ∀ a b, pd a (pd b w) p = 1 / 8 * pd a (pd b (coordLaplacian g s)) p := by
    intro a b
    have E := hexp [a, b]
    rw [hz [a, b]] at E
    simp only [pdL_mul (hG _ _) (hsi _) hS _ p hp, splits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.cons_append, List.nil_append, pdL_nil, pdL_cons, hs1, hs2, hh1, hhp, hw0, hw1, mul_zero, zero_mul,
      add_zero, zero_add, mul_one] at E
    have hc1 := sum_inv_mul_metric' hg hpU (fun j => pd b (pd j w) p) a 2
    have hc2 := sum_inv_mul_metric' hg hpU (fun j => pd a (pd j w) p) b 2
    have e : ∑ i, ∑ j, ((g p)⁻¹ i j * (2 * g p a i) * pd b (pd j w) p +
        (g p)⁻¹ i j * (2 * g p b i) * pd a (pd j w) p) =
        ∑ x, ∑ y, (g p)⁻¹ x y * (2 * g p a x * pd b (pd y w) p) +
          ∑ x, ∑ y, (g p)⁻¹ x y * (2 * g p b x * pd a (pd y w) p) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, hc1, hc2, hh2] at E
    have hcomm : pd b (pd a w) p = pd a (pd b w) p := pd_pd_comm hw hS hp b a
    rw [hcomm] at E
    linarith
  -- the Laplacian of `w` at `p`
  rw [laplacian_eq_explicit hg hS hSU hw hp]
  simp only [hw1, mul_zero, Finset.sum_const_zero, sub_zero, hw2]
  have hR := sum_laplacian_pd_pd_eq_scalarCurvature hg hS hSU hs heik hp hs1 hs2
  have e : ∑ i, ∑ j, (g p)⁻¹ i j * (1 / 8 * pd i (pd j (coordLaplacian g s)) p) =
      1 / 8 * ∑ i, ∑ j, (g p)⁻¹ i j * pd i (pd j (coordLaplacian g s)) p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, hR]
  ring

/-- **The first heat-kernel coefficient at the diagonal is `R/6`**: for a world function in the pairing form
`σ(p, y) = g_p(V(p, y), V(p, y))` with `V(p, p) = 0`, `D_y V(p, p) = id`, solving the eikonal equation, and coefficients
with `u₀(p, p) = 1` solving the transport equations to order one, `u₁(p, p) = R(p)/6`. -/
theorem IsCoordMetric.heatCoeff_one_diag (hg : IsCoordMetric g U)
    {Ω : Set ((Fin n → ℝ) × (Fin n → ℝ))} {σ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ}
    {u : ℕ → (Fin n → ℝ) × (Fin n → ℝ) → ℝ} {V : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ)}
    (hΩ : IsOpen Ω) (hΩU : ∀ q ∈ Ω, q.2 ∈ U) (hσs : ContDiffOn ℝ ∞ σ Ω) (hus : ∀ k, ContDiffOn ℝ ∞ (u k) Ω)
    (heik : ∀ q ∈ Ω, coordGradPair g (fun y => σ (q.1, y)) (fun y => σ (q.1, y)) q.2 = 4 * σ q)
    (hVs : ContDiffOn ℝ ∞ V Ω) {p : Fin n → ℝ} (hp : (p, p) ∈ Ω)
    (hV0 : V (p, p) = 0) (hVd : HasFDerivAt (fun y => V (p, y)) (ContinuousLinearMap.id ℝ (Fin n → ℝ)) p)
    (hσV : ∀ q ∈ Ω, σ q = Geodesic.pairing g q.1 (V q) (V q)) (hu0 : u 0 (p, p) = 1)
    (htr : IsTransport g {y | (p, y) ∈ Ω} (fun y => σ (p, y)) (fun k y => u k (p, y)) 1) :
    u 1 (p, p) = scalarCurvature g p / 6 := by
  rw [hg.heatCoeff_one_diag_eq_neg_laplacian hΩ hΩU hVs hp hV0 hVd hσV htr]
  set S : Set (Fin n → ℝ) := {y | (p, y) ∈ Ω} with hSdef
  have hS : IsOpen S := hΩ.preimage (continuous_const.prodMk continuous_id)
  have hpS : p ∈ S := hp
  have hpU : p ∈ U := hΩU _ hp
  have hSU : S ⊆ U := fun y hy => hΩU _ hy
  have hsl : ∀ {F : (Fin n → ℝ) × (Fin n → ℝ) → ℝ}, ContDiffOn ℝ ∞ F Ω → ContDiffOn ℝ ∞ (fun y => F (p, y)) S :=
    fun hF => hF.comp (contDiffOn_const.prodMk contDiffOn_id) fun y hy => hy
  have hV' : ContDiffOn ℝ ∞ (fun y => V (p, y)) S := hVs.comp (contDiffOn_const.prodMk contDiffOn_id) fun y hy => hy
  obtain ⟨hs1, hs2⟩ := hg.worldFunction_jet_two hS hpS hpU hV' hV0 hVd (s := fun y => σ (p, y))
    fun y hy => hσV _ hy
  -- the transport coefficient vanishes at `p`
  have hU' : IsOpen (U ∩ S) := hg.isOpen.inter hS
  have hg' : IsCoordMetric g (U ∩ S) := hg.mono hU' inter_subset_left
  have hVa : ∀ a, ContDiffOn ℝ ∞ (fun y => V (p, y) a) (U ∩ S) := fun a =>
    ((contDiffOn_pi.1 hV') a).mono inter_subset_right
  have hcoef := hg'.transportCoeff_diag ⟨hpU, hpS⟩ hVa hV0 hVd
  have hsP : (fun y => σ (p, y)) =ᶠ[𝓝 p] fun y => ∑ a, ∑ b, V (p, y) a * (g p a b * V (p, y) b) := by
    filter_upwards [hS.mem_nhds hpS] with y hy
    rw [hσV _ hy]
    rfl
  rw [← coordLaplacian_congr_of_eventuallyEq hsP] at hcoef
  have hw := hg.transport_zero_laplacian_diag hS hSU (hsl hσs) (fun y hy => heik (p, y) hy) (hsl (hus 0))
    (fun y hy => by simpa using htr 0 (Nat.zero_le 1) y hy) hpS hs1 hs2 hu0 hcoef
  rw [hw]
  ring

/-- **The heat-kernel coefficients of a chart, with `u₁ = R/6` on the diagonal**: the data of
`Lightlike.exists_heatCoeffs` at `x` satisfy `u₁(p, p) = R(p)/6` at every diagonal point `(p, p)` of their domain. -/
theorem IsCoordMetric.exists_heatCoeffs_one_diag (hg : IsCoordMetric g U) {x : Fin n → ℝ} (hx : x ∈ U) :
    ∃ (Ω : Set ((Fin n → ℝ) × (Fin n → ℝ))) (σ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
      (u : ℕ → (Fin n → ℝ) × (Fin n → ℝ) → ℝ),
      IsOpen Ω ∧ (x, x) ∈ Ω ∧ (∀ q ∈ Ω, q.2 ∈ U) ∧ ContDiffOn ℝ ∞ σ Ω ∧ (∀ k, ContDiffOn ℝ ∞ (u k) Ω) ∧
      (∀ q ∈ Ω, coordGradPair g (fun y => σ (q.1, y)) (fun y => σ (q.1, y)) q.2 = 4 * σ q) ∧
      (∀ p, (p, p) ∈ Ω → σ (p, p) = 0 ∧ u 0 (p, p) = 1 ∧ u 1 (p, p) = scalarCurvature g p / 6) ∧
      ∀ p N, IsTransport g {y | (p, y) ∈ Ω} (fun y => σ (p, y)) (fun k y => u k (p, y)) N := by
  obtain ⟨Ω, σ, u, hΩ, hxΩ, hΩU, hσs, hus, heik, ⟨V, hVs, hV, hσV⟩, h00, htr⟩ := exists_heatCoeffs hg hx
  refine ⟨Ω, σ, u, hΩ, hxΩ, hΩU, hσs, hus, heik, fun p hp => ⟨(h00 p hp).1, (h00 p hp).2, ?_⟩, htr⟩
  exact hg.heatCoeff_one_diag hΩ hΩU hσs hus heik hVs hp (hV p hp).1 (hV p hp).2 hσV (h00 p hp).2 (htr p 1)

end Lightlike
