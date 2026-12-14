import Lightlike.Regge.Linear3.SecondOrder

/-!
# The second-order expansion of the Regge action along an arbitrary smooth family

`regge_second_order` (`SecondOrder.lean`) expands the Regge action along the affine line of squared
lengths `ℓ² = ℓ₀² + ε a`. Here the line is replaced by an arbitrary family of squared lengths
`σ : ℝ → Finset V → ℝ`, `C³` in `ε` at every simplex with `σ 0 = ℓ₀²`, and the lengths are
`√(σ ε g)`. At a flat closed 3-complex the Regge action is then
`S(ε) = ε²/2 · Σ_e (σ_e'(0) / (2 ℓ₀_e)) δ_e'(0) + O(ε³)`
(`regge_second_order_family`), where `σ_e'(0) / (2 ℓ₀_e)` is the derivative of the length of `e`.
The proof is that of the affine case with `sqLine` replaced by `σ`: smoothness of the dihedral
angles from the `C³` dependence of the angle `Dsq` on squared lengths, persistence of
non-degeneracy by continuity, the derivative `dS = Σ_e δ_e dℓ_e` (Schläfli, in the form
`hasFDerivAt_reggeAction`), and the one-variable Taylor bound `taylor2_cubic`.

This is Christiansen, *On the linearization of Regge calculus*, Numer. Math. 119 (2011),
Proposition 3.2 (every smooth family of Regge metrics through the flat one), eq. (75) and its
consequence (81) `R(ε) = ε²/2 Σ_e θ_e'(0) ℓ_e'(0) + O(ε³)`, for a fixed closed complex.

## Main results

* `contDiffAt_dihedralAt_fam`: the dihedral angle is `C³` along the family.
* `contDiffAt_deficit_fam`: deficit angles are `C³` along the family.
* `eventually_lengthsNondeg_fam`: non-degeneracy persists for small `ε`.
* `hasDerivAt_reggeAction_fam`: `d/dε S = Σ_e ℓ_e' δ_e` near `0`.
* `regge_second_order_family`: the expansion.

**Limits.** A fixed (arbitrary) closed complex; the family is in squared lengths with `ℓ₀`
positive on every vertex pair (values off the edges of `K` do not enter and only normalise the
statement). The identification of `Σ_e ℓ_e' δ_e'` with the quadratic form of the paper (its
Theorem 3.3) and the limit as the mesh tends to zero are not claimed here.
-/

open Real Filter Topology Finset
namespace Lightlike.Regge.Linear3
open Lightlike.Regge Lightlike.Regge.Conv3 Lightlike.PR
open Lightlike.PR (Complex3)

variable {V : Type*} [DecidableEq V]

/-- **The dihedral angles are `C³` along a smooth family of squared lengths.** For non-degenerate
`ℓ₀`, squared lengths `σ ε g` that are `C³` in `ε` with `σ 0 g = ℓ₀ g ^ 2`, and the tetrahedron
`{p, q, r, s}`, the dihedral angle at `{p, q}` of the lengths `√(σ ε g)` is a `C³` function of `ε`
at `0`. -/
theorem contDiffAt_dihedralAt_fam {K : Complex3 V} {ℓ₀ : Finset V → ℝ} (hK : LengthsNondeg K ℓ₀)
    {σ : ℝ → Finset V → ℝ} (hσ : ∀ g, ContDiff ℝ 3 (fun ε => σ ε g))
    (hσ0 : ∀ g, σ 0 g = ℓ₀ g ^ 2) {p q r s : V} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) (ht : ({p, q, r, s} : Finset V) ∈ K.tets) :
    ContDiffAt ℝ 3 (fun ε => dihedralAt (fun g => √(σ ε g)) {p, q, r, s} {p, q}) 0 := by
  have hnd := hK.tetNondeg hpq hpr hps hqr hqs hrs ht
  have hpos : ∀ x y : V, x ≠ y → x ∈ ({p, q, r, s} : Finset V) → y ∈ ({p, q, r, s} : Finset V) →
      0 < ℓ₀ {x, y} := fun x y hxy hx hy =>
    (hK _ ht).1 _ (mem_powersetCard.mpr ⟨by simp [insert_subset_iff, hx, hy], card_pair hxy⟩)
  have hv : Valid ![ℓ₀ {p, q} ^ 2, ℓ₀ {p, r} ^ 2, ℓ₀ {q, r} ^ 2, ℓ₀ {p, s} ^ 2, ℓ₀ {q, s} ^ 2,
      ℓ₀ {r, s} ^ 2] := valid_of_tetNondeg (by
      have := hnd
      simp only [labLen, pair_comm r p] at this
      simpa using this)
  have hL0 : (fun ε : ℝ => (![σ ε {p, q}, σ ε {p, r}, σ ε {q, r}, σ ε {p, s}, σ ε {q, s},
      σ ε {r, s}] : Fin 6 → ℝ)) 0 =
      ![ℓ₀ {p, q} ^ 2, ℓ₀ {p, r} ^ 2, ℓ₀ {q, r} ^ 2, ℓ₀ {p, s} ^ 2, ℓ₀ {q, s} ^ 2,
        ℓ₀ {r, s} ^ 2] := by
    simp [hσ0]
  have hsm : ContDiff ℝ 3 (fun ε : ℝ => (![σ ε {p, q}, σ ε {p, r}, σ ε {q, r}, σ ε {p, s},
      σ ε {q, s}, σ ε {r, s}] : Fin 6 → ℝ)) := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i <;> simp <;> exact hσ _
  have hG : ContDiffAt ℝ 3 (fun ε : ℝ => Dsq ![σ ε {p, q}, σ ε {p, r}, σ ε {q, r}, σ ε {p, s},
      σ ε {q, s}, σ ε {r, s}]) 0 := by
    have h1 := contDiffAt_Dsq (L := (fun ε : ℝ => (![σ ε {p, q}, σ ε {p, r}, σ ε {q, r},
      σ ε {p, s}, σ ε {q, s}, σ ε {r, s}] : Fin 6 → ℝ)) 0) (by rw [hL0]; exact hv)
    exact ContDiffAt.comp (g := Dsq) 0 h1 hsm.contDiffAt
  refine hG.congr_of_eventuallyEq ?_
  have hev : ∀ x y : V, x ≠ y → x ∈ ({p, q, r, s} : Finset V) → y ∈ ({p, q, r, s} : Finset V) →
      ∀ᶠ ε : ℝ in 𝓝 0, 0 < σ ε {x, y} := fun x y hxy hx hy =>
    (hσ {x, y}).continuous.continuousAt.eventually
      (lt_mem_nhds (by show 0 < σ 0 {x, y}; rw [hσ0]; exact pow_pos (hpos x y hxy hx hy) 2))
  filter_upwards [hev p q hpq (by simp) (by simp), hev p r hpr (by simp) (by simp),
    hev q r hqr (by simp) (by simp), hev p s hps (by simp) (by simp),
    hev q s hqs (by simp) (by simp), hev r s hrs (by simp) (by simp)] with ε h1 h2 h3 h4 h5 h6
  have hne : √(σ ε {p, q}) ≠ 0 := (Real.sqrt_pos.2 h1).ne'
  rw [dihedralAt_eq _ hpq hpr hps hqr hqs hrs hne]
  exact dihedral_sqrt_eq h1 h2.le h3.le h4.le h5.le h6.le

/-- The dihedral angle of a tetrahedron of the star of an edge is `C³` along the family. -/
theorem contDiffAt_dihedralAt_star_fam {K : Complex3 V} {ℓ₀ : Finset V → ℝ}
    (hK : LengthsNondeg K ℓ₀) {σ : ℝ → Finset V → ℝ} (hσ : ∀ g, ContDiff ℝ 3 (fun ε => σ ε g))
    (hσ0 : ∀ g, σ 0 g = ℓ₀ g ^ 2) {e t : Finset V} (he : e ∈ K.edges) (ht : t ∈ star K e) :
    ContDiffAt ℝ 3 (fun ε => dihedralAt (fun g => √(σ ε g)) t e) 0 := by
  obtain ⟨htK, hse⟩ := mem_filter.1 ht
  obtain ⟨t', ht', hs', h2⟩ := Complex3.mem_edges.mp he
  obtain ⟨p, q, r, s, hpq, hpr, hps, hqr, hqs, hrs, rfl, rfl⟩ :=
    exists_label_edge (K.card_eq t htK) h2 hse
  exact contDiffAt_dihedralAt_fam hK hσ hσ0 hpq hpr hps hqr hqs hrs htK

/-- **The deficit angle of an edge is `C³` along a smooth family of squared lengths.** -/
theorem contDiffAt_deficit_fam {K : Complex3 V} {ℓ₀ : Finset V → ℝ} (hK : LengthsNondeg K ℓ₀)
    {σ : ℝ → Finset V → ℝ} (hσ : ∀ g, ContDiff ℝ 3 (fun ε => σ ε g))
    (hσ0 : ∀ g, σ 0 g = ℓ₀ g ^ 2) {e : Finset V} (he : e ∈ K.edges) :
    ContDiffAt ℝ 3 (fun ε => deficit K (fun g => √(σ ε g)) e) 0 := by
  unfold deficit angleSum
  exact contDiffAt_const.sub
    (ContDiffAt.sum fun t ht => contDiffAt_dihedralAt_star_fam hK hσ hσ0 he ht)

omit [DecidableEq V] in
/-- The length of an edge is `C³` along the family, at positive length. -/
theorem contDiffAt_sqrt_fam {ℓ₀ : Finset V → ℝ} {σ : ℝ → Finset V → ℝ}
    (hσ : ∀ g, ContDiff ℝ 3 (fun ε => σ ε g)) (hσ0 : ∀ g, σ 0 g = ℓ₀ g ^ 2) {e : Finset V}
    (he : 0 < ℓ₀ e) : ContDiffAt ℝ 3 (fun ε => √(σ ε e)) 0 := by
  have h : σ 0 e ≠ 0 := by rw [hσ0]; exact (pow_pos he 2).ne'
  exact (Real.contDiffAt_sqrt h).comp 0 (hσ e).contDiffAt

omit [DecidableEq V] in
/-- At `ε = 0` the lengths of the family are the base lengths where these are positive. -/
theorem sqrt_fam_zero {ℓ₀ : Finset V → ℝ} {σ : ℝ → Finset V → ℝ} (hσ0 : ∀ g, σ 0 g = ℓ₀ g ^ 2)
    {g : Finset V} (hg : 0 < ℓ₀ g) : √(σ 0 g) = ℓ₀ g := by
  rw [hσ0, Real.sqrt_sq hg.le]

/-- **Non-degeneracy persists along a smooth family of squared lengths.** -/
theorem eventually_lengthsNondeg_fam {K : Complex3 V} {ℓ₀ : Finset V → ℝ}
    (hK : LengthsNondeg K ℓ₀) {σ : ℝ → Finset V → ℝ} (hσ : ∀ g, ContDiff ℝ 3 (fun ε => σ ε g))
    (hσ0 : ∀ g, σ 0 g = ℓ₀ g ^ 2) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), LengthsNondeg K (fun g => √(σ ε g)) := by
  unfold LengthsNondeg
  rw [eventually_all_finset]
  intro t ht
  obtain ⟨h1, h2, h3⟩ := hK t ht
  have hc : ∀ g, Continuous (fun ε => √(σ ε g)) := fun g => (hσ g).continuous.sqrt
  refine eventually_and.2 ⟨?_, eventually_and.2 ⟨?_, ?_⟩⟩
  · rw [eventually_all_finset]
    intro g hg
    exact (hc g).continuousAt.eventually (lt_mem_nhds (by
      show 0 < √(σ 0 g)
      rw [sqrt_fam_zero hσ0 (h1 g hg)]; exact h1 g hg))
  · rw [eventually_all_finset]
    intro f hf
    have hcf : Continuous (fun ε => triH (fun g => √(σ ε g)) f) := by
      unfold triH
      have := hc
      fun_prop
    refine hcf.continuousAt.eventually (lt_mem_nhds ?_)
    obtain ⟨hft, hf3⟩ := mem_powersetCard.mp hf
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hf3
    have e : ∀ u v : V, u ∈ ({x, y, z} : Finset V) → v ∈ ({x, y, z} : Finset V) → u ≠ v →
        √(σ 0 {u, v}) = ℓ₀ {u, v} := fun u v hu hv huv =>
      sqrt_fam_zero hσ0 (h1 _ (mem_powersetCard.mpr ⟨by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl <;> [exact hft hu; exact hft hv], card_pair huv⟩))
    show 0 < triH (fun g => √(σ 0 g)) {x, y, z}
    rw [triH_eq _ hxy hxz hyz]
    simp only [e x y (by simp) (by simp) hxy, e y z (by simp) (by simp) hyz,
      e z x (by simp) (by simp) hxz.symm]
    rw [← triH_eq _ hxy hxz hyz]
    exact h2 _ hf
  · have hct : Continuous (fun ε => tetV2 (fun g => √(σ ε g)) t) := by
      unfold tetV2
      have := hc
      fun_prop
    refine hct.continuousAt.eventually (lt_mem_nhds ?_)
    obtain ⟨p, q, r, s, hpq, hpr, hps, hqr, hqs, hrs, rfl⟩ := exists_label (K := K) ht
    have e : ∀ u v : V, u ∈ ({p, q, r, s} : Finset V) → v ∈ ({p, q, r, s} : Finset V) → u ≠ v →
        √(σ 0 {u, v}) = ℓ₀ {u, v} := fun u v hu hv huv =>
      sqrt_fam_zero hσ0 (h1 _ (mem_powersetCard.mpr ⟨by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption, card_pair huv⟩))
    show 0 < tetV2 (fun g => √(σ 0 g)) {p, q, r, s}
    rw [tetV2_eq _ hpq hpr hps hqr hqs hrs]
    simp only [e p q (by simp) (by simp) hpq, e q r (by simp) (by simp) hqr,
      e r p (by simp) (by simp) hpr.symm, e r s (by simp) (by simp) hrs,
      e p s (by simp) (by simp) hps, e q s (by simp) (by simp) hqs]
    rw [← tetV2_eq _ hpq hpr hps hqr hqs hrs]
    exact h3

section Derivative

variable [Fintype V]

omit [DecidableEq V] [Fintype V] in
/-- Where all squared lengths are positive the family of lengths `√(σ ε g)` is differentiable in
`ε`, with derivative `σ_g'(ε) / (2 √(σ ε g))`. -/
theorem hasDerivAt_sqrt_fam {σ : ℝ → Finset V → ℝ} (hσ : ∀ g, ContDiff ℝ 3 (fun ε => σ ε g))
    {ε : ℝ} (h : ∀ g, 0 < σ ε g) :
    HasDerivAt (fun ε g => √(σ ε g))
      (fun g => deriv (fun ε => σ ε g) ε / (2 * √(σ ε g))) ε := by
  rw [hasDerivAt_pi]
  intro g
  have h1 : HasDerivAt (fun ε => σ ε g) (deriv (fun ε => σ ε g) ε) ε :=
    (((hσ g).differentiable (by norm_num)) ε).hasDerivAt
  exact h1.sqrt (h g).ne'

/-- **The derivative of the Regge action along a smooth family** at non-degenerate lengths:
`Σ_e ℓ_e' δ_e` for a closed complex, with `ℓ_e' = σ_e' / (2 √σ_e)`. -/
theorem hasDerivAt_reggeAction_fam {K : Complex3 V} {σ : ℝ → Finset V → ℝ}
    (hσ : ∀ g, ContDiff ℝ 3 (fun ε => σ ε g)) {ε : ℝ} (hclosed : bdryTris K = ∅)
    (hpos : ∀ g, 0 < σ ε g) (hK : LengthsNondeg K (fun g => √(σ ε g))) :
    HasDerivAt (fun ε => reggeAction K (fun g => √(σ ε g)))
      (∑ e ∈ K.edges, deriv (fun ε => σ ε e) ε / (2 * √(σ ε e)) *
        deficit K (fun g => √(σ ε g)) e) ε := by
  have h1 := (hasFDerivAt_reggeAction hK).comp_hasDerivAt ε (hasDerivAt_sqrt_fam hσ hpos)
  refine h1.congr_deriv ?_
  rw [reggeGradient_apply, intEdges_of_bdryTris_eq_empty hclosed]
  simp [bdryEdges, hclosed]

/-- **The second-order expansion of the Regge action at a flat closed complex, along an arbitrary
smooth family.** Let `K` be a closed 3-complex with non-degenerate lengths `ℓ₀` at which every
deficit angle vanishes, and let the squared lengths `σ ε g` be `C³` in `ε` with `σ 0 = ℓ₀²`. Then
the Regge action of the lengths `√(σ ε g)` is
`ε² / 2 · Σ_e (σ_e'(0) / (2 ℓ₀_e)) δ_e'(0) + O(ε³)`, where `δ_e'(0)` is the derivative of the
deficit angle of `e` along the family (Christiansen 2011, Proposition 3.2, eq. (81)). -/
theorem regge_second_order_family {K : Complex3 V} {ℓ₀ : Finset V → ℝ} (hclosed : bdryTris K = ∅)
    (hpos : ∀ g, 0 < ℓ₀ g) (hK : LengthsNondeg K ℓ₀)
    (hflat : ∀ e ∈ K.edges, deficit K ℓ₀ e = 0) {σ : ℝ → Finset V → ℝ}
    (hσ : ∀ g, ContDiff ℝ 3 (fun ε => σ ε g)) (hσ0 : ∀ g, σ 0 g = ℓ₀ g ^ 2) :
    ∃ M r : ℝ, 0 < r ∧ ∀ ε : ℝ, |ε| ≤ r →
      |reggeAction K (fun g => √(σ ε g)) -
        ε ^ 2 / 2 * ∑ e ∈ K.edges, deriv (fun ε => σ ε e) 0 / (2 * ℓ₀ e) *
          deriv (fun ε => deficit K (fun g => √(σ ε g)) e) 0| ≤ M * |ε| ^ 3 := by
  set F : ℝ → ℝ := fun ε => reggeAction K (fun g => √(σ ε g)) with hF
  set G : ℝ → ℝ := fun ε => ∑ e ∈ K.edges, deriv (fun ε => σ ε e) ε / (2 * √(σ ε e)) *
    deficit K (fun g => √(σ ε g)) e with hG
  have hL0 : (fun g => √(σ 0 g)) = ℓ₀ := funext fun g => sqrt_fam_zero hσ0 (hpos g)
  -- smoothness
  have hFs : ContDiffAt ℝ 3 F 0 := by
    have : F = fun ε => ∑ e ∈ K.edges, √(σ ε e) * deficit K (fun g => √(σ ε g)) e := by
      funext ε; exact reggeAction_of_bdryTris_eq_empty hclosed _
    rw [this]
    exact ContDiffAt.sum fun e he =>
      (contDiffAt_sqrt_fam hσ hσ0 (hpos e)).mul (contDiffAt_deficit_fam hK hσ hσ0 he)
  have hδ0 : ∀ e ∈ K.edges, deficit K (fun g => √(σ 0 g)) e = 0 := fun e he => by
    rw [hL0]; exact hflat e he
  have hF0 : F 0 = 0 := by
    simp only [hF]
    rw [reggeAction_of_bdryTris_eq_empty hclosed]
    exact sum_eq_zero fun e he => by rw [hδ0 e he, mul_zero]
  -- derivative of `F` near `0`
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ g, 0 < σ ε g := by
    rw [eventually_all]
    intro g
    exact (hσ g).continuous.continuousAt.eventually
      (lt_mem_nhds (by show 0 < σ 0 g; rw [hσ0]; exact pow_pos (hpos g) 2))
  have hFG : ∀ᶠ ε in 𝓝 (0 : ℝ), HasDerivAt F (G ε) ε := by
    filter_upwards [hev, eventually_lengthsNondeg_fam hK hσ hσ0] with ε h1 h2
    exact hasDerivAt_reggeAction_fam hσ hclosed h1 h2
  have hdF : deriv F =ᶠ[𝓝 0] G := hFG.mono fun ε h => h.deriv
  have h1 : deriv F 0 = 0 := by
    rw [hdF.eq_of_nhds]
    simp only [hG]
    exact sum_eq_zero fun e he => by rw [hδ0 e he, mul_zero]
  -- derivative of `G` at `0`
  have hd2 : deriv (deriv F) 0 = deriv G 0 := hdF.deriv_eq
  have hlen : ∀ e, DifferentiableAt ℝ (fun ε => √(σ ε e)) 0 := fun e =>
    ((contDiffAt_sqrt_fam hσ hσ0 (hpos e)).differentiableAt (by norm_num))
  have hdel : ∀ e ∈ K.edges, DifferentiableAt ℝ (fun ε => deficit K (fun g => √(σ ε g)) e) 0 :=
    fun e he => (contDiffAt_deficit_fam hK hσ hσ0 he).differentiableAt (by norm_num)
  have hl0 : ∀ e : Finset V, √(σ 0 e) ≠ 0 := fun e => by
    rw [sqrt_fam_zero hσ0 (hpos e)]; exact (hpos e).ne'
  have hdσ : ∀ e, DifferentiableAt ℝ (fun ε => deriv (fun ε => σ ε e) ε) 0 := fun e => by
    have h : ContDiff ℝ 2 (deriv fun ε => σ ε e) := (hσ e).deriv'
    exact (h.differentiable (by norm_num)) 0
  have hprod : ∀ e ∈ K.edges, HasDerivAt
      (fun ε => deriv (fun ε => σ ε e) ε / (2 * √(σ ε e)) * deficit K (fun g => √(σ ε g)) e)
      (deriv (fun ε => σ ε e) 0 / (2 * ℓ₀ e) *
          deriv (fun ε => deficit K (fun g => √(σ ε g)) e) 0 +
        deriv (fun ε => deriv (fun ε => σ ε e) ε / (2 * √(σ ε e))) 0 *
          deficit K (fun g => √(σ 0 g)) e) 0 := by
    intro e he
    have hq : DifferentiableAt ℝ (fun ε => deriv (fun ε => σ ε e) ε / (2 * √(σ ε e))) 0 :=
      (hdσ e).div ((differentiableAt_const _).mul (hlen e)) (by simpa using hl0 e)
    have := hq.hasDerivAt.mul (hdel e he).hasDerivAt
    convert this using 1
    simp only [sqrt_fam_zero hσ0 (hpos e)]
    ring
  have hdg : deriv G 0 = ∑ e ∈ K.edges, deriv (fun ε => σ ε e) 0 / (2 * ℓ₀ e) *
      deriv (fun ε => deficit K (fun g => √(σ ε g)) e) 0 := by
    have := HasDerivAt.sum (u := K.edges) (A := fun e ε => deriv (fun ε => σ ε e) ε /
      (2 * √(σ ε e)) * deficit K (fun g => √(σ ε g)) e) hprod
    have h2 := this.deriv
    simp only [hG]
    rw [show (fun ε => ∑ e ∈ K.edges, deriv (fun ε => σ ε e) ε / (2 * √(σ ε e)) *
        deficit K (fun g => √(σ ε g)) e) =
      ∑ e ∈ K.edges, fun ε => deriv (fun ε => σ ε e) ε / (2 * √(σ ε e)) *
        deficit K (fun g => √(σ ε g)) e from by funext ε; simp]
    rw [h2]
    exact sum_congr rfl fun e he => by rw [hδ0 e he, mul_zero, add_zero]
  obtain ⟨M, r, hr, hb⟩ := taylor2_cubic hFs hF0 h1
  refine ⟨M, r, hr, fun ε hε => ?_⟩
  have := hb ε hε
  rw [hd2, hdg] at this
  convert this using 3
  ring

/-- **The affine case is a special case.** The line of squared lengths `ℓ₀² + ε a` is a smooth
family with `σ_e' = a_e`, so `regge_second_order` follows from `regge_second_order_family`. -/
theorem regge_second_order_of_family {K : Complex3 V} {ℓ₀ : Finset V → ℝ}
    (hclosed : bdryTris K = ∅) (hpos : ∀ g, 0 < ℓ₀ g) (hK : LengthsNondeg K ℓ₀)
    (hflat : ∀ e ∈ K.edges, deficit K ℓ₀ e = 0) (a : Finset V → ℝ) :
    ∃ M r : ℝ, 0 < r ∧ ∀ ε : ℝ, |ε| ≤ r →
      |reggeAction K (lenLine ℓ₀ a ε) -
        ε ^ 2 / 2 * ∑ e ∈ K.edges, a e / (2 * ℓ₀ e) *
          deriv (fun ε => deficit K (lenLine ℓ₀ a ε) e) 0| ≤ M * |ε| ^ 3 := by
  have hσ : ∀ g, ContDiff ℝ 3 (fun ε => sqLine ℓ₀ a ε g) := fun g => by unfold sqLine; fun_prop
  have hσ0 : ∀ g, sqLine ℓ₀ a 0 g = ℓ₀ g ^ 2 := fun g => by simp [sqLine]
  have hd : ∀ e, deriv (fun ε => sqLine ℓ₀ a ε e) 0 = a e := fun e => by simp [sqLine]
  obtain ⟨M, r, hr, h⟩ := regge_second_order_family hclosed hpos hK hflat hσ hσ0
  refine ⟨M, r, hr, fun ε hε => ?_⟩
  have := h ε hε
  simp only [hd] at this
  exact this

end Derivative

end Lightlike.Regge.Linear3
