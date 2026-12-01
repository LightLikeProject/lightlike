import Mathlib
import Lightlike.Geometry.HeatKernel.HeatTraceAssembly
import Lightlike.Geometry.HeatKernel.LeviKernelJointSmooth

/-!
# The heat trace of a compact Riemannian manifold and its small-time expansion

For a non-empty compact, Hausdorff, second-countable smooth manifold `M` without boundary, modelled on `ℝⁿ` with
`n > 0`, and a smooth Riemannian metric `g` (`Lightlike.Riemannian.heatTrace_hasHeatExpansion`):

* **the spectrum**: `L²(M, vol_g)` has an orthonormal basis `(b_k)_{k ∈ ℕ}` of eigenfunctions of the Laplace–Beltrami
  operator. Each `b_k` has a smooth representative `φ_k` (real and imaginary parts `C^∞`) with `Δ_g φ_k = λ_k φ_k`,
  and the eigenvalues, counted with multiplicity, form a sequence `0 = λ₀ ≤ λ₁ ≤ … → ∞`;
* **the heat trace** `Θ(t) = ∑_k e^{-tλ_k}` converges for every `t > 0`;
* **the heat kernel** `K(t, x, y) = ∑_k e^{-tλ_k} (Re φ_k(x) Re φ_k(y) + Im φ_k(x) Im φ_k(y))` converges for every
  `t > 0`, is smooth on `(0, ∞) × M × M`, and on `(0, 1)` it is the Levi kernel of every parametrix atlas;
* **the small-time expansion**: `Θ(t) = ∑_{k<K} a_k t^{k - n/2} + O(t^{K - n/2})` as `t → 0⁺` for every `K`
  (`Lightlike.Geometry.HeatTraceExpansion.HasHeatExpansion`). Here `a_k = (4π)^{-n/2} ∫_M u_k(x, x) dvol_g` for the
  Minakshisundaram–Pleijel coefficients `u_k` of any parametrix atlas of order `≥ k`. In particular
  `a₀ = (4π)^{-n/2} vol_g(M)` and `a₁ = (4π)^{-n/2} ∫_M R/6 dvol_g`, `R` the scalar curvature of the Levi-Civita
  connection.

## The hypotheses `[Nonempty M]` and `0 < n`

These two hypotheses are the only additions to the GE8 m1 statement. Without them the statement is false:
- `n = 0`: a compact `0`-dimensional manifold is finite, so `L²(M)` is finite-dimensional and there is no infinite
  sequence of eigenvalues tending to `∞`.
- `M = ∅`: `L²(M) = 0` has no eigenvalue, so there is no `λ₀ = 0`.

In the proof:
- `[Nonempty M]` gives `λ₀ = 0`: the constant `1` is a non-zero eigenfunction of every `P_t`
  (`ParametrixAtlas.solOp_one`, `ParametrixAtlas.exists_lam_eq_zero`).
- `0 < n` makes the spectrum infinite: a finite eigenbasis would bound `Θ`, while `Θ(t) ~ (4πt)^{-n/2} vol_g(M) → ∞`
  (`Riemannian.exists_laplace_spectrum_heatExpansion`).

## Proof

The construction is in `Lightlike/Geometry/HeatKernel`.
- The Levi kernel of a parametrix atlas solves the heat equation, is unique, symmetric, a semigroup, and has the
  diagonal expansion.
- The heat operator `P_t` on `L²(M)` is compact, self-adjoint and positive; its eigenbasis diagonalizes the semigroup
  and consists of Laplace eigenfunctions.
- Mercer's theorem gives `Θ = ∫ K(t, x, x)`, and the diagonal expansion integrates to the heat expansion, with
  `u₁(x, x) = R(x)/6`.
- The eigenfunction series of `K` is smooth by termwise differentiation.

## References

* S. Minakshisundaram, Å. Pleijel, *Some properties of the eigenfunctions of the Laplace-operator on Riemannian
  manifolds*, Canad. J. Math. 1 (1949) 242–256.
* Liu Bo, *Note on Global Analysis on Manifolds*, Theorem 3.2.6, (3.2.14)–(3.2.16).
* I. G. Avramidi, *Lectures in Quantum Gravity* (arXiv:2412.08690v3), §4.2.5, (4.74)–(4.98).
* A. Gheondea, *Mercer's theorem* (arXiv:2512.06475), Theorem 4.16.
-/

open Set Filter MeasureTheory Manifold Topology
open scoped ContDiff

noncomputable section

namespace Lightlike.Riemannian

open Geometry.HeatTraceExpansion

/-- **The heat trace expansion of a compact Riemannian manifold** (Minakshisundaram–Pleijel), with the eigenvalues of
the Laplace–Beltrami operator counted with multiplicity, `a₀ = (4π)^{-n/2} vol_g(M)`, `a₁ = (4π)^{-n/2} ∫_M R/6`, and
the heat kernel smooth on `(0, ∞) × M × M`. -/
theorem heatTrace_hasHeatExpansion {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M] [Nonempty M] (hn : 0 < n)
    (hR : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℝ) ∞ (Fin n → ℝ) (fun x : M => TangentSpace 𝓘(ℝ, Fin n → ℝ) x)) :
    ∃ (ev : ℕ → ℝ) (b : HilbertBasis ℕ ℂ (Lp ℂ 2 (NondegMetric.ofRiemannian hR).volumeMeasure))
      (φ : ℕ → C(M, ℂ)),
      -- the spectrum
      ev 0 = 0 ∧ Monotone ev ∧ Tendsto ev atTop atTop ∧
      (∀ k, (b k : M → ℂ) =ᵐ[(NondegMetric.ofRiemannian hR).volumeMeasure] φ k ∧
        ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ∞ (fun x => (φ k x).re) ∧
        ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ∞ (fun x => (φ k x).im) ∧
        ∀ x, (NondegMetric.ofRiemannian hR).laplaceBeltrami (fun x => (φ k x).re) x = ev k * (φ k x).re ∧
          (NondegMetric.ofRiemannian hR).laplaceBeltrami (fun x => (φ k x).im) x = ev k * (φ k x).im) ∧
      -- the heat trace converges
      (∀ t > 0, Summable fun k => Real.exp (-t * ev k)) ∧
      -- the heat kernel is smooth
      (∃ K : ℝ → M → M → ℝ,
        ContMDiffOn (𝓘(ℝ).prod (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, Fin n → ℝ))) 𝓘(ℝ) ∞
          (fun P : ℝ × M × M => K P.1 P.2.1 P.2.2) (Ioi 0 ×ˢ univ) ∧
        (∀ t > 0, ∀ x y, HasSum (fun k => Real.exp (-t * ev k) *
          ((φ k x).re * (φ k y).re + (φ k x).im * (φ k y).im)) (K t x y)) ∧
        ∀ (N : ℕ) (A : ParametrixAtlas hR N), (n : ℝ) / 2 + 2 ≤ N →
          ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x y, K t x y = A.leviKernel t x y) ∧
      -- the small-time expansion
      ∃ a : ℕ → ℝ,
        a 0 = (4 * Real.pi) ^ (-(n : ℝ) / 2) * (NondegMetric.ofRiemannian hR).volumeMeasure.real univ ∧
        a 1 = (4 * Real.pi) ^ (-(n : ℝ) / 2) * ∫ x, (leviCivita (NondegMetric.ofRiemannian hR)).scalarCurvatureAt
          (NondegMetric.ofRiemannian hR) x / 6 ∂(NondegMetric.ofRiemannian hR).volumeMeasure ∧
        (∀ (N : ℕ) (A : ParametrixAtlas hR N), (n : ℝ) / 2 + 2 ≤ N → ∀ k ≤ N,
          a k = (4 * Real.pi) ^ (-(n : ℝ) / 2) *
            ∫ x, A.diagCoeff k x ∂(NondegMetric.ofRiemannian hR).volumeMeasure) ∧
        ∀ K, HasHeatExpansion (heatTrace ev fun _ => 1) n a K := by
  have : IsManifold 𝓘(ℝ, Fin n → ℝ) 2 M := IsManifold.of_le (n := ∞) (by norm_num)
  have := (NondegMetric.ofRiemannian hR).isFiniteMeasure_volumeMeasure
  obtain ⟨ev, b, hev0, hmono, htend, hφ, hsumm, hPt, a, ha0, ha1, hatlas, hexp⟩ :=
    exists_laplace_spectrum_heatExpansion hR hn
  choose φ hbφ hφ2 using hφ
  have hlam0 : ∀ k, 0 ≤ ev k := fun k => hev0 ▸ hmono (Nat.zero_le k)
  have hN0 : (n : ℝ) / 2 + 2 ≤ ((n + 3 : ℕ) : ℝ) := by
    push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  obtain ⟨A₀⟩ := exists_parametrixAtlas hR (n + 3)
  have hPt₀ := hPt (n + 3) A₀ hN0
  have h12 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- the eigenfunctions are smooth
  have hsmooth : ∀ k (u : M → ℝ), Continuous u → (∀ x, A₀.solOp (1 / 2) u x = Real.exp (-(1 / 2) * ev k) * u x) →
      ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) ∞ u := fun k u hu hSu => by
    have hu_eq : u = fun x => Real.exp ((1 / 2) * ev k) * A₀.solOp (1 / 2) u x := funext fun x => by
      rw [hSu x, ← mul_assoc, ← Real.exp_add, show 1 / 2 * ev k + -(1 / 2) * ev k = 0 by ring, Real.exp_zero,
        one_mul]
    rw [hu_eq]
    exact contMDiff_const.mul (A₀.contMDiff_solOp hN0 h12 hu)
  have hS := fun k => A₀.solOp_eigen_of_heatOp hN0 (hPt₀ k) (hbφ k)
  -- the series converges for every `t > 0`
  have hser : ∀ t > 0, ∀ x y, Summable fun k => Real.exp (-t * ev k) *
      ((φ k x).re * (φ k y).re + (φ k x).im * (φ k y).im) := by
    intro t ht x y
    set s : ℝ := min t 1 / 4 with hs
    have hs01 : s ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by
      have := min_le_right t 1; rw [hs]; linarith⟩
    obtain ⟨B, hB0, hB⟩ := A₀.eigen_sup_bound hN0 hs01
    have hφB : ∀ k z, ‖φ k z‖ ≤ B * Real.exp (s * ev k) := fun k =>
      hB (b k) (ev k) (φ k) (b.orthonormal.1 k) (hPt₀ k) (hbφ k)
    have hts : 0 < t - 2 * s := by
      have := min_le_left t 1; rw [hs]; linarith
    refine Summable.of_norm_bounded ((hsumm _ hts).mul_left (2 * B ^ 2)) fun k => ?_
    have hx := hφB k x
    have hy := hφB k y
    have hre : ∀ z : ℂ, |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm
    have him : ∀ z : ℂ, |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm
    have hE : 0 ≤ Real.exp (s * ev k) := (Real.exp_pos _).le
    have hprod : |(φ k x).re * (φ k y).re + (φ k x).im * (φ k y).im| ≤
        2 * ((B * Real.exp (s * ev k)) * (B * Real.exp (s * ev k))) := by
      have h1 : |(φ k x).re * (φ k y).re| ≤ (B * Real.exp (s * ev k)) * (B * Real.exp (s * ev k)) := by
        rw [abs_mul]; exact mul_le_mul ((hre _).trans hx) ((hre _).trans hy) (abs_nonneg _) (by positivity)
      have h2 : |(φ k x).im * (φ k y).im| ≤ (B * Real.exp (s * ev k)) * (B * Real.exp (s * ev k)) := by
        rw [abs_mul]; exact mul_le_mul ((him _).trans hx) ((him _).trans hy) (abs_nonneg _) (by positivity)
      exact (abs_add_le _ _).trans (by linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-t * ev k) * |(φ k x).re * (φ k y).re + (φ k x).im * (φ k y).im|
        ≤ Real.exp (-t * ev k) * (2 * ((B * Real.exp (s * ev k)) * (B * Real.exp (s * ev k)))) :=
          mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
      _ = 2 * B ^ 2 * Real.exp (-(t - 2 * s) * ev k) := by
          rw [show -(t - 2 * s) * ev k = -t * ev k + s * ev k + s * ev k by ring, Real.exp_add, Real.exp_add]
          ring
  refine ⟨ev, b, φ, hev0, hmono, htend, fun k => ⟨hbφ k, ?_, ?_, (hφ2 k).2.2⟩, hsumm,
    ⟨ParametrixAtlas.eigenSeries ev φ, A₀.contMDiffOn_eigenSeries hN0 b ev hlam0 hPt₀ φ hbφ hsumm,
      fun t ht x y => (hser t ht x y).hasSum, fun N A hN t ht x y => ?_⟩, a, ha0, ha1,
    fun N A hN k hk => by rw [hatlas N A hN k hk]; rfl, hexp⟩
  · exact hsmooth k _ (Complex.continuous_re.comp (φ k).continuous) fun x => (hS k _ h12 x).1
  · exact hsmooth k _ (Complex.continuous_im.comp (φ k).continuous) fun x => (hS k _ h12 x).2
  · exact ((A.leviKernel_hasSum hN b ev (hPt N A hN) φ hbφ fun t ht => hsumm t ht.1) t ht x y).tsum_eq

end Lightlike.Riemannian
