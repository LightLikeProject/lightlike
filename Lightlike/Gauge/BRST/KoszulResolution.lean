import Lightlike.Gauge.BRST.KoszulTransport

/-!
# The Koszul resolution of the smooth functions on a regular level set

The proof of `koszul_resolution` (statement and conventions in `Lightlike/Gauge/BRST/Koszul.lean`):
* `d² = 0` (`koszulD_koszulD`);
* a cycle of positive degree, or a function vanishing on `Φ⁻¹(0)` in degree `0`, has a local primitive near every
  point: where `Φ ≠ 0` by the homotopy `e_i ∧ (·)/Φ_i` (`local_primitive_ne`), and at a zero of `Φ` in a chart in
  which `Φ` is the first coordinate (`exists_regular_chart`), where the Koszul complex of coordinate functions is exact
  (`flat_exact`, Hadamard's lemma) (`local_primitive_zero`);
* local primitives and local extensions glue with a smooth partition of unity (`exists_glue`, `exists_extension`).
-/

namespace Lightlike.Gauge.BRST

open Filter Topology
open scoped ContDiff Manifold

variable {k : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SecondCountableTopology M]

/-- **The Koszul resolution** (Figueroa-O'Farrill–Kimura, Corollary 2.14). If `0` is a regular value of the smooth
map `Φ : M → ℝᵏ` on a smooth manifold `M`, the Koszul complex of the components of `Φ` over the smooth functions on
`M` is an acyclic resolution of the smooth functions on `Φ⁻¹(0)`. -/
theorem koszul_resolution {Φ : M → Fin k → ℝ} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) ∞ Φ)
    (hreg : ∀ x, Φ x = 0 → Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) Φ x)) :
    (∀ c : Finset (Fin k) → M → ℝ, koszulD Φ (koszulD Φ c) = 0) ∧
    (∀ p : ℕ, 0 < p → ∀ c : Finset (Fin k) → M → ℝ, (∀ S, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (c S)) →
      (∀ S, S.card ≠ p → c S = 0) → koszulD Φ c = 0 →
        ∃ b : Finset (Fin k) → M → ℝ, (∀ S, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (b S)) ∧
          (∀ S, S.card ≠ p + 1 → b S = 0) ∧ koszulD Φ b = c) ∧
    (∀ f : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f → ((∀ x, Φ x = 0 → f x = 0) ↔
      ∃ c : Finset (Fin k) → M → ℝ, (∀ S, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (c S)) ∧ (∀ S, S.card ≠ 1 → c S = 0) ∧
        koszulD Φ c ∅ = f)) ∧
    (∀ f : M → ℝ, (∀ z, Φ z = 0 → ∃ F : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ F ∧ ∀ᶠ y in 𝓝 z, Φ y = 0 → F y = f y) →
      ∃ F : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ F ∧ ∀ z, Φ z = 0 → F z = f z) := by
  have hZ : IsClosed {x : M | Φ x = 0} := isClosed_eq hΦ.continuous continuous_const
  -- every cycle (vanishing on `Φ⁻¹(0)` in degree `0`) has a primitive
  have hprim : ∀ {p : ℕ} {c : Finset (Fin k) → M → ℝ}, (∀ S, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (c S)) →
      (∀ S, S.card ≠ p → c S = 0) → koszulD Φ c = 0 → (p = 0 → ∀ x, Φ x = 0 → c ∅ x = 0) →
      ∃ b : Finset (Fin k) → M → ℝ, (∀ S, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (b S)) ∧
        (∀ S, S.card ≠ p + 1 → b S = 0) ∧ koszulD Φ b = c := by
    intro p c hc hdeg hcyc h0
    refine exists_glue fun x₀ => ?_
    by_cases hx : Φ x₀ = 0
    · exact local_primitive_zero hΦ (hreg x₀ hx) hc hdeg hcyc h0
    · exact local_primitive_ne hΦ hc hdeg hcyc hx
  refine ⟨koszulD_koszulD Φ, fun p hp c hc hdeg hcyc => hprim hc hdeg hcyc (fun h => absurd h hp.ne'),
    fun f hf => ⟨fun hfz => ?_, ?_⟩, fun f hf => exists_extension hZ (f := f) fun z hz => hf z hz⟩
  · -- `f` as a chain of degree `0`
    set c : Finset (Fin k) → M → ℝ := fun S => if S = ∅ then f else 0 with hc_def
    have hc : ∀ S, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (c S) := fun S => by
      by_cases h : S = ∅
      · simp only [hc_def, h, ↓reduceIte]; exact hf
      · simp only [hc_def, h, ↓reduceIte]; exact contMDiff_const
    have hdeg : ∀ S, S.card ≠ 0 → c S = 0 := fun S hS => by
      have : S ≠ ∅ := by rintro rfl; simp at hS
      simp [hc_def, this]
    have hcyc : koszulD Φ c = 0 := by
      funext S x; simp [koszulD, hc_def, Finset.insert_ne_empty]
    obtain ⟨b, hb, hbdeg, hbeq⟩ := hprim hc hdeg hcyc (fun _ x hx => by simp [hc_def, hfz x hx])
    exact ⟨b, hb, hbdeg, by rw [hbeq]; simp [hc_def]⟩
  · rintro ⟨c, -, -, hcf⟩ x hx
    rw [← hcf]; simp [koszulD, hx]

end Lightlike.Gauge.BRST
