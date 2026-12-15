import Lightlike.Gauge.DiracGlue

/-!
# The glued Dirac surfaces at every stage

`final_consistent_of_constantRank` (through `DiracAtlas.final_consistent`) works with an atlas built from the
constant-rank hypothesis up to a fixed stage `K` and shows that its glued surfaces are constant for `dim E + 1 ≤ k ≤ K + 1`. Here the constant-rank hypothesis holds at
every stage, and the surface `Γ_k` is the glued surface of the atlas built up to stage `k` itself
(`DiracAtlas.ofConstantRank`); the glued surfaces do not depend on the atlas (`DiracAtlas.surface_eq`), so this is no
choice. Then `Γ_k = Γ_N` for **every** `k ≥ N = dim E + 1`, and the consistency conditions are solvable at every point
of `Γ_N` (`final_consistent_of_constantRank_all`).

* `DiracAtlas.lower`: an atlas valid up to stage `K'` is valid up to every stage `K ≤ K'`, with the same glued
  surfaces (`DiracAtlas.surface_lower`).

## References

* A. Wipf, *Hamilton's formalism for systems with constraints*, Section 3.3, pp. 16-17.
-/

namespace Lightlike.Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : ℕ}
variable {br : (E → ℝ) → (E → ℝ) → E → ℝ} {φ : Fin M → E → ℝ} {H : E → ℝ} {S₀ : Stage E} {A : Type*}

/-- **An atlas valid up to stage `K'` is valid up to every stage `K ≤ K'`**, with the same charts. -/
def DiracAtlas.lower {K K' : ℕ} (𝒜 : DiracAtlas br φ H S₀ A K') (hK : K ≤ K') : DiracAtlas br φ H S₀ A K where
  U := 𝒜.U
  isOpen := 𝒜.isOpen
  sel := 𝒜.sel
  reg α k hk := 𝒜.reg α k (hk.trans hK)
  diff α k hk := 𝒜.diff α k (hk.trans hK)
  adm α k hk := 𝒜.adm α k (hk.trans hK)
  cover := 𝒜.cover

omit [FiniteDimensional ℝ E] in
/-- Lowering the stage bound of an atlas does not change its glued surfaces. -/
theorem DiracAtlas.surface_lower {K K' : ℕ} (𝒜 : DiracAtlas br φ H S₀ A K') (hK : K ≤ K') (k : ℕ) :
    (𝒜.lower hK).surface k = 𝒜.surface k := rfl

/-- **The Dirac algorithm under the constant-rank hypothesis at every stage**: if the constant-rank hypothesis holds
at every point of the primary surface for every stage bound, the glued surfaces `Γ_k` (each from the atlas built up to
stage `k`) are all equal to `Γ_N`, `N = dim E + 1`, for every `k ≥ N`, and at every point `x` of `Γ_N` the consistency
conditions `{S_i, H} + ∑_a {S_i, φ_a} u_a = 0` of every chart containing `x` are solvable. -/
theorem final_consistent_of_constantRank_all (br : (E → ℝ) → (E → ℝ) → E → ℝ) (φ : Fin M → E → ℝ) (H : E → ℝ)
    (S₀ : Stage E) (B : E → (E →L[ℝ] ℝ) →ₗ[ℝ] (E →L[ℝ] ℝ) → ℝ)
    (hB : ∀ f g x, br f g x = B x (fderiv ℝ f x) (fderiv ℝ g x))
    (h : ∀ K, ∀ x₀ ∈ zeroSet S₀.Φ, ConstantRankAt br φ H S₀ K x₀) :
    (∀ k, Module.finrank ℝ E + 1 ≤ k → (DiracAtlas.ofConstantRank br φ H S₀ k (h k)).surface k =
      (DiracAtlas.ofConstantRank br φ H S₀ (Module.finrank ℝ E + 1) (h _)).surface (Module.finrank ℝ E + 1)) ∧
      ∀ x ∈ (DiracAtlas.ofConstantRank br φ H S₀ (Module.finrank ℝ E + 1) (h _)).surface
          (Module.finrank ℝ E + 1),
        ∀ x₀, x₀ ∈ zeroSet S₀.Φ → x ∈ interior (chartSet br φ H S₀ (Module.finrank ℝ E + 1) x₀) →
          (stages br φ H (selAt br φ x₀) S₀ (Module.finrank ℝ E + 1)).Consistent br φ H x := by
  refine ⟨fun k hk => ?_, (final_consistent_of_constantRank br φ H S₀ B hB le_rfl (h _)).2⟩
  rw [(final_consistent_of_constantRank br φ H S₀ B hB hk (h k)).1 k hk (Nat.le_succ k),
    ← DiracAtlas.surface_lower (DiracAtlas.ofConstantRank br φ H S₀ k (h k)) hk]
  exact DiracAtlas.surface_eq _ _ B hB (Nat.le_succ _)

end Lightlike.Gauge
