import Lightlike.Gauge.BRST.KoszulAlgebra

/-!
# Local primitives of Koszul cycles, and gluing them

* Where a component `Φ_i` does not vanish, `h = e_i ∧ (·) / Φ_i` is a contracting homotopy: `ι_Φ h + h ι_Φ = 1`, so a
  cycle `c` is `ι_Φ (h c)` there.
* Local primitives glue with a smooth partition of unity, since `ι_Φ` is linear over the functions; so do local smooth
  extensions of a function on a closed set.
-/

namespace Lightlike.Gauge.BRST

open Set Filter Topology
open scoped ContDiff Manifold

variable {k : ℕ}

/-- The homotopy `e_i ∧ (·) / u_i` at one point. -/
noncomputable def homNV (u : Fin k → ℝ) (i : Fin k) (A : Finset (Fin k) → ℝ) (T : Finset (Fin k)) : ℝ :=
  wedgeD (fun j S => if j = i then A S / u i else 0) T

theorem homNV_eq (u : Fin k → ℝ) (i : Fin k) (A : Finset (Fin k) → ℝ) (T : Finset (Fin k)) :
    homNV u i A T = if i ∈ T then koszulSign (T.erase i) i * (A (T.erase i) / u i) else 0 := by
  unfold homNV wedgeD
  simp [mul_ite, Finset.sum_ite_eq']

/-- **The contracting homotopy** where `u_i ≠ 0`: if `ι_u A = 0` then `ι_u (h A) = A`. -/
theorem iota_homNV {u : Fin k → ℝ} {i : Fin k} (hu : u i ≠ 0) {A : Finset (Fin k) → ℝ}
    (hA : ∀ S, iota u A S = 0) (T : Finset (Fin k)) : iota u (homNV u i A) T = A T := by
  have h := iota_wedgeD_add u (fun j S => if j = i then A S / u i else 0) T
  have h0 : ∀ j S, iota u (fun S => if j = i then A S / u i else 0) S = 0 := by
    intro j S
    by_cases hj : j = i
    · simp only [hj, ↓reduceIte]
      have : iota u (fun S => A S / u i) S = iota u A S / u i := by
        unfold iota; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this, hA, zero_div]
    · simp [hj, iota]
  have hw : wedgeD (fun j => iota u fun S => if j = i then A S / u i else 0) T = 0 := by
    unfold wedgeD; simp [h0]
  have hs : ∑ j, u j * (if j = i then A T / u i else 0) = A T := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    field_simp
  rw [hw, add_zero, hs] at h
  exact h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SecondCountableTopology M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SecondCountableTopology M] in
/-- A component of a smooth map to `ℝᵏ` is smooth. -/
theorem contMDiff_component {Φ : M → Fin k → ℝ} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) ∞ Φ) (i : Fin k) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x => Φ x i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i).contMDiff.comp hΦ

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SecondCountableTopology M] in
/-- **A local primitive where `Φ ≠ 0`.** -/
theorem local_primitive_ne {Φ : M → Fin k → ℝ} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin k → ℝ) ∞ Φ)
    {c : Finset (Fin k) → M → ℝ} (hc : ∀ S, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (c S)) {p : ℕ}
    (hdeg : ∀ S, S.card ≠ p → c S = 0) (hcyc : koszulD Φ c = 0) {x₀ : M} (hx₀ : Φ x₀ ≠ 0) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∃ b : Finset (Fin k) → M → ℝ,
      (∀ S, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (b S) U) ∧ (∀ S, S.card ≠ p + 1 → b S = 0) ∧
        ∀ S, ∀ x ∈ U, koszulD Φ b S x = c S x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx₀
  have hΦi := contMDiff_component hΦ i
  refine ⟨{x | Φ x i ≠ 0}, isOpen_ne_fun hΦi.continuous continuous_const, hi,
    fun T x => homNV (Φ x) i (fun S => c S x) T, fun T => ?_, fun T hT => ?_, fun T x hx => ?_⟩
  · simp only [homNV_eq]
    by_cases hiT : i ∈ T
    · simp only [hiT, ↓reduceIte]
      exact contMDiffOn_const.mul (((hc _).contMDiffOn).div₀ hΦi.contMDiffOn fun x hx => hx)
    · simp only [hiT, ↓reduceIte]; exact contMDiffOn_const
  · funext x
    simp only [homNV_eq, Pi.zero_apply]
    split_ifs with hiT
    · have : (T.erase i).card ≠ p := by
        rw [Finset.card_erase_of_mem hiT]
        have := Finset.card_pos.2 ⟨i, hiT⟩; omega
      rw [hdeg _ this]; simp
    · rfl
  · rw [koszulD_apply]
    exact iota_homNV hx (fun S => by rw [← koszulD_apply, hcyc]; rfl) T

/-- **Gluing local primitives** with a smooth partition of unity. -/
theorem exists_glue {Φ : M → Fin k → ℝ} {c : Finset (Fin k) → M → ℝ} {q : ℕ}
    (hloc : ∀ x₀ : M, ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∃ b : Finset (Fin k) → M → ℝ,
      (∀ S, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ (b S) U) ∧ (∀ S, S.card ≠ q → b S = 0) ∧
        ∀ S, ∀ x ∈ U, koszulD Φ b S x = c S x) :
    ∃ b : Finset (Fin k) → M → ℝ, (∀ S, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (b S)) ∧ (∀ S, S.card ≠ q → b S = 0) ∧
      koszulD Φ b = c := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  choose U hUo hxU b hb hbdeg hbeq using hloc
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) isClosed_univ U hUo
    (fun x _ => mem_iUnion.2 ⟨x, hxU x⟩)
  refine ⟨fun S x => ∑ᶠ α, ρ α x • b α S x, fun S => ?_, fun S hS => ?_, ?_⟩
  · exact ρ.contMDiff_finsum_smul fun α x hx => ((hb α S).contMDiffAt ((hUo α).mem_nhds (hρ α hx)))
  · funext x; simp [hbdeg _ S hS]
  · funext S x
    have hfin : ∀ S', ∑ᶠ α, ρ α x * b α S' x = ∑ α ∈ ρ.finsupport x, ρ α x * b α S' x := fun S' => by
      simpa [smul_eq_mul] using (ρ.sum_finsupport_smul_eq_finsum (x₀ := x) (fun α y => b α S' y)).symm
    have hmem : ∀ α ∈ ρ.finsupport x, x ∈ U α := fun α hα =>
      hρ α (subset_tsupport _ ((ρ.mem_finsupport x).1 hα))
    calc koszulD Φ (fun S x => ∑ᶠ α, ρ α x • b α S x) S x
        = ∑ α ∈ ρ.finsupport x, ρ α x * koszulD Φ (b α) S x := by
          simp only [koszulD, hfin, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ α ∈ ρ.finsupport x, ρ α x * c S x :=
          Finset.sum_congr rfl fun α hα => by rw [hbeq α S x (hmem α hα)]
      _ = c S x := by rw [← Finset.sum_mul, ρ.sum_finsupport x (mem_univ x), one_mul]

/-- **Gluing local extensions**: a function on a closed set `Z` that near each point of `Z` agrees with a smooth
function is the restriction of a smooth function. -/
theorem exists_extension {Z : Set M} (hZ : IsClosed Z) {f : M → ℝ}
    (hloc : ∀ z ∈ Z, ∃ F : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ F ∧ ∀ᶠ y in 𝓝 z, y ∈ Z → F y = f y) :
    ∃ F : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ F ∧ ∀ z ∈ Z, F z = f z := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  -- an open set and a local extension at each point; away from `Z`, the extension `0`
  have hloc' : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ F : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ F ∧
      ∀ y ∈ U, y ∈ Z → F y = f y := by
    intro x
    by_cases hx : x ∈ Z
    · obtain ⟨F, hF, hev⟩ := hloc x hx
      obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.1 hev
      exact ⟨U, hUo, hxU, F, hF, fun y hy => hU hy⟩
    · exact ⟨Zᶜ, hZ.isOpen_compl, hx, 0, contMDiff_const, fun y hy hyZ => absurd hyZ hy⟩
  choose U hUo hxU F hF hFeq using hloc'
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) isClosed_univ U hUo
    (fun x _ => mem_iUnion.2 ⟨x, hxU x⟩)
  refine ⟨fun x => ∑ᶠ α, ρ α x • F α x, ρ.contMDiff_finsum_smul fun α x _ => (hF α).contMDiffAt,
    fun z hz => ?_⟩
  show ∑ᶠ α, ρ α z • F α z = f z
  rw [← ρ.sum_finsupport_smul_eq_finsum (x₀ := z) (fun α y => F α y)]
  calc ∑ α ∈ ρ.finsupport z, ρ α z • F α z = ∑ α ∈ ρ.finsupport z, ρ α z * f z :=
        Finset.sum_congr rfl fun α hα => by
          rw [smul_eq_mul, hFeq α z (hρ α (subset_tsupport _ ((ρ.mem_finsupport z).1 hα))) hz]
    _ = f z := by rw [← Finset.sum_mul, ρ.sum_finsupport z (mem_univ z), one_mul]

end Lightlike.Gauge.BRST
