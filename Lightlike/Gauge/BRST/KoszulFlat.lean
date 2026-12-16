import Lightlike.Gauge.BRST.KoszulAlgebra
import Lightlike.Asymptotics.EulerPrimitive

/-!
# The Koszul complex of coordinate functions is exact

On `V = ℝᵏ × K` the Koszul complex of the first `k` coordinates `u = (u₁, …, u_k)` over the smooth functions is exact
in positive degrees, and in degree `0` the image of `d` is the ideal of the functions vanishing on `{u = 0}`.

Proof: with `D = Σ_j e_j ∧ ∂_{u_j}`, `ι_u D + D ι_u = Σ_j u_j ∂_{u_j} + deg` (`iota_wedgeD_add`, `wedgeD_iota_basis`),
and on chains of degree `q ≥ 1` the right side is inverted by `(L⁻¹ g)(u, v) = ∫₀¹ t^{q-1} g(t u, v) dt`, which
commutes with `ι_u`. So a cycle `a` of degree `p ≥ 1` is `ι_u (L⁻¹ D a)`. In degree `0` this is Hadamard's lemma.
-/

namespace Lightlike.Gauge.BRST

open scoped ContDiff

variable {k : ℕ} {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]

local notation "V" => (Fin k → ℝ) × K

/-- The partial derivative in the `j`-th coordinate of `ℝᵏ`. -/
noncomputable def pd (j : Fin k) (g : V → ℝ) (y : V) : ℝ := fderiv ℝ g y (Pi.single j 1, 0)

/-- `D = Σ_j e_j ∧ ∂_{u_j}`. -/
noncomputable def flatD (a : Finset (Fin k) → V → ℝ) (T : Finset (Fin k)) (y : V) : ℝ :=
  wedgeD (fun j S => pd j (a S) y) T

/-- The inverse of `Σ_j u_j ∂_{u_j} + deg` on chains of positive degree: `∫₀¹ t^{|T|-1} g_T(t u, v) dt`. -/
noncomputable def flatLinv (g : Finset (Fin k) → V → ℝ) (T : Finset (Fin k)) (y : V) : ℝ :=
  ∫ t in (0 : ℝ)..1, t ^ (T.card - 1) * g T (t • y.1, y.2)

theorem contDiff_pd {g : V → ℝ} (hg : ContDiff ℝ ∞ g) (j : Fin k) : ContDiff ℝ ∞ (pd j g) :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem contDiff_flatD {a : Finset (Fin k) → V → ℝ} (ha : ∀ S, ContDiff ℝ ∞ (a S)) (T : Finset (Fin k)) :
    ContDiff ℝ ∞ (flatD a T) := by
  unfold flatD wedgeD
  exact ContDiff.sum fun j _ => contDiff_const.mul (contDiff_pd (ha _) j)

theorem contDiff_flatLinv [FiniteDimensional ℝ K] {g : Finset (Fin k) → V → ℝ} (hg : ∀ S, ContDiff ℝ ∞ (g S)) (T : Finset (Fin k)) :
    ContDiff ℝ ∞ (flatLinv g T) := by
  unfold flatLinv
  refine contDiff_infty_integral_unit (X := V) (f := fun t y => t ^ (T.card - 1) * g T (t • y.1, y.2)) ?_
  exact (contDiff_fst.pow _).mul ((hg T).comp (by fun_prop))

theorem pd_zero (j : Fin k) (y : V) : pd j (fun _ => (0 : ℝ)) y = 0 := by simp [pd]

/-- `D` of a chain of degree `p` has degree `p + 1`. -/
theorem flatD_eq_zero {a : Finset (Fin k) → V → ℝ} {p : ℕ} (ha : ∀ S, S.card ≠ p → a S = 0) {T : Finset (Fin k)}
    (hT : T.card ≠ p + 1) : flatD a T = 0 := by
  funext y
  unfold flatD wedgeD
  refine Finset.sum_eq_zero fun j hj => ?_
  have hpos := Finset.card_pos.2 ⟨j, hj⟩
  have : (T.erase j).card ≠ p := by rw [Finset.card_erase_of_mem hj]; omega
  dsimp only
  rw [ha _ this]; simp [pd]

omit [NormedAddCommGroup K] [NormedSpace ℝ K] in
theorem flatLinv_eq_zero {g : Finset (Fin k) → V → ℝ} {T : Finset (Fin k)} (hT : g T = 0) : flatLinv g T = 0 := by
  funext y; simp [flatLinv, hT]

/-- `(u, 0) = Σ_i u_i (e_i, 0)`, so a derivative in a direction `(u, 0)` is `Σ_i u_i ∂_{u_i}`. -/
theorem fderiv_fst_dir (g : V → ℝ) (z : V) (u : Fin k → ℝ) :
    fderiv ℝ g z (u, 0) = ∑ i, u i * pd i g z := by
  have hu : ((u, 0) : V) = ∑ i, u i • ((Pi.single i 1 : Fin k → ℝ), (0 : K)) := by
    ext j
    · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum]
  rw [hu, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, pd]

/-- The `∂_{u_j}` of `(ι_u a)_S`: `ι_{e_j} a + ι_u ∂_{u_j} a`. -/
theorem pd_koszulD {a : Finset (Fin k) → V → ℝ} (ha : ∀ S, ContDiff ℝ ∞ (a S)) (j : Fin k) (S : Finset (Fin k))
    (y : V) : pd j (fun z => koszulD (fun z : V => z.1) a S z) y =
      iota (Pi.single j 1) (fun T => a T y) S + iota y.1 (fun T => pd j (a T) y) S := by
  have hfst : ∀ i, HasFDerivAt (fun z : V => z.1 i)
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin k → ℝ) K)) y := fun i =>
    ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin k → ℝ) K)).hasFDerivAt
  have hterm : ∀ i ∈ Sᶜ, HasFDerivAt (fun z : V => koszulSign S i * z.1 i * a (insert i S) z)
      (koszulSign S i • (y.1 i • fderiv ℝ (a (insert i S)) y +
        a (insert i S) y • (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin k → ℝ) K))) y :=
    fun i _ => by
      have h := ((hfst i).mul ((ha (insert i S)).differentiable (by simp) y).hasFDerivAt).const_mul
        (koszulSign S i)
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by simp only [Pi.mul_apply]; ring)
  have hsum := HasFDerivAt.fun_sum hterm
  unfold pd
  simp only [koszulD]
  rw [hsum.fderiv]
  simp only [iota, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, _root_.add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.proj_apply, smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem wedgeD_add (P Q : Fin k → Finset (Fin k) → ℝ) (T : Finset (Fin k)) :
    wedgeD (fun j S => P j S + Q j S) T = wedgeD P T + wedgeD Q T := by
  unfold wedgeD; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring

/-- **The homotopy identity on cycles**: if `ι_u a = 0` then `ι_u D a = Σ_j u_j ∂_{u_j} a + deg a`. -/
theorem iota_flatD {a : Finset (Fin k) → V → ℝ} (ha : ∀ S, ContDiff ℝ ∞ (a S))
    (hc : koszulD (fun z : V => z.1) a = 0) (T : Finset (Fin k)) (y : V) :
    iota y.1 (fun S => flatD a S y) T = ∑ i, y.1 i * pd i (a T) y + T.card * a T y := by
  have h1 := iota_wedgeD_add y.1 (fun j S => pd j (a S) y) T
  have h0 : wedgeD (fun j S => pd j (fun z => koszulD (fun z : V => z.1) a S z) y) T = 0 := by
    have : ∀ j S, pd j (fun z => koszulD (fun z : V => z.1) a S z) y = 0 := fun j S => by
      have : (fun z => koszulD (fun z : V => z.1) a S z) = fun _ => 0 := funext fun z => by rw [hc]; rfl
      rw [this, pd_zero]
    simp [wedgeD, this]
  simp only [pd_koszulD ha] at h0
  rw [wedgeD_add, wedgeD_iota_basis] at h0
  have e : iota y.1 (fun S => flatD a S y) T = iota y.1 (wedgeD fun j S => pd j (a S) y) T := rfl
  rw [e]
  linarith

/-- **`L⁻¹` commutes with `ι_u`** in positive degree. -/
theorem iota_flatLinv {g : Finset (Fin k) → V → ℝ} (hg : ∀ S, ContDiff ℝ ∞ (g S)) {T : Finset (Fin k)}
    (hT : 1 ≤ T.card) (y : V) :
    iota y.1 (fun S => flatLinv g S y) T =
      ∫ t in (0 : ℝ)..1, t ^ (T.card - 1) * iota (t • y.1) (fun S => g S (t • y.1, y.2)) T := by
  have hint : ∀ S, IntervalIntegrable (fun t : ℝ => t ^ (S.card - 1) * g S (t • y.1, y.2))
      MeasureTheory.volume 0 1 := fun S =>
    (((continuous_pow _).mul ((hg S).continuous.comp (by fun_prop)))).intervalIntegrable 0 1
  unfold iota flatLinv
  simp only [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun i _ => ?_)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hcard : (insert i T).card - 1 = T.card - 1 + 1 := by
      rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hi)]; omega
    rw [hcard, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  · have := (hint (insert i T)).const_mul (koszulSign T i * y.1 i)
    refine this.congr fun t _ => ?_
    have hcard : (insert i T).card - 1 = T.card - 1 + 1 := by
      have hi' : i ∉ T := by intro h; exact absurd h (by simpa using ‹i ∈ Tᶜ›)
      rw [Finset.card_insert_of_notMem hi']; omega
    simp only [Pi.smul_apply, smul_eq_mul, hcard]; ring

/-- **The fundamental theorem along rays**: for `q ≥ 1`,
`∫₀¹ t^{q-1} (Σ_i (t u)_i ∂_i g(t u, v) + q g(t u, v)) dt = g(u, v)`. -/
theorem integral_euler {g : V → ℝ} (hg : ContDiff ℝ ∞ g) {q : ℕ} (hq : 1 ≤ q) (y : V) :
    ∫ t in (0 : ℝ)..1, t ^ (q - 1) * (∑ i, (t • y.1) i * pd i g (t • y.1, y.2) + q * g (t • y.1, y.2)) = g y := by
  have hpath : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ((s • y.1, y.2) : V)) ((y.1, 0) : V) t := fun t => by
    have h1 := (hasDerivAt_id t).smul_const y.1
    simpa using h1.prodMk (hasDerivAt_const t y.2)
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => s ^ q * g (s • y.1, y.2))
      (t ^ (q - 1) * (∑ i, (t • y.1) i * pd i g (t • y.1, y.2) + q * g (t • y.1, y.2))) t := fun t _ => by
    have hg' := ((hg.differentiable (by simp)) (t • y.1, y.2)).hasFDerivAt.comp_hasDerivAt t (hpath t)
    have h := (hasDerivAt_pow q t).mul hg'
    refine h.congr_deriv ?_
    rw [fderiv_fst_dir]
    have ht : t ^ q = t ^ (q - 1) * t := by rw [← pow_succ]; congr 1; omega
    have hs : t ^ q * ∑ i, y.1 i * pd i g (t • y.1, y.2) =
        t ^ (q - 1) * ∑ i, (t • y.1) i * pd i g (t • y.1, y.2) := by
      rw [ht, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    simp only [Function.comp_apply]
    linear_combination hs
  have hcont : Continuous fun t : ℝ => t ^ (q - 1) * (∑ i, (t • y.1) i * pd i g (t • y.1, y.2) +
      q * g (t • y.1, y.2)) := by
    have hpd : ∀ i, Continuous fun t : ℝ => pd i g (t • y.1, y.2) := fun i =>
      (contDiff_pd hg i).continuous.comp (by fun_prop)
    exact (continuous_pow _).mul ((continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (continuous_id.smul continuous_const)).mul (hpd i)).add
      (continuous_const.mul (hg.continuous.comp (by fun_prop))))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1)]
  simp [zero_pow (by omega : q ≠ 0)]

/-- **Exactness of the flat Koszul complex in positive degree.** -/
theorem flat_exact [FiniteDimensional ℝ K] {p : ℕ} (hp : 0 < p) {a : Finset (Fin k) → V → ℝ} (ha : ∀ S, ContDiff ℝ ∞ (a S))
    (hdeg : ∀ S, S.card ≠ p → a S = 0) (hc : koszulD (fun z : V => z.1) a = 0) :
    (∀ S, ContDiff ℝ ∞ (flatLinv (flatD a) S)) ∧ (∀ S, S.card ≠ p + 1 → flatLinv (flatD a) S = 0) ∧
      koszulD (fun z : V => z.1) (flatLinv (flatD a)) = a := by
  refine ⟨fun S => contDiff_flatLinv (contDiff_flatD ha) S,
    fun S hS => flatLinv_eq_zero (flatD_eq_zero hdeg hS), ?_⟩
  funext T y
  rw [koszulD_apply]
  by_cases hT : T.card = p
  · rw [iota_flatLinv (contDiff_flatD ha) (by omega) y]
    rw [intervalIntegral.integral_congr (g := fun t : ℝ => t ^ (T.card - 1) *
      (∑ i, (t • y.1) i * pd i (a T) (t • y.1, y.2) + T.card * a T (t • y.1, y.2))) fun t _ => by
        have := iota_flatD ha hc T (t • y.1, y.2)
        simp only at this ⊢
        rw [this]]
    rw [hT]
    exact integral_euler (ha T) hp y
  · rw [hdeg T hT]
    unfold iota
    refine Finset.sum_eq_zero fun i hi => ?_
    have : (insert i T).card ≠ p + 1 := by
      rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hi)]; omega
    simp only [flatLinv_eq_zero (flatD_eq_zero hdeg this), Pi.zero_apply, mul_zero]

/-- **Hadamard division**: a smooth function vanishing on `{u = 0}` is `Σ_i u_i g_i` with
`g_i(u, v) = ∫₀¹ ∂_{u_i} f(t u, v) dt`. -/
theorem flat_hadamard {f : V → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : ∀ v, f (0, v) = 0) (y : V) :
    f y = ∑ i, y.1 i * ∫ t in (0 : ℝ)..1, pd i f (t • y.1, y.2) := by
  have hpath : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ((s • y.1, y.2) : V)) ((y.1, 0) : V) t := fun t => by
    have h1 := (hasDerivAt_id t).smul_const y.1
    simpa using h1.prodMk (hasDerivAt_const t y.2)
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => f (s • y.1, y.2))
      (∑ i, y.1 i * pd i f (t • y.1, y.2)) t := fun t _ => by
    have := ((hf.differentiable (by simp)) (t • y.1, y.2)).hasFDerivAt.comp_hasDerivAt t (hpath t)
    rwa [Function.comp_def, fderiv_fst_dir] at this
  have hpd : ∀ i, Continuous fun t : ℝ => pd i f (t • y.1, y.2) := fun i =>
    (contDiff_pd hf i).continuous.comp (by fun_prop)
  have hci : ∀ i, Continuous fun t : ℝ => y.1 i * pd i f (t • y.1, y.2) := fun i =>
    continuous_const.mul (hpd i)
  have hcont : Continuous fun t : ℝ => ∑ i, y.1 i * pd i f (t • y.1, y.2) :=
    continuous_finsetSum _ fun i _ => hci i
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hci i).intervalIntegrable 0 1)] at this
  simp only [intervalIntegral.integral_const_mul, one_smul, zero_smul, h0, sub_zero] at this
  exact this.symm

end Lightlike.Gauge.BRST
