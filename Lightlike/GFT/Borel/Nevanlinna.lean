import Lightlike.GFT.Borel.Exists
import Lightlike.GFT.Borel.Laplace

/-!
# The Nevanlinna–Sokal theorem (task T-GF7-P6)

`SokalHyp.nevanlinna_sokal` (Benedetti–Gurau–Keppler–Lettera, arXiv:2210.14776v2, Theorem 1 with `β = 0`):
the first item is `SokalHyp.hasSum_borelT`; the continuation `B` and its bound are `SokalHyp.exists_continuation`
(T-GF7-P4); the Laplace representation is `SokalHyp.eq_laplace_borelZero` (T-GF7-P5) with `B = b₀` on `(0, ∞)`,
the integrability coming from `|b₀(x)| ≤ |a₀| + M e^{c'x}/(2c')` with `1/R < c' < Re z⁻¹`.
`SokalHypβ.nevanlinna_sokal` is Theorem 1 with any fixed `β ≥ 0`: the factor `q^β` is absorbed by shrinking the
radius (`SokalHypβ.sokalHyp`), and the continuations for radii increasing to `ρ` glue by the identity theorem.
-/

open MeasureTheory Set Filter Complex Finset
open scoped Topology Real Nat

namespace Lightlike.FieldTheory.Borel

variable {f : ℂ → ℂ} {a : ℕ → ℂ} {R K ρ : ℝ}

/-- The Laplace integrand of the continuation is integrable on `(0, ∞)` for `z ∈ C_R`. -/
lemma SokalHyp.integrableOn_laplace (h : SokalHyp f a R K ρ) {B : ℂ → ℂ} (hB : AnalyticOnNhd ℂ B (sokalStrip ρ))
    (hB0 : ∀ c : ℝ, 1 / R < c → ∀ x : ℝ, 0 < x → B x = borelZero f (a 0) x c) {z : ℂ} (hz : z ∈ diskC R) :
    IntegrableOn (fun x : ℝ => cexp (-(x / z)) * B x) (Ioi 0) := by
  have hR := h.R_pos
  have hM : ∀ z ∈ diskC R, ‖f z - a 0‖ ≤ K / ρ * ‖z‖ := fun z hz => by
    have := h.rem 1 z hz
    simpa using this
  set r : ℝ := (z⁻¹).re with hr
  have hrR : 1 / R < r := hz
  set c' : ℝ := (1 / R + r) / 2 with hc'
  have hc1 : 1 / R < c' := by rw [hc']; linarith
  have hc2 : c' < r := by rw [hc']; linarith
  have hc0 : 0 < c' := (one_div_pos.2 hR).trans hc1
  set g : ℝ → ℝ := fun x => ‖a 0‖ * Real.exp (-r * x) + K / ρ / (2 * c') * Real.exp (-(r - c') * x) with hg
  have hgi : IntegrableOn g (Ioi 0) := by
    refine Integrable.add ?_ ?_
    · exact (exp_neg_integrableOn_Ioi 0 ((one_div_pos.2 hR).trans hrR)).const_mul _
    · exact (exp_neg_integrableOn_Ioi 0 (sub_pos.2 hc2)).const_mul _
  have hcont : ContinuousOn (fun x : ℝ => cexp (-(x / z)) * B x) (Ioi 0) := by
    refine ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) ?_
    refine hB.continuousOn.comp Complex.continuous_ofReal.continuousOn fun x hx => ?_
    exact ⟨x, le_of_lt hx, by simpa using h.ρ_pos⟩
  refine Integrable.mono' hgi (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun x hx => ?_)
  have hx : 0 < x := hx
  have hn : ‖cexp (-((x : ℂ) / z))‖ = Real.exp (-r * x) := by
    rw [Complex.norm_exp]
    congr 1
    have : (x : ℂ) / z = (x : ℂ) * z⁻¹ := by rw [div_eq_mul_inv]
    rw [this]
    simp [hr]
    ring
  have hb : ‖B x‖ ≤ ‖a 0‖ + Real.exp (x * c') * (K / ρ) / (2 * c') := by
    rw [hB0 c' hc1 x hx]
    have h1 := norm_borelZero_sub_le hR hM x hc1
    have h2 := norm_add_le (borelZero f (a 0) x c' - a 0) (a 0)
    rw [sub_add_cancel] at h2
    linarith
  rw [norm_mul, hn]
  have hex : Real.exp (-r * x) * Real.exp (x * c') = Real.exp (-(r - c') * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc Real.exp (-r * x) * ‖B x‖ ≤ Real.exp (-r * x) * (‖a 0‖ + Real.exp (x * c') * (K / ρ) / (2 * c')) := by
        gcongr
    _ = g x := by
        rw [hg]
        simp only
        have : Real.exp (-r * x) * (Real.exp (x * c') * (K / ρ) / (2 * c')) =
            K / ρ / (2 * c') * Real.exp (-(r - c') * x) := by
          rw [← hex]
          ring
        rw [mul_add, this]
        ring

/-- **The Nevanlinna–Sokal theorem** (task T-GF7-P6; Benedetti–Gurau–Keppler–Lettera, arXiv:2210.14776v2,
Theorem 1, eqs. (2.4)-(2.6), pp. 5-6, with `β = 0`): statement copied word for word from the closed task `T-GF7-P6`.
Non-vacuous: `sokalHyp_const`. -/
theorem SokalHyp.nevanlinna_sokal {f : ℂ → ℂ} {a : ℕ → ℂ} {R K ρ : ℝ} (h : SokalHyp f a R K ρ) :
    (∀ t : ℂ, ‖t‖ < ρ → HasSum (fun k => a k * t ^ k / (k ! : ℂ)) (borelT a t)) ∧
      ∃ B : ℂ → ℂ, AnalyticOnNhd ℂ B (sokalStrip ρ) ∧ (∀ t : ℂ, ‖t‖ < ρ → B t = borelT a t) ∧
        (∀ ρ' : ℝ, ρ' < ρ → ∃ C : ℝ, ∀ t ∈ sokalStrip ρ', ‖B t‖ ≤ C * Real.exp (‖t‖ / R)) ∧
        ∀ z ∈ diskC R, IntegrableOn (fun x : ℝ => cexp (-(x / z)) * B x) (Ioi 0) ∧
          f z = z⁻¹ * ∫ x in Ioi (0 : ℝ), cexp (-(x / z)) * B x := by
  refine ⟨fun t ht => h.hasSum_borelT ht, ?_⟩
  obtain ⟨B, hBan, hBt, hBx, hBb⟩ := h.exists_continuation
  refine ⟨B, hBan, hBt, hBb, fun z hz => ⟨h.integrableOn_laplace hBan hBx hz, ?_⟩⟩
  have hc : 1 / R < 1 / R + 1 := by linarith
  rw [h.eq_laplace_borelZero hc hz]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [hBx _ hc x hx]

/-! ### The theorem with the factor `q^β` (Benedetti–Gurau–Keppler–Lettera, Theorem 1 for `β ≥ 0`) -/

/-- **The hypotheses of Theorem 1 of Benedetti–Gurau–Keppler–Lettera** (eq. (2.4)): `f` is analytic in
`C_R = {Re z⁻¹ > 1/R}` and `|f(z) - ∑_{k<q} a_k z^k| ≤ K q! q^β ρ^{-q} |z|^q` for all `q` and `z ∈ C_R`, for a
fixed `β ≥ 0`. -/
structure SokalHypβ (f : ℂ → ℂ) (a : ℕ → ℂ) (R K ρ β : ℝ) : Prop where
  R_pos : 0 < R
  K_nonneg : 0 ≤ K
  ρ_pos : 0 < ρ
  β_nonneg : 0 ≤ β
  analytic : DifferentiableOn ℂ f (diskC R)
  rem : ∀ q : ℕ, ∀ z ∈ diskC R,
    ‖f z - ∑ k ∈ range q, a k * z ^ k‖ ≤ K * q ! * (q : ℝ) ^ β / ρ ^ q * ‖z‖ ^ q

/-- **A polynomial factor loses to a geometric one**: for `0 ≤ r < 1`, the sequence `q^β r^q` is bounded (by a
nonnegative constant). -/
lemma exists_rpow_mul_pow_le {β r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, (q : ℝ) ^ β * r ^ q ≤ C := by
  obtain ⟨M, hM⟩ := (tendsto_pow_const_mul_const_pow_of_abs_lt_one ⌈β⌉₊ (r := r)
    (by rwa [abs_of_nonneg hr0])).bddAbove_range
  refine ⟨max M 1, zero_le_one.trans (le_max_right _ _), fun q => ?_⟩
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp only [Nat.cast_zero, pow_zero, mul_one]
    exact (Real.zero_rpow_le_one β).trans (le_max_right _ _)
  · have h1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have h2 : (q : ℝ) ^ β ≤ (q : ℝ) ^ (⌈β⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil β)
    rw [Real.rpow_natCast] at h2
    calc (q : ℝ) ^ β * r ^ q ≤ (q : ℝ) ^ ⌈β⌉₊ * r ^ q := by gcongr
      _ ≤ M := hM ⟨q, rfl⟩
      _ ≤ max M 1 := le_max_left _ _

/-- **The factor `q^β` costs only an arbitrarily small part of the radius**: the hypotheses with `β` and radius
`ρ` give the hypotheses with `β = 0` for every smaller radius `ρ' ∈ (0, ρ)`. -/
theorem SokalHypβ.sokalHyp {β : ℝ} (h : SokalHypβ f a R K ρ β) {ρ' : ℝ} (hρ' : 0 < ρ') (hρρ' : ρ' < ρ) :
    ∃ K' : ℝ, SokalHyp f a R K' ρ' := by
  have hρ := h.ρ_pos
  obtain ⟨C, hC0, hC⟩ := exists_rpow_mul_pow_le (div_nonneg hρ'.le hρ.le) ((div_lt_one hρ).2 hρρ')
  refine ⟨K * C, ?_⟩
  refine ⟨h.R_pos, mul_nonneg h.K_nonneg hC0, hρ', h.analytic, fun q z hz => ?_⟩
  refine (h.rem q z hz).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hKq : 0 ≤ K * (q ! : ℝ) := mul_nonneg h.K_nonneg (Nat.cast_nonneg _)
  have e : K * q ! * (q : ℝ) ^ β / ρ ^ q = K * q ! * ((q : ℝ) ^ β * (ρ' / ρ) ^ q) / ρ' ^ q := by
    have h1 : ρ ≠ 0 := hρ.ne'
    have h2 : ρ' ≠ 0 := hρ'.ne'
    rw [div_pow]
    field_simp
  rw [e]
  have hle : K * q ! * ((q : ℝ) ^ β * (ρ' / ρ) ^ q) ≤ K * C * q ! :=
    calc K * q ! * ((q : ℝ) ^ β * (ρ' / ρ) ^ q) ≤ K * q ! * C := mul_le_mul_of_nonneg_left (hC q) hKq
      _ = K * C * q ! := by ring
  exact div_le_div_of_nonneg_right hle (by positivity)

/-- **The strip is open**: it is the union of the discs of radius `ρ` centred on `[0, ∞)`. -/
lemma isOpen_sokalStrip (ρ : ℝ) : IsOpen (sokalStrip ρ) := by
  have : sokalStrip ρ = ⋃ x ∈ Ici (0 : ℝ), Metric.ball (x : ℂ) ρ := by
    ext t
    simp [sokalStrip, Metric.mem_ball, dist_eq_norm]
  rw [this]
  exact isOpen_biUnion fun x _ => Metric.isOpen_ball

/-- **The strips increase with the radius.** -/
lemma sokalStrip_mono {ρ ρ' : ℝ} (h : ρ ≤ ρ') : sokalStrip ρ ⊆ sokalStrip ρ' :=
  fun _ ⟨x, hx, ht⟩ => ⟨x, hx, ht.trans_le h⟩

/-- **The disc of radius `ρ` about `0` lies in the strip.** -/
lemma mem_sokalStrip_of_norm_lt {ρ : ℝ} {t : ℂ} (ht : ‖t‖ < ρ) : t ∈ sokalStrip ρ :=
  ⟨0, le_rfl, by simpa using ht⟩

/-- **The strip is preconnected**: each point lies in a disc centred on `[0, ∞)`, which is joined to `0` by a real
segment. -/
lemma isPreconnected_sokalStrip {ρ : ℝ} (hρ : 0 < ρ) : IsPreconnected (sokalStrip ρ) := by
  refine isPreconnected_of_forall (0 : ℂ) fun y ⟨x, hx, hy⟩ => ?_
  have hseg : IsPreconnected ((fun s : ℝ => (s : ℂ)) '' Icc 0 x) :=
    isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn
  have hxmem : (x : ℂ) ∈ (fun s : ℝ => (s : ℂ)) '' Icc 0 x := ⟨x, ⟨hx, le_rfl⟩, rfl⟩
  refine ⟨(fun s : ℝ => (s : ℂ)) '' Icc 0 x ∪ Metric.ball (x : ℂ) ρ, ?_, Or.inl ⟨0, ⟨le_rfl, hx⟩, by simp⟩,
    Or.inr (by simpa [dist_eq_norm] using hy), hseg.union (x : ℂ) hxmem (Metric.mem_ball_self hρ)
      (convex_ball (x : ℂ) ρ).isPreconnected⟩
  rintro u (⟨s, hs, rfl⟩ | hu)
  · exact mem_sokalStrip_of_nonneg hρ hs.1
  · exact ⟨x, hx, by simpa [dist_eq_norm] using hu⟩

/-- **Two continuations agree**: two functions analytic on the strip and equal to the Borel transform on the disc of
radius `ρ` coincide on the whole strip (identity theorem). -/
lemma eqOn_sokalStrip_of_eq_borelT {B₁ B₂ : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) {a : ℕ → ℂ}
    (h1 : AnalyticOnNhd ℂ B₁ (sokalStrip ρ)) (h2 : AnalyticOnNhd ℂ B₂ (sokalStrip ρ))
    (e1 : ∀ t : ℂ, ‖t‖ < ρ → B₁ t = borelT a t) (e2 : ∀ t : ℂ, ‖t‖ < ρ → B₂ t = borelT a t) :
    EqOn B₁ B₂ (sokalStrip ρ) := by
  refine h1.eqOn_of_preconnected_of_eventuallyEq h2 (isPreconnected_sokalStrip hρ)
    (mem_sokalStrip_of_norm_lt (by simpa using hρ) : (0 : ℂ) ∈ sokalStrip ρ) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with t ht
  rw [mem_ball_zero_iff] at ht
  exact (e1 t ht).trans (e2 t ht).symm

/-- **The Nevanlinna–Sokal theorem with the factor `q^β`** (Benedetti–Gurau–Keppler–Lettera, Theorem 1): under
eq. (2.4) with `β ≥ 0`, the Borel transform `B(t) = ∑ a_k t^k/k!` converges for `|t| < ρ`, continues analytically to
the strip `{dist(t, ℝ₊) < ρ}` with `|B(t)| ≤ C e^{|t|/R}` on every narrower strip, and `f` is its Laplace transform
`f(z) = z⁻¹ ∫₀^∞ e^{-x/z} B(x) dx` on `C_R`. -/
theorem SokalHypβ.nevanlinna_sokal {β : ℝ} (h : SokalHypβ f a R K ρ β) :
    (∀ t : ℂ, ‖t‖ < ρ → HasSum (fun k => a k * t ^ k / (k ! : ℂ)) (borelT a t)) ∧
      ∃ B : ℂ → ℂ, AnalyticOnNhd ℂ B (sokalStrip ρ) ∧ (∀ t : ℂ, ‖t‖ < ρ → B t = borelT a t) ∧
        (∀ ρ' : ℝ, ρ' < ρ → ∃ C : ℝ, ∀ t ∈ sokalStrip ρ', ‖B t‖ ≤ C * Real.exp (‖t‖ / R)) ∧
        ∀ z ∈ diskC R, IntegrableOn (fun x : ℝ => cexp (-(x / z)) * B x) (Ioi 0) ∧
          f z = z⁻¹ * ∫ x in Ioi (0 : ℝ), cexp (-(x / z)) * B x := by
  classical
  have hρ := h.ρ_pos
  have hR := h.R_pos
  -- the radii `ρ_n = ρ - ρ / (n + 2)` increase to `ρ`
  set s : ℕ → ℝ := fun n => ρ - ρ / ((n : ℝ) + 2) with hs
  have hs_lt : ∀ n, s n < ρ := fun n => by
    have : 0 < ρ / ((n : ℝ) + 2) := by positivity
    simp only [hs]; linarith
  have hs_pos : ∀ n, 0 < s n := fun n => by
    have : ρ / ((n : ℝ) + 2) < ρ := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    simp only [hs]; linarith
  have hs_mono : Monotone s := fun n m hnm => by
    have h1 : (n : ℝ) ≤ m := Nat.cast_le.2 hnm
    have : ρ / ((m : ℝ) + 2) ≤ ρ / ((n : ℝ) + 2) :=
      div_le_div_of_nonneg_left hρ.le (by positivity) (by linarith)
    simp only [hs]; linarith
  have hs_exists : ∀ r : ℝ, r < ρ → ∃ n, r < s n := fun r hr => by
    obtain ⟨n, hn⟩ := exists_nat_gt (ρ / (ρ - r))
    refine ⟨n, ?_⟩
    rw [div_lt_iff₀ (by linarith)] at hn
    have : ρ / ((n : ℝ) + 2) < ρ - r := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    simp only [hs]; linarith
  -- the hypotheses with `β = 0` at each radius, and a continuation for each
  choose Kn hKn using fun n => h.sokalHyp (hs_pos n) (hs_lt n)
  choose Bn hBan hBt hBx hBb using fun n => (hKn n).exists_continuation
  have hglue : ∀ n m, n ≤ m → EqOn (Bn n) (Bn m) (sokalStrip (s n)) := fun n m hnm =>
    eqOn_sokalStrip_of_eq_borelT (hs_pos n) (hBan n) ((hBan m).mono (sokalStrip_mono (hs_mono hnm))) (hBt n)
      (fun t ht => hBt m t (ht.trans_le (hs_mono hnm)))
  have hmem : ∀ t, t ∈ sokalStrip ρ ↔ ∃ n, t ∈ sokalStrip (s n) := fun t =>
    ⟨fun ⟨x, hx, ht⟩ => (hs_exists _ ht).imp fun n hn => ⟨x, hx, hn⟩,
      fun ⟨n, hn⟩ => sokalStrip_mono (hs_lt n).le hn⟩
  -- the glued continuation: the one at the least radius whose strip contains the point
  let B : ℂ → ℂ := fun t => if ht : ∃ n, t ∈ sokalStrip (s n) then Bn (Nat.find ht) t else 0
  have hBeq : ∀ m t, t ∈ sokalStrip (s m) → B t = Bn m t := fun m t ht => by
    have hex : ∃ n, t ∈ sokalStrip (s n) := ⟨m, ht⟩
    have hB' : B t = Bn (Nat.find hex) t := dite_eq_left hex
    rw [hB']
    exact hglue _ _ (Nat.find_min' hex ht) (Nat.find_spec hex)
  have hBan' : AnalyticOnNhd ℂ B (sokalStrip ρ) := fun t ht => by
    obtain ⟨n, hn⟩ := (hmem t).1 ht
    have hev : B =ᶠ[𝓝 t] Bn n := by
      filter_upwards [(isOpen_sokalStrip (s n)).mem_nhds hn] with u hu using hBeq n u hu
    exact (hBan n t hn).congr hev.symm
  have hBt' : ∀ t : ℂ, ‖t‖ < ρ → B t = borelT a t := fun t ht => by
    obtain ⟨n, hn⟩ := hs_exists _ ht
    rw [hBeq n t (mem_sokalStrip_of_norm_lt hn), hBt n t hn]
  have hBb' : ∀ ρ' : ℝ, ρ' < ρ → ∃ C : ℝ, ∀ t ∈ sokalStrip ρ', ‖B t‖ ≤ C * Real.exp (‖t‖ / R) := fun ρ' hρ' => by
    obtain ⟨n, hn⟩ := hs_exists _ hρ'
    obtain ⟨C, hC⟩ := hBb n ρ' hn
    exact ⟨C, fun t ht => by rw [hBeq n t (sokalStrip_mono hn.le ht)]; exact hC t ht⟩
  have hBx' : ∀ c : ℝ, 1 / R < c → ∀ x : ℝ, 0 < x → B x = borelZero f (a 0) x c := fun c hc x hx => by
    rw [hBeq 0 x (mem_sokalStrip_of_nonneg (hs_pos 0) hx.le), hBx 0 c hc x hx]
  have hBan0 : AnalyticOnNhd ℂ B (sokalStrip (s 0)) := hBan'.mono (sokalStrip_mono (hs_lt 0).le)
  refine ⟨fun t ht => ?_, B, hBan', hBt', hBb', fun z hz => ⟨(hKn 0).integrableOn_laplace hBan0 hBx' hz, ?_⟩⟩
  · obtain ⟨n, hn⟩ := hs_exists _ ht
    exact (hKn n).hasSum_borelT hn
  · have hc : 1 / R < 1 / R + 1 := by linarith
    rw [(hKn 0).eq_laplace_borelZero hc hz]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [hBx' _ hc x hx]

end Lightlike.FieldTheory.Borel
