import Lightlike.TemperleyLieb.HopfLink
import Lightlike.TuraevViro.FusionRootGlue
import Lightlike.TuraevViro.HexagonRoot
import Lightlike.TuraevViro.CraneYetterDims

/-!
# The Hopf link at the root of unity

With the half angle `a(θ) = e^{iθ/2}` (`aHalf`, `a² = q`) the crossings, strand chains and bundle crossings of the
model have continuous entries in `θ` (`entryCont_cross`, `entryCont_strandT`, `entryCont_bundleX`), hence so does the
Hopf operator (`entryCont_hopfOp`). The generic value `hopfOp_eq_qb` passes to the limit: at `q = e^{±iπ/r}`, a loop of
colour `b ≤ r - 2` around a band `1 ≤ m ≤ r - 2` is `(-1)^{m+b} [(m+1)(b+1)] / Δ_m · p_m` (`hopfOp_root`). With the
encircling sum `sum_tlDelta_hopf`, the `ω`-loop `Σ_b Δ_b` (loop of colour `b`) kills every band `1 ≤ m ≤ r - 2`
(`omega_hopf_root`).
-/

open Filter Topology

namespace Lightlike.TV

open Lightlike.TemperleyLieb

/-- The half angle: `a(θ) = e^{iθ/2}`, with `a(θ)² = q = e^{iθ}`. -/
noncomputable def aHalf (θ : ℝ) : ℂˣ := qE (θ / 2)

lemma aHalf_sq (θ : ℝ) : aHalf θ ^ 2 = qE θ := by
  ext
  simp only [aHalf, Units.val_pow_eq_pow_val, coe_qE]
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma continuous_coe_aHalf : Continuous (fun θ : ℝ => ((aHalf θ : ℂˣ) : ℂ)) := by
  simp only [aHalf, coe_qE]; fun_prop

lemma continuous_coe_aHalf_inv : Continuous (fun θ : ℝ => ((aHalf θ : ℂˣ) : ℂ)⁻¹) := by
  simp only [aHalf, coe_qE, ← Complex.exp_neg]; fun_prop

lemma entryCont_cross {N j : ℕ} (hj : j + 2 ≤ N) (θ₀ : ℝ) :
    EntryCont N N (fun θ => cross ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) j) θ₀ := by
  have e : (fun θ => cross ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) j) = fun θ =>
      ((aHalf θ : ℂˣ) : ℂ) • (1 : Module.End ℂ (ModelSpace ℂ)) + ((aHalf θ : ℂˣ) : ℂ)⁻¹ • modelE (qE θ) j := by
    funext θ; simp only [cross, eA, aHalf_sq]
  rw [e]
  exact ((EntryCont.one N θ₀).smul continuous_coe_aHalf.continuousAt).add
    ((entryCont_modelE hj θ₀).smul continuous_coe_aHalf_inv.continuousAt)

lemma entryCont_strandT {N : ℕ} (θ₀ : ℝ) (s : ℕ) : ∀ n, s + n + 1 ≤ N →
    EntryCont N N (fun θ => strandT ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) s n) θ₀ := by
  intro n
  induction n with
  | zero => intro _; exact EntryCont.one N θ₀
  | succ n ih =>
    intro h
    have e : (fun θ => strandT ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) s (n + 1)) = fun θ =>
        strandT ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) s n * cross ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) (s + n) := rfl
    rw [e]; exact (ih (by omega)).mul (entryCont_cross (by omega) θ₀)

lemma entryCont_bundleX {N : ℕ} (θ₀ : ℝ) (s m : ℕ) : ∀ n, s + m + n ≤ N →
    EntryCont N N (fun θ => bundleX ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) s m n) θ₀ := by
  intro n
  induction n with
  | zero => intro _; exact EntryCont.one N θ₀
  | succ n ih =>
    intro h
    have e : (fun θ => bundleX ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) s m (n + 1)) = fun θ =>
        strandT ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) (s + n) m * bundleX ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) s m n := rfl
    rw [e]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; exact (EntryCont.one N θ₀).mul (ih (by omega))
    · exact (entryCont_strandT θ₀ (s + n) m (by omega)).mul (ih (by omega))

lemma entryCont_hopfOp {N m b : ℕ} (hmN : m ≤ N) (θ₀ : ℝ) (hd : ∀ j, j ≤ max m b → chebD (loopVal (qE θ₀)) j ≠ 0) :
    EntryCont N N (fun θ => (hopfOp (aHalf θ) m b : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  have e : (fun θ => (hopfOp (aHalf θ) m b : Module.End ℂ (ModelSpace ℂ))) = fun θ =>
      nestCap (qE θ) m b * (bundleX ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) 0 b m *
        bundleX ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) 0 m b) * Qab (qE θ) m b * nestCup (qE θ) m b := by
    funext θ; unfold hopfOp; rw [aHalf_sq]
  rw [e]
  have hcup := entryCont_nestCup (c := N) (l := m) hmN θ₀ b
  have hcap := (entryCont_nestCap (l := m) θ₀ b (N + 2 * b) (by omega)).cast (show N + 2 * b - 2 * b = N by omega)
  have hQ := entryCont_Qab (N := N + 2 * b) (a := m) (b := b) (by omega) θ₀ hd
  have h1 := entryCont_bundleX (N := N + 2 * b) θ₀ 0 m b (by omega)
  have h2 := entryCont_bundleX (N := N + 2 * b) θ₀ 0 b m (by omega)
  exact ((hcap.mul (h2.mul h1)).mul hQ).mul hcup

lemma continuousAt_qb_qE_of_sin {θ₀ : ℝ} (h : Real.sin θ₀ ≠ 0) (n : ℕ) :
    ContinuousAt (fun θ => qb (qE θ) n) θ₀ := by
  unfold qb
  refine ((continuous_coe_qE.pow n).continuousAt.sub ((continuous_coe_qE.inv₀ fun θ => Units.ne_zero _).pow n
    |>.continuousAt)).div (continuous_coe_qE.continuousAt.sub (continuous_coe_qE.inv₀ fun θ => Units.ne_zero _
    ).continuousAt) (qE_sub_inv_ne_zero h)

/-- **The Hopf link at the root of unity**: at `q = e^{±iπ/r}` a loop of colour `b ≤ r - 2` around a band
`1 ≤ m ≤ r - 2` is `(-1)^{m+b} [(m+1)(b+1)] / Δ_m` times `p_m`, on every window. -/
theorem hopfOp_root {r m b : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (hm : 1 ≤ m) (hm' : m ≤ r - 2)
    (hb' : b ≤ r - 2) {N : ℕ} (hmN : m ≤ N) :
    ∀ σ ∈ tailZero N, hopfOp (aHalf θ₀) m b (Finsupp.single σ 1) =
      ((-1) ^ (m + b) * qb (qE θ₀) ((m + 1) * (b + 1)) / chebD (loopVal (qE θ₀)) m) •
        jwAt (qE θ₀) 0 m (Finsupp.single σ 1) := by
  intro σ hσ
  have hd : ∀ j, j ≤ max m b → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hF := entryCont_hopfOp (N := N) hmN θ₀ hd
  have hJ := entryCont_jwAt (n := N) (s := 0) θ₀ m (by omega) fun j hj => hd j (by omega)
  have h1 : Real.sin θ₀ ≠ 0 := by simpa using hθ₀.sin_ne hr (n := 1) one_pos (by omega)
  have hsc : ContinuousAt (fun θ => (-1) ^ (m + b) * qb (qE θ) ((m + 1) * (b + 1)) / chebD (loopVal (qE θ)) m) θ₀ :=
    (continuousAt_const.mul (continuousAt_qb_qE_of_sin h1 _)).div (continuous_chebD_qE m).continuousAt (hd m (by omega))
  have hgen : ∀ᶠ θ in 𝓝[≠] θ₀, hopfOp (aHalf θ) m b = ((-1) ^ (m + b) * qb (qE θ) ((m + 1) * (b + 1)) /
      chebD (loopVal (qE θ)) m) • jwAt (qE θ) 0 m := by
    filter_upwards [eventually_generic θ₀ (m + b + 1)] with θ hG
    have := hopfOp_eq_qb (k := ℂ) (aHalf θ) (by rw [aHalf_sq]; exact hG.2.2) hm
      (fun j hj => by rw [aHalf_sq]; exact hG.1 j hj) (fun j h1 h2 => by rw [aHalf_sq]; exact hG.2.1 j h1 (by omega))
    rwa [aHalf_sq] at this
  ext τ
  have hL := (hF.cont σ hσ τ).tendsto.mono_left (nhdsWithin_le_nhds (s := {θ₀}ᶜ))
  have hR := ((hsc.mul (hJ.cont σ hσ τ)).tendsto).mono_left (nhdsWithin_le_nhds (s := {θ₀}ᶜ))
  refine tendsto_nhds_unique hL (hR.congr' ?_) |>.trans ?_
  · filter_upwards [hgen] with θ hθ
    rw [hθ, LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul]; rfl
  · rw [Finsupp.smul_apply, smul_eq_mul]; rfl

/-- **The `ω`-loop kills every nonzero band at the root of unity**: at `q = e^{iπ/r}`, the sum over the colours
`b ≤ r - 2` of `Δ_b` times a loop of colour `b` around a band `1 ≤ m ≤ r - 2` vanishes (on every window). -/
theorem omega_hopf_root {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) (hm' : m ≤ r - 2)
    {N : ℕ} (hmN : m ≤ N) :
    ∀ σ ∈ tailZero N, ∑ b ∈ Finset.range (r - 1),
      chebD (loopVal (qE (Real.pi / r))) b • hopfOp (aHalf (Real.pi / r)) m b (Finsupp.single σ 1) = 0 := by
  intro σ hσ
  have hθ₀ : IsRootAngle r (Real.pi / r) := Or.inl rfl
  have hS : ∑ i ∈ Finset.range (r - 1), tlDelta r i * ((-1) ^ (i + m) * qnum r ((i + 1) * (m + 1))) = 0 := by
    rw [sum_tlDelta_hopf hr hm', if_neg (by omega)]
  rw [Finset.sum_congr rfl fun b hb => by
    rw [hopfOp_root hθ₀ hr hm hm' (by have := Finset.mem_range.mp hb; omega) hmN σ hσ, smul_smul],
    ← Finset.sum_smul]
  convert zero_smul ℂ _
  have hΔ : chebD (loopVal (qE (Real.pi / r))) m ≠ 0 := hθ₀.chebD_ne hr hm'
  have e : ∀ b, chebD (loopVal (qE (Real.pi / r))) b * ((-1) ^ (m + b) * qb (qE (Real.pi / r)) ((m + 1) * (b + 1)) /
      chebD (loopVal (qE (Real.pi / r))) m) =
      ((tlDelta r b * ((-1) ^ (b + m) * qnum r ((b + 1) * (m + 1))) : ℝ) : ℂ) / chebD (loopVal (qE (Real.pi / r))) m := by
    intro b
    rw [chebD_root hr b, qb_qE_root_eq, tlDelta, add_comm m b, mul_comm (m + 1)]
    push_cast; ring
  rw [Finset.sum_congr rfl fun b _ => e b, ← Finset.sum_div, ← Complex.ofReal_sum, hS, Complex.ofReal_zero, zero_div]

end Lightlike.TV
