import Lightlike.TuraevViro.ModelContinuity
import Lightlike.TuraevViro.FusionRoot
import Lightlike.TuraevViro.QBiedenharnElliott

/-!
# Towards the fusion identity at the root of unity: limits and power sums

* `tendsto_of_triangular`: the solutions of triangular systems with converging coefficients and nonvanishing limit
  diagonal converge.
* `eventually_generic`: in a punctured neighbourhood of any `θ₀` the quantum integers and the powers `q^{2j}` are
  generic at `q = e^{iθ}`.
* `power_sum_above_root`: at `q = e^{iπ/r}` the power sums `Σ λ_i^t Δ_{a+b-2i}` over the channels above the level
  vanish (the pairing `c ↔ 2r - 2 - c`).
-/

open Filter Topology

namespace Lightlike.TV

open Lightlike.TemperleyLieb


/-- **Limits of the solutions of triangular systems.** If `b = A m` eventually, `A` is upper triangular with limits
whose diagonal does not vanish, and `A`, `b` converge, then every coordinate of `m` converges. -/
theorem tendsto_of_triangular {α : Type*} {l : Filter α} {N : ℕ} (A : α → ℕ → ℕ → ℂ) (b m : α → ℕ → ℂ)
    (A₀ : ℕ → ℕ → ℂ) (b₀ : ℕ → ℂ)
    (hsys : ∀ᶠ θ in l, ∀ s, s ≤ N → b θ s = ∑ t ∈ Finset.range (N + 1), A θ s t * m θ t)
    (htri : ∀ θ s t, t < s → A θ s t = 0)
    (hA : ∀ s t, Tendsto (fun θ => A θ s t) l (𝓝 (A₀ s t)))
    (hb : ∀ s, Tendsto (fun θ => b θ s) l (𝓝 (b₀ s)))
    (hdiag : ∀ s, s ≤ N → A₀ s s ≠ 0) : ∀ s, s ≤ N → ∃ L, Tendsto (fun θ => m θ s) l (𝓝 L) := by
  classical
  suffices key : ∀ d, ∀ s, N - s = d → s ≤ N → ∃ L, Tendsto (fun θ => m θ s) l (𝓝 L) from
    fun s hs => key _ s rfl hs
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro s hd hs
    have IH : ∀ t ∈ Finset.Ico (s + 1) (N + 1), ∃ L, Tendsto (fun θ => m θ t) l (𝓝 L) := by
      intro t ht
      have := Finset.mem_Ico.mp ht
      exact ih (N - t) (by omega) t rfl (by omega)
    choose! L hL using IH
    refine ⟨(b₀ s - ∑ t ∈ Finset.Ico (s + 1) (N + 1), A₀ s t * L t) / A₀ s s, ?_⟩
    have hlim : Tendsto (fun θ => (b θ s - ∑ t ∈ Finset.Ico (s + 1) (N + 1), A θ s t * m θ t) / A θ s s) l
        (𝓝 ((b₀ s - ∑ t ∈ Finset.Ico (s + 1) (N + 1), A₀ s t * L t) / A₀ s s)) :=
      ((hb s).sub (tendsto_finset_sum _ fun t ht => (hA s t).mul (hL t ht))).div (hA s s) (hdiag s hs)
    refine hlim.congr' ?_
    filter_upwards [hsys, (hA s s).eventually_ne (hdiag s hs)] with θ hθ hne
    have hsplit : ∑ t ∈ Finset.range (N + 1), A θ s t * m θ t =
        A θ s s * m θ s + ∑ t ∈ Finset.Ico (s + 1) (N + 1), A θ s t * m θ t := by
      rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le s) (by omega : s ≤ N + 1),
        ← Finset.sum_Ico_consecutive _ (Nat.le_succ s) (by omega : s + 1 ≤ N + 1),
        Finset.sum_eq_zero (fun t ht => by rw [htri θ s t (Finset.mem_Ico.mp ht).2, zero_mul]), zero_add,
        Nat.Ico_succ_singleton, Finset.sum_singleton]
    rw [hθ s hs, hsplit]
    field_simp
    ring




/-- **Genericity near a point**: in a punctured neighbourhood of any `θ₀` the quantum integers up to `N` and the
powers `q^{2j}` for `1 ≤ j ≤ N + 1` are generic at `q = e^{iθ}`. -/
theorem eventually_generic (θ₀ : ℝ) (N : ℕ) : ∀ᶠ θ in 𝓝[≠] θ₀,
    (∀ t, t ≤ N → chebD (loopVal (qE θ)) t ≠ 0) ∧
      (∀ j, 1 ≤ j → j ≤ N + 1 → ((qE θ : ℂˣ) : ℂ) ^ (2 * j) ≠ 1) ∧ loopVal (qE θ) ≠ 0 := by
  have hall : ∀ᶠ θ in 𝓝[≠] θ₀, ∀ n ∈ Finset.Icc 1 (N + 2), Real.sin (n * θ) ≠ 0 :=
    (Filter.eventually_all_finset _).mpr fun n hn => eventually_sin_ne θ₀ (by simp at hn; omega)
  filter_upwards [hall] with θ hθ
  have h1 : Real.sin θ ≠ 0 := by simpa using hθ 1 (by simp)
  refine ⟨fun t ht => chebD_qE_ne_zero h1 (hθ (t + 1) (by simp; omega)), fun j hj hjN => qE_pow_ne_one
    (hθ j (by simp; omega)), ?_⟩
  have := chebD_qE_ne_zero (n := 1) h1 (hθ 2 (by simp))
  simpa [chebD] using this




/-- The quantum dimensions at the root of unity: `Δ_n = (-1)^n [n+1]`. -/
lemma chebD_root {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    chebD (loopVal (qE (Real.pi / r))) n = (((-1) ^ n * qnum r (n + 1) : ℝ) : ℂ) := by
  have h1 : Real.sin (Real.pi / r) ≠ 0 := by simpa using sin_root_ne hr (n := 1) one_pos (by omega)
  rw [chebD_eq_qb _ (qE_sub_inv_ne_zero h1), qb_qE, qnG_root]
  push_cast; ring

/-- **The power sums of the channels above the level vanish at the root of unity.** The channels `i` with
`a + b - i > r - 2` pair up as `i ↔ a + b + 1 - r - i` (`c ↔ 2r - 2 - c`) with equal eigenvalues of the junction
element and opposite quantum dimensions; the fixed point has `c = r - 1` and `Δ_{r-1} = 0`. -/
theorem power_sum_above_root {r a b : ℕ} (hr : 2 ≤ r) (ha : a ≤ r - 2) (hb : b ≤ r - 2) (t : ℕ) :
    ∑ i ∈ (Finset.range (min a b + 1)).filter (fun i => ¬ (a + b - i ≤ r - 2)),
      lamRec (qE (Real.pi / r)) a b i ^ t * chebD (loopVal (qE (Real.pi / r))) (a + b - 2 * i) = 0 := by
  have hmem : ∀ i ∈ (Finset.range (min a b + 1)).filter (fun i => ¬ (a + b - i ≤ r - 2)),
      i ≤ a ∧ i ≤ b ∧ i + r ≤ a + b + 1 := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    omega
  refine Finset.sum_involution (fun i _ => a + b + 1 - r - i) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨hia, hib, hir⟩ := hmem i hi
    set j := a + b + 1 - r - i with hj
    have hja : j ≤ a := by omega
    have hjb : j ≤ b := by omega
    have hlam : lamRec (qE (Real.pi / r)) a b j = lamRec (qE (Real.pi / r)) a b i := by
      rw [lamRec_root hr hia hib ha hb, lamRec_root hr hja hjb ha hb]
      congr 2
      rw [show a + b - j + 1 = r + i by omega, Refl.qnum_add_self hr i]
      have h2 : qnum r (a + b - i + 1) = - qnum r j := by
        rw [show a + b - i + 1 = r + j by omega, Refl.qnum_add_self hr j]
      rw [h2]; ring
    have hD : chebD (loopVal (qE (Real.pi / r))) (a + b - 2 * j) =
        - chebD (loopVal (qE (Real.pi / r))) (a + b - 2 * i) := by
      rw [chebD_root hr, chebD_root hr]
      have hc : a + b - 2 * j + 1 = 2 * r - (a + b - 2 * i + 1) := by omega
      rw [hc, qnum_two_mul_sub hr (by omega)]
      have hpar : (-1 : ℝ) ^ (a + b - 2 * j) = (-1) ^ (a + b - 2 * i) := by
        rcases (show (a + b - 2 * j) + 2 * (a + b - 2 * i + 1 - r) = a + b - 2 * i ∨
            (a + b - 2 * i) + 2 * (r - 1 - (a + b - 2 * i)) = a + b - 2 * j by omega) with h | h
        · rw [← h, pow_add, pow_mul]; norm_num
        · rw [← h, pow_add, pow_mul]; norm_num
      push_cast; rw [show ((-1 : ℂ)) ^ (a + b - 2 * j) = (-1) ^ (a + b - 2 * i) by exact_mod_cast hpar]; ring
    rw [hlam, hD]; ring
  · intro i hi hne heq
    obtain ⟨hia, hib, hir⟩ := hmem i hi
    apply hne
    have hc : a + b - 2 * i = r - 1 := by omega
    rw [hc, chebD_root hr, show r - 1 + 1 = r by omega, qnum_self hr]
    simp
  · intro i hi
    obtain ⟨hia, hib, hir⟩ := hmem i hi
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  · intro i hi
    obtain ⟨hia, hib, hir⟩ := hmem i hi
    omega

end Lightlike.TV
