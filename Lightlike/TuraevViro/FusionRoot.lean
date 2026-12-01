import Lightlike.TuraevViro.QSixJGenericPentagon
import Lightlike.TuraevViro.QSixJLimit
import Lightlike.TemperleyLieb.ChannelFusion

/-!
# Fusion at the root of unity: the channels within the level

At `q = e^{iπ/r}` the eigenvalue of the junction is `lamRec = -[a+b-i+1][i]/([a][b])` (`lamRec_root`), and
`[S-i][i] = (cos((S-2i)π/r) - cos(Sπ/r)) / (2 sin²(π/r))` (`qnum_mul_qnum_eq`); for a channel `i` within the level
(`a + b - i ≤ r - 2`) the eigenvalue differs from that of every other channel (`lamRec_ne_root`: a coincidence would
need `i + j = a + b + 1 - r`), so the channel is orthogonal to all the others (`channel_orth_root`).
-/

open Complex Finset Lightlike.TemperleyLieb

namespace Lightlike.TV

lemma sin_root_ne {r n : ℕ} (hr : 2 ≤ r) (h0 : 0 < n) (hn : n < r) : Real.sin (n * (Real.pi / r)) ≠ 0 := by
  have h := qnum_pos hr h0 hn
  unfold qnum at h
  have hs := sin_pi_div_pos hr
  intro hz
  rw [show (n : ℝ) * Real.pi / r = n * (Real.pi / r) by ring, hz, zero_div] at h
  exact lt_irrefl 0 h

/-- The eigenvalue of the junction at the root of unity: `lamRec = -[a+b-i+1][i]/([a][b])`. -/
theorem lamRec_root {r a b i : ℕ} (hr : 2 ≤ r) (hia : i ≤ a) (hib : i ≤ b) (ha : a ≤ r - 2) (hb : b ≤ r - 2) :
    lamRec (qE (Real.pi / r)) a b i =
      ((-(qnum r (a + b - i + 1) * qnum r i) / (qnum r a * qnum r b) : ℝ) : ℂ) := by
  rw [lamRec_eq _ i a b hia hib (fun m h1 h2 => qE_pow_ne_one (sin_root_ne hr (by omega) (by omega))),
    qb_qE, qb_qE, qb_qE, qb_qE, qnG_root, qnG_root, qnG_root, qnG_root]
  push_cast
  ring

lemma qnum_mul_qnum_eq {r : ℕ} (x y : ℕ) :
    qnum r x * qnum r y = (Real.cos (((x : ℝ) - y) * (Real.pi / r)) - Real.cos (((x : ℝ) + y) * (Real.pi / r))) /
      (2 * Real.sin (Real.pi / r) ^ 2) := by
  unfold qnum
  rw [show ((x : ℝ) - y) * (Real.pi / r) = x * Real.pi / r - y * Real.pi / r by ring,
    show ((x : ℝ) + y) * (Real.pi / r) = x * Real.pi / r + y * Real.pi / r by ring, Real.cos_sub, Real.cos_add]
  by_cases hs : Real.sin (Real.pi / r) = 0
  · simp [hs]
  · field_simp
    ring

/-- **The eigenvalues of the channels within the level are simple at the root of unity**: for `i` within the level
(`a + b - i ≤ r - 2`) and any other channel `j`, `lamRec i ≠ lamRec j`. -/
theorem lamRec_ne_root {r a b i j : ℕ} (hr : 2 ≤ r) (hia : i ≤ a) (hib : i ≤ b) (hja : j ≤ a) (hjb : j ≤ b)
    (ha : a ≤ r - 2) (hb : b ≤ r - 2) (hlev : a + b - i ≤ r - 2) (hij : i ≠ j) :
    lamRec (qE (Real.pi / r)) a b i ≠ lamRec (qE (Real.pi / r)) a b j := by
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · exact absurd (by omega : i = j) hij
  rcases Nat.eq_zero_or_pos b with h0' | h0'
  · exact absurd (by omega : i = j) hij
  rw [lamRec_root hr hia hib ha hb, lamRec_root hr hja hjb ha hb]
  intro h
  have hqa := qnum_pos hr (n := a) h0 (by omega)
  have hqb := qnum_pos hr (n := b) h0' (by omega)
  have hs := sin_pi_div_pos hr
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hR : qnum r (a + b - i + 1) * qnum r i = qnum r (a + b - j + 1) * qnum r j := by
    have h' := ofReal_injective h
    field_simp at h'
    linarith
  rw [qnum_mul_qnum_eq, qnum_mul_qnum_eq] at hR
  have hsq : 2 * Real.sin (Real.pi / r) ^ 2 ≠ 0 := by positivity
  have hc : Real.cos ((((a + b - i + 1 : ℕ) : ℝ) - i) * (Real.pi / r)) =
      Real.cos ((((a + b - j + 1 : ℕ) : ℝ) - j) * (Real.pi / r)) := by
    have e1 : (((a + b - i + 1 : ℕ) : ℝ) + i) = ((a + b + 1 : ℕ) : ℝ) := by
      have : a + b - i + 1 + i = a + b + 1 := by omega
      exact_mod_cast this
    have e2 : (((a + b - j + 1 : ℕ) : ℝ) + j) = ((a + b + 1 : ℕ) : ℝ) := by
      have : a + b - j + 1 + j = a + b + 1 := by omega
      exact_mod_cast this
    rw [e1, e2] at hR
    have := (div_left_inj' hsq).mp hR
    linarith
  set ui : ℕ := a + b + 1 - 2 * i with hui
  set uj : ℕ := a + b + 1 - 2 * j with huj
  have ci : (((a + b - i + 1 : ℕ) : ℝ) - i) = (ui : ℝ) := by
    rw [hui, Nat.cast_sub (by omega)]; push_cast [Nat.cast_sub (show i ≤ a + b by omega)]; ring
  have cj : (((a + b - j + 1 : ℕ) : ℝ) - j) = (uj : ℝ) := by
    rw [huj, Nat.cast_sub (by omega)]; push_cast [Nat.cast_sub (show j ≤ a + b by omega)]; ring
  rw [ci, cj] at hc
  have hui_le : ui ≤ r := by omega
  have mem : ∀ u : ℕ, u ≤ r → (u : ℝ) * (Real.pi / r) ∈ Set.Icc 0 Real.pi := by
    intro u hu
    refine ⟨by positivity, ?_⟩
    rw [mul_div_assoc', div_le_iff₀ hr0]
    have : (u : ℝ) ≤ r := by exact_mod_cast hu
    nlinarith [Real.pi_pos]
  by_cases hj' : uj ≤ r
  · have := Real.injOn_cos (mem ui hui_le) (mem uj hj') hc
    have h2 : (ui : ℝ) = uj := by
      have hpr : Real.pi / r ≠ 0 := by positivity
      exact mul_right_cancel₀ hpr this
    have : ui = uj := by exact_mod_cast h2
    omega
  · have refl : ∀ u : ℕ, u ≤ 2 * r →
        Real.cos ((u : ℝ) * (Real.pi / r)) = Real.cos (((2 * r - u : ℕ) : ℝ) * (Real.pi / r)) := by
      intro u hu
      rw [Nat.cast_sub hu]
      push_cast
      rw [show (2 * (r : ℝ) - u) * (Real.pi / r) = 2 * Real.pi - u * (Real.pi / r) by field_simp,
        Real.cos_two_pi_sub]
    have hrefl := refl uj (by omega)
    rw [hrefl] at hc
    have := Real.injOn_cos (mem ui hui_le) (mem (2 * r - uj) (by omega)) hc
    have h2 : (ui : ℝ) = ((2 * r - uj : ℕ) : ℝ) := by
      have hpr : Real.pi / r ≠ 0 := by positivity
      exact mul_right_cancel₀ hpr this
    have : ui = 2 * r - uj := by exact_mod_cast h2
    omega

/-- At the root of unity the loop values `Δ_n`, `n ≤ r - 2`, are nonzero. -/
lemma chebD_root_ne {r n : ℕ} (hr : 2 ≤ r) (hn : n ≤ r - 2) : chebD (loopVal (qE (Real.pi / r))) n ≠ 0 :=
  chebD_qE_ne_zero (by simpa using sin_root_ne hr (n := 1) one_pos (by omega)) (sin_root_ne hr (by omega) (by omega))

/-- **Orthogonality of a channel within the level at the root of unity**: `W_i V_j = 0` for `i` within the level and
every other channel `j` whose projector exists (`a + b - 2j ≤ r - 2`). -/
theorem channel_orth_root {r a b i j : ℕ} (hr : 2 ≤ r) (ha : 1 ≤ a) (hb : 1 ≤ b) (hia : i ≤ a) (hib : i ≤ b)
    (hja : j ≤ a) (hjb : j ≤ b) (ha' : a ≤ r - 2) (hb' : b ≤ r - 2) (hlev : a + b - i ≤ r - 2)
    (hcj : a + b - 2 * j ≤ r - 2) (hij : i ≠ j) :
    Wop (qE (Real.pi / r)) a b i * Vop (qE (Real.pi / r)) a b j = 0 :=
  channel_orth _ a b i j ha hb hia hib hja hjb (fun t ht => chebD_root_ne hr (by omega))
    (lamRec_ne_root hr hia hib hja hjb ha' hb' hlev hij)

end Lightlike.TV
