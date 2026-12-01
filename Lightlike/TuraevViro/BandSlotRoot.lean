import Mathlib
import Lightlike.TemperleyLieb.RainbowSlide
import Lightlike.TuraevViro.CraneYetterNet15jRoot
import Lightlike.TuraevViro.Star33OpenWord

/-!
# The fusion identity at the last band of a state, at the root of unity

A closed word `T · sh_s P · B`, where `B` is a state on `s + a + b` strands and the operator `P` acts on its last
`a + b` strands, is the Markov closure of the band: `⟨T · sh_s P · B⟩ = ⟨N*(0, n) · O · P' · N(0, n)⟩` with
`O = T · N(s, n) · N*(s, n) · B`, as soon as `P` slides through the rainbow `N*(s, n)` to `P'`
(`closedVal_band_swap`). For the projector pair, `P' = Q(b, a)`; for a channel, `P' = (V_i W_i)(b, a)`. Then the
fusion identity at the root of unity in its one-sided form (`closedVal_Qab_root_left`) and the symmetry of the
fusion coefficients give the fusion identity in place (`closedVal_band_Qab_root`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

section generic

variable {k : Type*} [Field k]

/-- A word to no strands carries an operator through it. -/
lemma _root_.Lightlike.TemperleyLieb.IsTLWord.carry {q : kˣ} {m : ℕ} {T : Module.End k (ModelSpace k)} (hT : IsTLWord q m 0 T)
    (Y : Module.End k (ModelSpace k)) : T * sh m Y = Y * T := by
  have h := hT.comm_sh Y
  rwa [sh_zero_left] at h

/-- **The last band of a state, closed**: if `P` on the last `n` strands of the state `B` slides through the rainbow
`N*(s, n)` to `P'` on the mirror strands, then `⟨T · sh_s P · B⟩ = ⟨N*(0, n) · (T N(s, n) N*(s, n) B) · P' · N(0, n)⟩`. -/
theorem closedVal_band_swap (q : kˣ) {s n : ℕ} {T B P P' : Module.End k (ModelSpace k)} (hB : IsCreation (s + n) B)
    (hT : ∀ Y : Module.End k (ModelSpace k), T * sh (s + n) Y = Y * T)
    (hP : ∀ Y : Module.End k (ModelSpace k), P * sh n Y = sh n Y * P)
    (hslide : nestCap q s n * sh (s + n) P' = nestCap q s n * sh s P) :
    closedVal (T * sh s P * B) =
      closedVal (nestCap q 0 n * (T * nestCup q s n * nestCap q s n * B) * P' * nestCup q 0 n) := by
  have hB' : IsCreation (s + n) (sh s P * B) := fun Y => by
    have h1 := congrArg (sh s) (hP Y)
    rw [sh_mul, sh_mul, sh_sh] at h1
    rw [mul_assoc, hB Y, ← mul_assoc, h1, mul_assoc]
  have e : T * nestCup q s n * nestCap q s n * B * P' = T * nestCup q s n * nestCap q s n * (sh s P * B) := by
    rw [mul_assoc _ B P', hB P', ← mul_assoc, mul_assoc (T * nestCup q s n), hslide]
    simp only [mul_assoc]
  rw [mul_assoc (nestCap q 0 n) _ P', e, right_closure q hB' hT, mul_assoc]

/-- The projector pair on the last band of a state, closed with its legs exchanged. -/
theorem closedVal_band_Qab_swap (q : kˣ) {s a b : ℕ} (hd : ∀ j, j < max a b → chebD (loopVal q) j ≠ 0)
    {T B : Module.End k (ModelSpace k)} (hB : IsCreation (s + (a + b)) B)
    (hT : ∀ Y : Module.End k (ModelSpace k), T * sh (s + (a + b)) Y = Y * T) :
    closedVal (T * sh s (Qab q a b) * B) =
      closedVal (nestCap q 0 (a + b) * (T * nestCup q s (a + b) * nestCap q s (a + b) * B) * Qab q b a *
        nestCup q 0 (a + b)) := by
  refine closedVal_band_swap q hB hT (fun Y => Qab_comm_sh q le_rfl Y) ?_
  have h := nestCap_mul_Qab_slide (k := k) (a := b) (b := a) q (fun j hj => hd j (by rw [max_comm]; exact hj)) s
  rwa [add_comm b a] at h

/-- A channel on the last band of a state, closed with its legs exchanged. -/
theorem closedVal_band_channel_swap (q : kˣ) {s a b i : ℕ} (hia : i ≤ a) (hib : i ≤ b)
    (hd : ∀ j, j < max a b → chebD (loopVal q) j ≠ 0) (hde : ∀ j, j < a + b - 2 * i → chebD (loopVal q) j ≠ 0)
    {T B : Module.End k (ModelSpace k)} (hB : IsCreation (s + (a + b)) B)
    (hT : ∀ Y : Module.End k (ModelSpace k), T * sh (s + (a + b)) Y = Y * T) :
    closedVal (T * sh s (Vop q a b i * Wop q a b i) * B) =
      closedVal (nestCap q 0 (a + b) * (T * nestCup q s (a + b) * nestCap q s (a + b) * B) *
        (Vop q b a i * Wop q b a i) * nestCup q 0 (a + b)) := by
  have hV := isTLWord_sh_Vop (k := k) q (p := 0) (m := a + b - 2 * i) hia hib (by omega)
  have hW := isTLWord_sh_Wop (k := k) q (p := 0) (m := a + b - 2 * i) hia hib (by omega)
  rw [sh_zero_left, show a + b - 2 * i + 2 * i = a + b by omega] at hV
  rw [sh_zero_left, show a + b - 2 * i + 2 * i = a + b by omega] at hW
  refine closedVal_band_swap q hB hT (fun Y => (hV.mul hW).comm_sh Y) ?_
  have h := nestCap_mul_channel_slide (k := k) (a := b) (b := a) q hib hia
    (fun j hj => hd j (by rw [max_comm]; exact hj)) (fun j hj => hde j (by omega)) s
  rwa [add_comm b a] at h

/-- **The first band of the vacuum cup, closed**: for a costate `L` on `2n` strands and `P` on the left legs of
`N(0, n)`, `⟨L · P · N(0, n)⟩ = ⟨N*(0, n) · (L · N(n, n)) · P · N(0, n)⟩`. -/
theorem closedVal_first_band_swap (q : kˣ) {n : ℕ} {L P : Module.End k (ModelSpace k)}
    (hL : ∀ Y : Module.End k (ModelSpace k), L * sh (n + n) Y = Y * L)
    (hP : ∀ Y : Module.End k (ModelSpace k), P * sh n Y = sh n Y * P) :
    closedVal (L * P * nestCup q 0 n) = closedVal (nestCap q 0 n * (L * nestCup q n n) * P * nestCup q 0 n) := by
  have hB : IsCreation (n + n) (nestCup q 0 n : Module.End k (ModelSpace k)) := fun Y => by
    have h := nestCup_comm_sh (k := k) q (s := 0) (l := 0) le_rfl Y n
    rwa [sh_zero_left, zero_add, two_mul] at h
  have hT : ∀ Y : Module.End k (ModelSpace k), L * P * sh (n + n) Y = Y * (L * P) := fun Y => by
    have h1 := hP (sh n Y)
    rw [sh_sh] at h1
    rw [mul_assoc, h1, ← mul_assoc, hL, mul_assoc]
  have hc : P * nestCup q n n = nestCup q n n * P := by
    have h1 := hP (nestCup q 0 n)
    rwa [sh_nestCup, zero_add] at h1
  have hs : (nestCap q n n : Module.End k (ModelSpace k)) * nestCup q 0 n = 1 := by
    have := nestCap_shift_mul_nestCup (k := k) q 0 n
    rwa [zero_add] at this
  rw [← right_closure q hB hT, mul_assoc (L * P * nestCup q n n), hs, mul_one, mul_assoc L P, hc]
  simp only [mul_assoc]

/-- **The first band of the last cap, closed**: for a state `S` on `2m` strands and `P` on the left legs of
`N*(0, m)`, `⟨N*(0, m) · P · S⟩ = ⟨N*(0, m) · P · (N*(m, m) · S) · N(0, m)⟩`. -/
theorem closedVal_cap_band_swap (q : kˣ) {m : ℕ} {P S : Module.End k (ModelSpace k)} (hS : IsCreation (m + m) S) :
    closedVal (nestCap q 0 m * P * S) = closedVal (nestCap q 0 m * P * (nestCap q m m * S) * nestCup q 0 m) := by
  have h1 := hS (nestCup q 0 m)
  rw [sh_nestCup, zero_add] at h1
  rw [mul_assoc (nestCap q 0 m * P), mul_assoc (nestCap q m m), h1, ← mul_assoc (nestCap q m m),
    nestCap_mul_nestCup_shift, one_mul]

end generic

/-- **The fusion identity at the last band of a state, at the root of unity**: for `q = e^{±iπ/r}`, a state `B` on
`s + a + b` strands and a costate `T` on them (continuous families of words),
`⟨T · sh_s Q(a, b) · B⟩ = Σ_i κ_i⁻¹ ⟨T · sh_s (V_i W_i) · B⟩` over the channels `i` with `a + b - i ≤ r - 2`. -/
theorem closedVal_band_Qab_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {s a b : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b) (ha' : a ≤ r - 2) (hb' : b ≤ r - 2) {T B : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hT : ∀ θ, IsTLWord (qE θ) (s + (a + b)) 0 (T θ)) (hB : ∀ θ, IsTLWord (qE θ) 0 (s + (a + b)) (B θ))
    (hTc : ∀ w, EntryCont (s + (a + b) + w) w T θ₀) (hBc : ∀ w, EntryCont w (s + (a + b) + w) B θ₀) :
    closedVal (T θ₀ * sh s (Qab (qE θ₀) a b) * B θ₀) =
      ∑ i ∈ (Finset.range (min a b + 1)).filter (fun i => a + b - i ≤ r - 2),
        (kapRec (qE θ₀) a b i)⁻¹ * closedVal (T θ₀ * sh s (Vop (qE θ₀) a b i * Wop (qE θ₀) a b i) * B θ₀) := by
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hdm : ∀ j, j < max a b → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj =>
    hd j (by have := max_le ha' hb'; omega)
  set n := a + b with hn
  let O : ℝ → Module.End ℂ (ModelSpace ℂ) := fun θ =>
    T θ * nestCup (qE θ) s n * nestCap (qE θ) s n * B θ
  have hOw : ∀ θ, IsTLWord (qE θ) n n (O θ) := fun θ => by
    have hB' := (hB θ).widen n
    have hT' := (hT θ).widen n
    rw [zero_add] at hB' hT'
    have hc := isTLWord_nestCap (k := ℂ) (qE θ) (l := s) (m := s) le_rfl n
    have hu := isTLWord_nestCup (k := ℂ) (qE θ) (l := s) (m := s) le_rfl n
    rw [show s + 2 * n = s + n + n by ring] at hc hu
    exact ((hT'.mul hu).mul hc).mul hB'
  have hOc : ∀ w, n ≤ w → EntryCont w w O θ₀ := fun w hw => by
    have c1 := (entryCont_nestCap' (l := s) (m := s + w - n) (by omega) θ₀ n).cast_counts
      (show _ = s + n + w by omega) rfl
    have c2 := (entryCont_nestCup (l := s) (c := s + w - n) (by omega) θ₀ n).cast_counts rfl
      (show _ = s + n + w by omega)
    exact ((((hTc w).mul c2).mul c1).mul (hBc w)).congr fun θ => rfl
  have key := closedVal_Qab_root_left (a := b) (b := a) (X := O) hθ₀ hr hb ha hb' ha'
    (fun θ => by rw [add_comm b a]; exact (hOw θ).mem_CSub)
    (by rw [add_comm b a]; exact hOc n le_rfl) (by rw [add_comm b a]; exact hOc (2 * n) (by omega))
  rw [add_comm b a, min_comm] at key
  refine (closedVal_band_Qab_swap (qE θ₀) hdm (hB θ₀).isCreation (hT θ₀).carry).trans (key.trans ?_)
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  have hia : i ≤ a := by have := min_le_left a b; omega
  have hib : i ≤ b := by have := min_le_right a b; omega
  rw [kapRec_comm, closedVal_band_channel_swap (qE θ₀) hia hib hdm (fun j hj => hd j (by omega))
    (hB θ₀).isCreation (hT θ₀).carry]

/-- **The fusion identity at the first band of the vacuum cup, at the root of unity**: for `q = e^{±iπ/r}` and a
costate `L` on `2(a + b)` strands (a continuous family of words),
`⟨L · Q(a, b) · N(0, a + b)⟩ = Σ_i κ_i⁻¹ ⟨L · V_i W_i · N(0, a + b)⟩` over the channels `i` with `a + b - i ≤ r - 2`. -/
theorem closedVal_first_band_Qab_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {a b : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b) (ha' : a ≤ r - 2) (hb' : b ≤ r - 2) {L : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hL : ∀ θ, IsTLWord (qE θ) (a + b + (a + b)) 0 (L θ)) (hLc : ∀ w, EntryCont (a + b + (a + b) + w) w L θ₀) :
    closedVal (L θ₀ * Qab (qE θ₀) a b * nestCup (qE θ₀) 0 (a + b)) =
      ∑ i ∈ (Finset.range (min a b + 1)).filter (fun i => a + b - i ≤ r - 2),
        (kapRec (qE θ₀) a b i)⁻¹ *
          closedVal (L θ₀ * (Vop (qE θ₀) a b i * Wop (qE θ₀) a b i) * nestCup (qE θ₀) 0 (a + b)) := by
  set n := a + b with hn
  let O : ℝ → Module.End ℂ (ModelSpace ℂ) := fun θ => L θ * nestCup (qE θ) n n
  have hOw : ∀ θ, IsTLWord (qE θ) n n (O θ) := fun θ => by
    have hu := isTLWord_nestCup (k := ℂ) (qE θ) (l := n) (m := n) le_rfl n
    rw [show n + 2 * n = n + n + n by ring] at hu
    have hL' := (hL θ).widen n
    rw [zero_add] at hL'
    exact hL'.mul hu
  have hOc : ∀ w, n ≤ w → EntryCont w w O θ₀ := fun w hw => by
    have c1 := (entryCont_nestCup (l := n) (c := w) hw θ₀ n).cast_counts rfl (show _ = n + n + w by omega)
    exact ((hLc w).mul c1).congr fun θ => rfl
  have key := closedVal_Qab_root_left (X := O) hθ₀ hr ha hb ha' hb' (fun θ => (hOw θ).mem_CSub)
    (hOc n le_rfl) (hOc (2 * n) (by omega))
  have hP : ∀ Y : Module.End ℂ (ModelSpace ℂ), Qab (qE θ₀) a b * sh n Y = sh n Y * Qab (qE θ₀) a b :=
    fun Y => Qab_comm_sh _ le_rfl Y
  refine (closedVal_first_band_swap (qE θ₀) (hL θ₀).carry hP).trans (key.trans ?_)
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  have hia : i ≤ a := by have := min_le_left a b; omega
  have hib : i ≤ b := by have := min_le_right a b; omega
  have hV := isTLWord_sh_Vop (k := ℂ) (qE θ₀) (p := 0) (m := a + b - 2 * i) hia hib (by omega)
  have hW := isTLWord_sh_Wop (k := ℂ) (qE θ₀) (p := 0) (m := a + b - 2 * i) hia hib (by omega)
  rw [sh_zero_left, show a + b - 2 * i + 2 * i = a + b by omega] at hV
  rw [sh_zero_left, show a + b - 2 * i + 2 * i = a + b by omega] at hW
  rw [closedVal_first_band_swap (qE θ₀) (hL θ₀).carry (fun Y => (hV.mul hW).comm_sh Y)]

/-- **The fusion identity at the first band of the last cap, at the root of unity**: for `q = e^{±iπ/r}` and a
state `S` on `2(a + b)` strands (a continuous family of words),
`⟨N*(0, a + b) · Q(a, b) · S⟩ = Σ_i κ_i⁻¹ ⟨N*(0, a + b) · V_i W_i · S⟩` over the channels `i` with `a + b - i ≤ r - 2`. -/
theorem closedVal_cap_band_Qab_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {a b : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b) (ha' : a ≤ r - 2) (hb' : b ≤ r - 2) {S : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hS : ∀ θ, IsTLWord (qE θ) 0 (a + b + (a + b)) (S θ)) (hSc : ∀ w, EntryCont w (a + b + (a + b) + w) S θ₀) :
    closedVal (nestCap (qE θ₀) 0 (a + b) * Qab (qE θ₀) a b * S θ₀) =
      ∑ i ∈ (Finset.range (min a b + 1)).filter (fun i => a + b - i ≤ r - 2),
        (kapRec (qE θ₀) a b i)⁻¹ *
          closedVal (nestCap (qE θ₀) 0 (a + b) * (Vop (qE θ₀) a b i * Wop (qE θ₀) a b i) * S θ₀) := by
  set n := a + b with hn
  let O : ℝ → Module.End ℂ (ModelSpace ℂ) := fun θ => nestCap (qE θ) n n * S θ
  have hOw : ∀ θ, IsTLWord (qE θ) n n (O θ) := fun θ => by
    have hc := isTLWord_nestCap (k := ℂ) (qE θ) (l := n) (m := n) le_rfl n
    rw [show n + 2 * n = n + n + n by ring] at hc
    have hS' := (hS θ).widen n
    rw [zero_add] at hS'
    exact hc.mul hS'
  have hOc : ∀ w, n ≤ w → EntryCont w w O θ₀ := fun w hw => by
    have c1 := (entryCont_nestCap' (l := n) (m := w) hw θ₀ n).cast_counts (show _ = n + n + w by omega) rfl
    exact (c1.mul (hSc w)).congr fun θ => rfl
  have key := closedVal_Qab_root (X := fun _ => 1) (Y := O) hθ₀ hr ha hb ha' hb' (fun _ => Subalgebra.one_mem _)
    (fun θ => (hOw θ).mem_CSub) (EntryCont.one _ _) (hOc n le_rfl) (EntryCont.one _ _) (hOc (2 * n) (by omega))
  simp only [mul_one] at key
  refine (closedVal_cap_band_swap (qE θ₀) (hS θ₀).isCreation).trans (key.trans ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [closedVal_cap_band_swap (qE θ₀) (hS θ₀).isCreation]

end Lightlike.TV
