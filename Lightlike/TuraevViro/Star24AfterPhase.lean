import Lightlike.TuraevViro.CraneYetterPrefactorTwist

/-!
# The arithmetic of the phases of the 2-4 move at `0123`

The twist eigenvalue of a channel is a signed power of the crossing coefficient, `λ(m, b; i) = (-1)^i a^{(c(c+2) - m(m+2) -
b(b+2))/2}` with `c = m + b - 2 i` the colour of the channel (`twistEig_tri`). The phase of the crossed slot of the after side
is the product of the eigenvalues of the first two steps of `J1` and a remainder, and that remainder is the product of the inverse
eigenvalues of the first two steps of `J3` and the boundary phase. Both are identities of the exponents of the sign and of the
crossing coefficient, statements about natural numbers only: `phase_sign_J1`, `phase_exp_J1`, `phase_sign_J3`, `phase_exp_J3`
(the exponents are exact halves by the parities of the triads), put together by `sign_pow_mul_three`, `sign_pow_mul_inv`.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

/-- The triangular number `n (n + 1) / 2`, so that `n (n + 2) = n + 2 · triNum n`. -/
def triNum (n : ℕ) : ℕ := n * (n + 1) / 2

/-- `n (n + 2) = n + 2 · triNum n`: the exponent of the crossing coefficient has the parity of the colour. -/
lemma mul_add_two_eq_triNum (n : ℕ) : n * (n + 2) = n + 2 * triNum n := by
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self n
  have e : n * (n + 2) = n * (n + 1) + n := by ring
  unfold triNum
  omega

/-- The channel `i = (m + b - c) / 2` of a triad `(m, b, c)` has `m + b = c + 2 i`, `i ≤ m`, `i ≤ b`. -/
lemma chan_facts {m b c : ℕ} (hp : (m + b + c) % 2 = 0) (h1 : c ≤ m + b) (h2 : m ≤ b + c) (h3 : b ≤ m + c) :
    m + b = c + 2 * ((m + b - c) / 2) ∧ (m + b - c) / 2 ≤ m ∧ (m + b - c) / 2 ≤ b := by
  omega

/-- **The twist eigenvalue of a channel as a signed power**: for a triad `(m, b, c)` (the channel `i = (m + b - c) / 2` of the
legs `m, b`), `λ(m, b; i) = (-1)^i a^{(c(c+2) - m(m+2) - b(b+2))/2}`. -/
lemma twistEig_tri (a : ℂˣ) {m b c : ℕ} (hp : (m + b + c) % 2 = 0) (h1 : c ≤ m + b) (h2 : m ≤ b + c)
    (h3 : b ≤ m + c) :
    twistEig a m b ((m + b - c) / 2) = (-1 : ℂ) ^ (((m + b - c) / 2 : ℕ) : ℤ) *
      (a : ℂ) ^ ((((c * (c + 2) : ℕ) : ℤ) - ((m * (m + 2) : ℕ) : ℤ) - ((b * (b + 2) : ℕ) : ℤ)) / 2) := by
  obtain ⟨hc, him, hib⟩ := chan_facts hp h1 h2 h3
  have hcz : (c : ℤ) = m + b - 2 * (((m + b - c) / 2 : ℕ) : ℤ) := by omega
  generalize (m + b - c) / 2 = i at hc him hib hcz ⊢
  rw [twistEig_eq_zpow a him hib, inv_zpow']
  have hexp : (((c * (c + 2) : ℕ) : ℤ) - ((m * (m + 2) : ℕ) : ℤ) - ((b * (b + 2) : ℕ) : ℤ)) =
      2 * (-(((m : ℤ) + 2) * (i : ℤ) - ((m : ℤ) - 2 * (i : ℤ)) * ((b : ℤ) - (i : ℤ)))) := by
    push_cast
    rw [hcz]
    ring
  rw [hexp, Int.mul_ediv_cancel_left _ (by norm_num)]

/-- A product of a sign power and a power of `a`, split along three factors: equal exponents give equal products. -/
lemma sign_pow_mul_three (a : ℂ) (ha : a ≠ 0) {s₁ s₂ s₃ s₄ e₁ e₂ e₃ e₄ : ℤ} (hs : s₁ = s₂ + s₃ + s₄)
    (he : e₁ = e₂ + e₃ + e₄) :
    (-1 : ℂ) ^ s₁ * a ^ e₁ = ((-1 : ℂ) ^ s₂ * a ^ e₂) * ((-1 : ℂ) ^ s₃ * a ^ e₃) * ((-1 : ℂ) ^ s₄ * a ^ e₄) := by
  have hn : (-1 : ℂ) ≠ 0 := by norm_num
  subst hs he
  simp only [zpow_add₀ hn, zpow_add₀ ha]
  ring

/-- The same with the first two factors inverted: `s₁ = s₄ - s₂ - s₃`, `e₁ = e₄ - e₂ - e₃`. -/
lemma sign_pow_mul_inv (a : ℂ) (ha : a ≠ 0) {s₁ s₂ s₃ s₄ e₁ e₂ e₃ e₄ : ℤ} (hs : s₁ = s₄ - s₂ - s₃)
    (he : e₁ = e₄ - e₂ - e₃) :
    (-1 : ℂ) ^ s₁ * a ^ e₁ = (((-1 : ℂ) ^ s₂ * a ^ e₂) * ((-1 : ℂ) ^ s₃ * a ^ e₃))⁻¹ * ((-1 : ℂ) ^ s₄ * a ^ e₄) := by
  have hn : (-1 : ℂ) ≠ 0 := by norm_num
  subst hs he
  simp only [zpow_sub₀ hn, zpow_sub₀ ha]
  ring

/-- **The signs of `J1`**: the sign exponent of the phase of the crossed slot is the sum of the channel numbers of the first two
steps and the sign exponent of `phaseJ1` (`u, v, p, e` the colours of `134, 145, 135, 345`; `x, T, x₂, y₂` those of
`035, 0345, 034, 045`). -/
lemma phase_sign_J1 {u v p e x T x₂ y₂ : ℕ} (h1 : (x + T + e) % 2 = 0) (h1a : e ≤ x + T) (h2 : (x₂ + y₂ + T) % 2 = 0)
    (h2a : T ≤ x₂ + y₂) (hpar : (u + v + p + e) % 2 = 0) :
    ((((u + v : ℕ) : ℤ) - ((p + e : ℕ) : ℤ)) / 2) =
      (((x + T - e) / 2 : ℕ) : ℤ) + (((x₂ + y₂ - T) / 2 : ℕ) : ℤ) +
        ((((u + v : ℕ) : ℤ) - ((p + x + x₂ + y₂ : ℕ) : ℤ)) / 2) := by
  omega

/-- **The crossing exponents of `J1`.** -/
lemma phase_exp_J1 {u v p e x T x₂ y₂ : ℕ} (h1 : (x + T + e) % 2 = 0) (h2 : (x₂ + y₂ + T) % 2 = 0)
    (hpar : (u + v + p + e) % 2 = 0) :
    ((((p * (p + 2) + e * (e + 2) : ℕ) : ℤ) - ((u * (u + 2) + v * (v + 2) : ℕ) : ℤ)) / 2) =
      ((((e * (e + 2) : ℕ) : ℤ) - ((x * (x + 2) : ℕ) : ℤ) - ((T * (T + 2) : ℕ) : ℤ)) / 2) +
      ((((T * (T + 2) : ℕ) : ℤ) - ((x₂ * (x₂ + 2) : ℕ) : ℤ) - ((y₂ * (y₂ + 2) : ℕ) : ℤ)) / 2) +
      ((((p * (p + 2) + x * (x + 2) + x₂ * (x₂ + 2) + y₂ * (y₂ + 2) : ℕ) : ℤ) -
        ((u * (u + 2) + v * (v + 2) : ℕ) : ℤ)) / 2) := by
  simp only [mul_add_two_eq_triNum]
  omega

/-- **The signs of `J3`** (`w, x₃, y₄` the colours of `0145, 015, 014`; `v = c(145)`). -/
lemma phase_sign_J3 {u v p x x₂ y₂ w x₃ y₄ : ℕ} (h3 : (w + x₃ + v) % 2 = 0) (h3a : v ≤ w + x₃)
    (h4 : (y₂ + y₄ + w) % 2 = 0) (h4a : w ≤ y₂ + y₄) (hpar : (u + v + p + x + x₂ + y₂) % 2 = 0) :
    ((((u + v : ℕ) : ℤ) - ((p + x + x₂ + y₂ : ℕ) : ℤ)) / 2) =
      ((((u + x₃ + y₄ : ℕ) : ℤ) - ((p + x + x₂ : ℕ) : ℤ)) / 2) - (((w + x₃ - v) / 2 : ℕ) : ℤ) -
        (((y₂ + y₄ - w) / 2 : ℕ) : ℤ) := by
  omega

/-- **The crossing exponents of `J3`.** -/
lemma phase_exp_J3 {u v p x x₂ y₂ w x₃ y₄ : ℕ} (h3 : (w + x₃ + v) % 2 = 0) (h4 : (y₂ + y₄ + w) % 2 = 0)
    (hpar : (u + v + p + x + x₂ + y₂) % 2 = 0) :
    ((((p * (p + 2) + x * (x + 2) + x₂ * (x₂ + 2) + y₂ * (y₂ + 2) : ℕ) : ℤ) -
        ((u * (u + 2) + v * (v + 2) : ℕ) : ℤ)) / 2) =
      ((((p * (p + 2) + x * (x + 2) + x₂ * (x₂ + 2) : ℕ) : ℤ) -
        ((u * (u + 2) + x₃ * (x₃ + 2) + y₄ * (y₄ + 2) : ℕ) : ℤ)) / 2) -
      ((((v * (v + 2) : ℕ) : ℤ) - ((w * (w + 2) : ℕ) : ℤ) - ((x₃ * (x₃ + 2) : ℕ) : ℤ)) / 2) -
      ((((w * (w + 2) : ℕ) : ℤ) - ((y₂ * (y₂ + 2) : ℕ) : ℤ) - ((y₄ * (y₄ + 2) : ℕ) : ℤ)) / 2) := by
  simp only [mul_add_two_eq_triNum]
  omega

end Lightlike.TV
