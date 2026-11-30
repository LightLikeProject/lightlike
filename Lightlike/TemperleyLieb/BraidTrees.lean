import Mathlib
import Lightlike.TemperleyLieb.Naturality
import Lightlike.TemperleyLieb.Pentagon

/-!
# The braiding on the tree bases

The bundle crossing of the third block over the first two acts on the two tree bases of the three-block space
(`UL`, `UR`) through the twist eigenvalue of a vertex, `twistEig` (`twist_Vop'`, shifted: `twist_Vop_sh`, with
`sh_bundleX`):

* `braid_UL`: on `U_L(x, y, c; e, d)` it is `λ(x + y - 2e, c; d)` times `U_R(c, x, y; e, d)` (naturality through the
  vertex of the crossed block, then the twist of the second vertex);
* `braid_UR`: on `U_R(x, y, c; f, g)` it is `λ(y, c; f)` times the expansion `Σ F(x, c, y; h, l; f, g) λ(x, c; h)
  U_L(c, x, y; h, l)` (the split bundle, the shifted twist, the expansion of `U_R(x, c, y)`, the twist of the first
  vertex).

Comparing the coefficients of the two gives the hexagon identity of the recoupling coefficients `Fc`.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

theorem sh_crossA (a : kˣ) (s j : ℕ) : sh s (crossA a j) = crossA a (j + s) := by
  unfold crossA cross eA
  rw [sh_add, sh_smul, sh_smul, sh_one, sh_modelE]

theorem sh_strandT (a : kˣ) (s t : ℕ) :
    ∀ n, sh s (strandT (a : k) (eA a) t n) = strandT (a : k) (eA a) (t + s) n
  | 0 => by simp [strandT, sh_one]
  | n + 1 => by
    simp only [strandT]
    rw [sh_mul, sh_strandT a s t n, sh_crossA, show t + n + s = t + s + n by ring]

theorem sh_bundleX (a : kˣ) (s m : ℕ) :
    ∀ n, sh s (bundleX (a : k) (eA a) 0 m n) = bundleX (a : k) (eA a) s m n
  | 0 => by simp [bundleX, sh_one]
  | n + 1 => by
    simp only [bundleX]
    rw [sh_mul, sh_bundleX a s m n, sh_strandT, zero_add, add_comm n s]

/-- **The twist eigenvalue** of the vertex `V(m, b; i)` (for `i ≤ b`, `i ≤ m`):
`(-a^{-(m+2)})^i (a^{m-i} a^{-i})^{b-i} = (-1)^i a^{(c(c+2) - m(m+2) - b(b+2))/2}`, `c = m + b - 2i`. -/
noncomputable def twistEig (a : kˣ) (m b i : ℕ) : k :=
  (-((a : k)⁻¹ ^ (m + 2))) ^ i * ((a : k) ^ (m - i) * (a : k)⁻¹ ^ i) ^ (b - i)

theorem twist_Vop' (a : kˣ) {m b i : ℕ} (him : i ≤ m) (hib : i ≤ b) (hd : ∀ j, chebD (loopVal (a ^ 2)) j ≠ 0) :
    bundleX (a : k) (eA a) 0 m b * Vop (a ^ 2) m b i = twistEig a m b i • Vop (a ^ 2) b m i := by
  obtain ⟨n, rfl⟩ : ∃ n, b = i + n := ⟨b - i, by omega⟩
  rw [twist_Vop a him hd n, twistEig, show i + n - i = n by omega]

/-- The shifted twist. -/
theorem twist_Vop_sh (a : kˣ) (s : ℕ) {m b i : ℕ} (him : i ≤ m) (hib : i ≤ b)
    (hd : ∀ j, chebD (loopVal (a ^ 2)) j ≠ 0) :
    bundleX (a : k) (eA a) s m b * sh s (Vop (a ^ 2) m b i) = twistEig a m b i • sh s (Vop (a ^ 2) b m i) := by
  rw [← sh_bundleX, ← sh_mul, twist_Vop' a him hib hd, sh_smul]

/-- **The braiding of the third block over the first two, on the first tree basis**:
`X(0; x + y, c) U_L(x, y, c; e, d) = λ(x + y - 2e, c; d) U_R(c, x, y; e, d)`. -/
theorem braid_UL (a : kˣ) (hd : ∀ j, chebD (loopVal (a ^ 2)) j ≠ 0) {x y c e d : ℕ} (hex : e ≤ x) (hey : e ≤ y)
    (hdX : d ≤ x + y - 2 * e) (hdc : d ≤ c) :
    bundleX (a : k) (eA a) 0 (x + y) c * UL (a ^ 2) x y c e d =
      twistEig a (x + y - 2 * e) c d • UR (a ^ 2) c x y e d := by
  unfold UL UR
  rw [← mul_assoc, bundleX_Vop_crossed a hex hey, mul_assoc, twist_Vop' a hdX hdc hd, mul_smul_comm]

/-- **The same on the second tree basis**: `X(0; x + y, c) U_R(x, y, c; f, g) = λ(y, c; f) Σ_{h,l} F(x, c, y; h, l; f, g)
λ(x, c; h) U_L(c, x, y; h, l)`. -/
theorem braid_UR [CharZero k] (a : kˣ) (hd : ∀ j, chebD (loopVal (a ^ 2)) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → (((a ^ 2 : kˣ) : k)) ^ (2 * j) ≠ 1) {x y c f g : ℕ} (hxc : 1 ≤ x + c)
    (hfy : f ≤ y) (hfc : f ≤ c) (hgx : g ≤ x) (hgY : g ≤ y + c - 2 * f) :
    bundleX (a : k) (eA a) 0 (x + y) c * UR (a ^ 2) x y c f g =
      twistEig a y c f • ∑ h ∈ Finset.range (x + 1), ∑ l ∈ Finset.range (y + 1),
        (Fc (a ^ 2) x c y h l f g * twistEig a x c h) • UL (a ^ 2) c x y h l := by
  have hδ : loopVal (a ^ 2) ≠ 0 := by simpa [chebD] using hd 1
  unfold UR
  rw [bundleX_split, mul_assoc, ← mul_assoc (bundleX _ _ x y c), twist_Vop_sh a x hfy hfc hd, smul_mul_assoc,
    mul_smul_comm]
  congr 1
  have hUR : sh x (Vop (a ^ 2) c y f) * Vop (a ^ 2) x (y + c - 2 * f) g = UR (a ^ 2) x c y f g := by
    unfold UR; rw [show c + y - 2 * f = y + c - 2 * f by ring]
  rw [hUR, expansion_range (a ^ 2) hδ x c y f g hxc (fun j _ => hd j) (fun j h1 _ => hq2 j h1) hfc hfy hgx
    (by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [mul_smul_comm, mul_smul]
  by_cases h0 : Fc (a ^ 2) x c y h l f g = 0
  · simp [h0]
  obtain ⟨hh', hl'⟩ := Fc_guard h0
  simp only [le_min_iff] at hh' hl'
  congr 1
  unfold UL
  rw [← mul_assoc, twist_Vop' a hh'.1 hh'.2 hd, smul_mul_assoc, show x + c - 2 * h = c + x - 2 * h by ring]

end Lightlike.TemperleyLieb
