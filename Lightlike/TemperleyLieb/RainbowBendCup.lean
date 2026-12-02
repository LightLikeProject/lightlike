import Mathlib
import Lightlike.TemperleyLieb.RainbowSlide
import Lightlike.TemperleyLieb.Reflection

/-!
# Bending a vertex against a rainbow of cups

`RainbowSlide.lean` bends a vertex against a rainbow of caps (`nestCap_mul_sh_Vop_bend`, `nestCap_mul_sh_Wop_bend`).
The transposes of these identities for the pairing `pairB` (`Reflection.lean`: caps and cups, `Vop` and `Wop` are
transposes of each other up to powers of `-q`, and the powers agree on both sides) bend a vertex against a rainbow of
cups: a vertex on the partner strands of a rainbow is its dual vertex, legs exchanged, on the first strands.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

private lemma neg_unit_ne_zero (q : kˣ) : (-(q : k)) ≠ 0 := neg_ne_zero.mpr (Units.ne_zero _)

/-- **A vertex on the partner strands of a rainbow of cups**: `sh_e V(a, b; i) · N(0, e) = W(b, a; i) · N(0, a + b)`,
`e = a + b - 2i`. -/
theorem sh_Vop_mul_nestCup_bend (q : kˣ) {a b i : ℕ} (hia : i ≤ a) (hib : i ≤ b)
    (hd : ∀ j, j < max a b → chebD (loopVal q) j ≠ 0)
    (hde : ∀ j, j < a + b - 2 * i → chebD (loopVal q) j ≠ 0) :
    sh (a + b - 2 * i) (Vop q a b i) * nestCup q 0 (a + b - 2 * i) =
      (Wop q b a i * nestCup q 0 (a + b) : Module.End k (ModelSpace k)) := by
  have hq := neg_unit_ne_zero q
  have hcap : ∀ n, Adj (nestCap q 0 n : Module.End k (ModelSpace k)) (nestCup q 0 n) ((-(q : k)) ^ n)⁻¹ :=
    fun n => Adj.symm (fun x y => pairB_nestCup q 0 n x y) (pow_ne_zero _ hq)
  have hW : Adj (sh (a + b - 2 * i) (Wop q a b i) : Module.End k (ModelSpace k)) (sh (a + b - 2 * i) (Vop q a b i))
      ((-(q : k)) ^ i)⁻¹ := (adj_sh_Vop q (a + b - 2 * i) a b i).symm (pow_ne_zero _ hq)
  have hV : Adj (Vop q b a i : Module.End k (ModelSpace k)) (Wop q b a i) ((-(q : k)) ^ i) := by
    simpa only [sh_zero_left] using adj_sh_Vop (k := k) q 0 b a i
  have h1 := (hcap (a + b - 2 * i)).mul hW
  have h2 := (hcap (a + b)).mul hV
  have hb := nestCap_mul_sh_Wop_bend (k := k) q hia hib hd hde
  have hc : ((-(q : k)) ^ (a + b - 2 * i))⁻¹ * ((-(q : k)) ^ i)⁻¹ = ((-(q : k)) ^ (a + b))⁻¹ * (-(q : k)) ^ i := by
    obtain ⟨e, he⟩ : ∃ e, e = a + b - 2 * i := ⟨_, rfl⟩
    rw [← he, show a + b = e + i + i by omega, pow_add, pow_add]
    field_simp
  apply eq_of_pairB
  intro x y
  have k1 := h1 x y
  have k2 := h2 x y
  rw [hb, k2, hc] at k1
  exact (mul_left_cancel₀ (mul_ne_zero (inv_ne_zero (pow_ne_zero _ hq)) (pow_ne_zero _ hq)) k1).symm

/-- **A dual vertex on the partner strands of a rainbow of cups**:
`sh_{a+b} W(a, b; i) · N(0, a + b) = V(b, a; i) · N(0, a + b - 2i)`. -/
theorem sh_Wop_mul_nestCup_bend (q : kˣ) {a b i : ℕ} (hia : i ≤ a) (hib : i ≤ b)
    (hd : ∀ j, j < max a b → chebD (loopVal q) j ≠ 0)
    (hde : ∀ j, j < a + b - 2 * i → chebD (loopVal q) j ≠ 0) :
    sh (a + b) (Wop q a b i) * nestCup q 0 (a + b) =
      (Vop q b a i * nestCup q 0 (a + b - 2 * i) : Module.End k (ModelSpace k)) := by
  have hq := neg_unit_ne_zero q
  have hcap : ∀ n, Adj (nestCap q 0 n : Module.End k (ModelSpace k)) (nestCup q 0 n) ((-(q : k)) ^ n)⁻¹ :=
    fun n => Adj.symm (fun x y => pairB_nestCup q 0 n x y) (pow_ne_zero _ hq)
  have hVs : Adj (sh (a + b) (Vop q a b i) : Module.End k (ModelSpace k)) (sh (a + b) (Wop q a b i))
      ((-(q : k)) ^ i) := adj_sh_Vop q (a + b) a b i
  have hW : Adj (Wop q b a i : Module.End k (ModelSpace k)) (Vop q b a i) ((-(q : k)) ^ i)⁻¹ := by
    have := (adj_sh_Vop (k := k) q 0 b a i).symm (pow_ne_zero _ hq)
    simpa only [sh_zero_left] using this
  have h1 := (hcap (a + b)).mul hVs
  have h2 := (hcap (a + b - 2 * i)).mul hW
  have hb := nestCap_mul_sh_Vop_bend (k := k) q hia hib hd hde
  have hc : ((-(q : k)) ^ (a + b))⁻¹ * (-(q : k)) ^ i = ((-(q : k)) ^ (a + b - 2 * i))⁻¹ * ((-(q : k)) ^ i)⁻¹ := by
    obtain ⟨e, he⟩ : ∃ e, e = a + b - 2 * i := ⟨_, rfl⟩
    rw [← he, show a + b = e + i + i by omega, pow_add, pow_add]
    field_simp
  apply eq_of_pairB
  intro x y
  have k1 := h1 x y
  have k2 := h2 x y
  rw [hb, k2, ← hc] at k1
  exact (mul_left_cancel₀ (mul_ne_zero (inv_ne_zero (pow_ne_zero _ hq)) (pow_ne_zero _ hq)) k1).symm

end Lightlike.TemperleyLieb
