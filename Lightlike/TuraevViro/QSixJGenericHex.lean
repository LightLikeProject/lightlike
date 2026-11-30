import Mathlib
import Lightlike.TemperleyLieb.BraidTrees
import Lightlike.TuraevViro.QSixJGenericPentagon
import Lightlike.TuraevViro.Hexagon

/-!
# The hexagon identity at a generic angle

At `q = e^{iθ}` (`qE θ`, with `a = e^{iθ/2}`, `qE_half_sq`) the recoupling coefficient `Fc` of the Temperley–Lieb model
is the Kauffman–Lins coefficient on every index with the right indices in range (`Fc_eq_klCoef_qE`, from
`TemperleyLieb.Fc_eq_klCoef`), so the hexagon identity `TemperleyLieb.hexagon_Fc` becomes the hexagon identity of the
Kauffman–Lins coefficients with the twist eigenvalues (`hexagon_klCoef`), for every angle with `sin (nθ) ≠ 0` for
`1 ≤ n ≤ 2(x + y + c) + 6`. The twist eigenvalue at `a = e^{iθ/2}` is `(-1)^i e^{iθE/2}` (`twistEig_qE`), and at the root of unity it is the
braiding eigenvalue `Rbr r m b c` (`twistEig_root`). This is the generic-angle form of the hexagon of the Crane–Yetter braiding; the root of
unity is reached by the limit `θ → π/r`.
-/

open Complex Finset

namespace Lightlike.TV

open Lightlike.TemperleyLieb

/-- `(e^{iθ/2})² = e^{iθ}` as units. -/
theorem qE_half_sq (θ : ℝ) : qE (θ / 2) ^ 2 = qE θ := by
  ext
  simp only [Units.val_pow_eq_pow_val, coe_qE, ← exp_nat_mul]
  congr 1
  push_cast
  ring

/-- `Fc = klCoef` at `q = e^{iθ}` on every index with the right indices in range. -/
theorem Fc_eq_klCoef_qE {θ : ℝ} {a b c e d f d' : ℕ} (hN : 1 ≤ a + b + c)
    (hθ : ∀ n, 1 ≤ n → n ≤ 2 * (a + b + c) + 6 → Real.sin (n * θ) ≠ 0)
    (hfb : f ≤ b) (hfc : f ≤ c) (hda : d' ≤ a) (hdf : d' ≤ b + c - 2 * f) :
    Fc (qE θ) a b c e d f d' = klCoef (qE θ) a b c e d f d' := by
  have h1 : Real.sin θ ≠ 0 := by simpa using hθ 1 le_rfl (by omega)
  have hδ : loopVal (qE θ) ≠ 0 := loopVal_qE_ne_zero (by exact_mod_cast hθ 2 (by omega) (by omega))
  refine Fc_eq_klCoef_of_adm (qE θ) hδ hN (fun j hj => chebD_qE_ne_zero h1 (hθ (j + 1) (by omega) (by omega)))
    hfb hfc hda hdf fun hA => Fc_eq_klCoef (qE θ) a b c e d f d' (fun n h1 h2 => qE_pow_ne_one (hθ n h1 h2)) hA

/-- **The hexagon identity of the Kauffman–Lins coefficients at `q = e^{iθ}`**, with the twist eigenvalues at
`a = e^{iθ/2}`, for `sin (nθ) ≠ 0` (`1 ≤ n ≤ 2(x+y+c)+6`). -/
theorem hexagon_klCoef (θ : ℝ) {x y c f g h l : ℕ}
    (hθ : ∀ n, 1 ≤ n → n ≤ 2 * (x + y + c) + 6 → Real.sin (n * θ) ≠ 0) (hxy : 1 ≤ x + y) (hxc : 1 ≤ x + c)
    (hfy : f ≤ y) (hfc : f ≤ c) (hgx : g ≤ x) (hgY : g ≤ y + c - 2 * f)
    (hhc : h ≤ c) (hhx : h ≤ x) (hlZ : l ≤ c + x - 2 * h) (hly : l ≤ y) :
    ∑ e ∈ range (x + 1), ∑ d ∈ range (c + 1),
        klCoef (qE θ) x y c e d f g * twistEig (qE (θ / 2)) (x + y - 2 * e) c d * klCoef (qE θ) c x y h l e d =
      twistEig (qE (θ / 2)) y c f * twistEig (qE (θ / 2)) x c h * klCoef (qE θ) x c y h l f g := by
  have h1 : Real.sin θ ≠ 0 := by simpa using hθ 1 le_rfl (by omega)
  have key := hexagon_Fc (k := ℂ) (qE (θ / 2)) (N := 2 * (x + y + c) + 5)
    (fun j hj => by rw [qE_half_sq]; exact chebD_qE_ne_zero h1 (hθ (j + 1) (by omega) (by omega)))
    (fun j h1' h2 => by rw [qE_half_sq]; exact qE_pow_ne_one (hθ j h1' (by omega)))
    (by omega) hxy hxc hfy hfc hgx hgY hhc hhx hlZ hly
  rw [qE_half_sq] at key
  rw [← Fc_eq_klCoef_qE (by omega) (fun n h1' h2 => hθ n h1' (by omega)) hfc hfy hgx (by omega), ← key]
  refine sum_congr rfl fun e _ => sum_congr rfl fun d _ => ?_
  have e1 : Fc (qE θ) x y c e d f g = klCoef (qE θ) x y c e d f g :=
    Fc_eq_klCoef_qE (by omega) hθ hfy hfc hgx hgY
  rw [e1]
  by_cases h0 : klCoef (qE θ) x y c e d f g = 0
  · simp [h0]
  have hF : Fc (qE θ) x y c e d f g ≠ 0 := e1 ▸ h0
  obtain ⟨he, hdd⟩ := Fc_guard hF
  simp only [le_min_iff] at he hdd
  rw [Fc_eq_klCoef_qE (by omega) (fun n h1' h2 => hθ n h1' (by omega)) he.1 he.2 hdd.2 (by omega)]

/-- **The twist eigenvalue at `a = e^{iθ/2}`**: `(-1)^i exp(iθ E/2)` with `E = -i(m+2) + (b-i)(m-2i)`. -/
theorem twistEig_qE (θ : ℝ) {m b i : ℕ} (him : i ≤ m) (hib : i ≤ b) :
    twistEig (qE (θ / 2)) m b i =
      (-1 : ℂ) ^ i * exp (I * θ / 2 * ((-(i : ℤ) * (m + 2) + (b - i : ℤ) * (m - 2 * i) : ℤ) : ℂ)) := by
  unfold twistEig
  have hq : ((qE (θ / 2) : ℂˣ) : ℂ) = exp (I * θ / 2) := by rw [coe_qE]; congr 1; push_cast; ring
  have hqi : ((qE (θ / 2) : ℂˣ) : ℂ)⁻¹ = exp (-(I * θ / 2)) := by rw [hq, exp_neg]
  rw [hqi, hq, neg_pow]
  simp only [← exp_nat_mul, mul_pow, ← exp_add, mul_assoc]
  congr 2
  push_cast [Nat.cast_sub him, Nat.cast_sub hib]
  ring

/-- **At the root of unity the twist eigenvalue is the braiding eigenvalue** `R^{m b}_c` (`c = m + b - 2i`). -/
theorem twistEig_root {r : ℕ} (hr : 2 ≤ r) {m b i : ℕ} (him : i ≤ m) (hib : i ≤ b) :
    twistEig (qE (Real.pi / r / 2)) m b i = Rbr r m b (m + b - 2 * i) := by
  rw [twistEig_qE _ him hib]
  unfold Rbr
  rw [show (m + b - (m + b - 2 * i)) / 2 = i by omega]
  congr 2
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  push_cast [Nat.cast_sub (show 2 * i ≤ m + b by omega)]
  field_simp
  ring

end Lightlike.TV
