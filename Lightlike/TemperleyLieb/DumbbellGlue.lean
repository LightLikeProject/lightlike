import Lightlike.TemperleyLieb.Closed
import Lightlike.TemperleyLieb.FusionIdentity

/-!
# The dumbbell identity and the gluing of closed networks

At generic `q` the identity on two bands `a`, `b` is a sum over the fused channels `c = a + b - 2i`,
`Q(a,b) = Σ_i (Δ_c / θ(a,b,c)) V_i W_i` (`Qab_eq_sum_dumbbell`): a dumbbell, two trivalent vertices joined by a band `c`,
with the weight `Δ_c / θ(a,b,c)` (`dumbbellWeight`), where `θ(a,b,c) = κ Δ_c` is the value of the theta net
(`thetaVal_eq_closedVal`). It is `fusion_identity` with `E_i = κ_i⁻¹ V_i W_i`.

A closed network in which two sub-networks `X` and `Y` meet along the band pair `(a,b)` is the closed value of the word
`X * Q(a,b) * Y`; the gluing identity (`closedVal_glue`) cuts it into dumbbells,
`val(X Q Y) = Σ_i (Δ_c / θ(a,b,c)) val(X V_i W_i Y)`. This is the key step of the Blob Lemma of Crane, Kauffman and Yetter
(*State-sum invariants of 4-manifolds, I*, Lemma 3.5), in the model of the Temperley–Lieb algebra.
-/

open Finsupp

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

lemma closedVal_zero : closedVal (0 : Module.End k (ModelSpace k)) = 0 := by
  simp [closedVal]

/-- The closed value of a finite sum is the sum of the closed values. -/
lemma closedVal_sum {ι : Type*} (s : Finset ι) (Z : ι → Module.End k (ModelSpace k)) :
    closedVal (∑ i ∈ s, Z i) = ∑ i ∈ s, closedVal (Z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [closedVal_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, closedVal_add, ih]

/-- **The theta weight** `θ(a, b, c) = κ Δ_c` of the channel `c = a + b - 2i`. -/
noncomputable def thetaVal (q : kˣ) (a b i : ℕ) : k :=
  kapRec q a b i * chebD (loopVal q) (a + b - 2 * i)

/-- **The dumbbell weight** `Δ_c / θ(a, b, c)` of the channel `c = a + b - 2i`. -/
noncomputable def dumbbellWeight (q : kˣ) (a b i : ℕ) : k :=
  chebD (loopVal q) (a + b - 2 * i) / thetaVal q a b i

/-- The theta weight is the closed value of the theta net. -/
theorem thetaVal_eq_closedVal (q : kˣ) {a b i : ℕ} (hia : i ≤ a) (hib : i ≤ b)
    (hd : ∀ j, j ≤ a + b → chebD (loopVal q) j ≠ 0) :
    thetaVal q a b i =
      closedVal (nestCap q 0 (a + b - 2 * i) * (Wop q a b i * Vop q a b i) * nestCup q 0 (a + b - 2 * i)) :=
  (closedVal_theta q hia hib hd).symm

/-- The dumbbell weight is `κ⁻¹`. -/
theorem dumbbellWeight_eq [CharZero k] (q : kˣ) {a b i : ℕ} (hia : i ≤ a) (hib : i ≤ b)
    (hd : ∀ j, j ≤ a + b → chebD (loopVal q) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ a + b + 1 → (q : k) ^ (2 * j) ≠ 1) :
    dumbbellWeight q a b i = (kapRec q a b i)⁻¹ := by
  have hκ := kapRec_ne (k := k) q i a b hia hib hq2
  have hΔ := hd (a + b - 2 * i) (by omega)
  unfold dumbbellWeight thetaVal
  field_simp

/-- **The dumbbell identity in network form**: `Q(a,b) = Σ_i (Δ_c / θ(a,b,c)) V_i W_i`, the identity on the bands `a`, `b`
as a sum over the fused channels. -/
theorem Qab_eq_sum_dumbbell [CharZero k] (q : kˣ) (a b : ℕ)
    (hd : ∀ j, j ≤ a + b → chebD (loopVal q) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ a + b + 1 → (q : k) ^ (2 * j) ≠ 1) :
    Qab q a b = ∑ i : Fin (min a b + 1), dumbbellWeight q a b i • (Vop q a b i * Wop q a b i) := by
  rw [fusion_identity q a b hd hq2]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hia : (i : ℕ) ≤ a := by have := i.2; omega
  have hib : (i : ℕ) ≤ b := by have := i.2; omega
  rw [dumbbellWeight_eq q hia hib hd hq2]
  rfl

/-- **Gluing along a pair of bands**: the closed value of a network in which two sub-networks `X` and `Y` meet along the
bands `a`, `b` is the sum over the channels of the dumbbell weight times the closed value of the network cut open and
rejoined through a dumbbell. -/
theorem closedVal_glue [CharZero k] (q : kˣ) (a b : ℕ)
    (hd : ∀ j, j ≤ a + b → chebD (loopVal q) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ a + b + 1 → (q : k) ^ (2 * j) ≠ 1)
    (X Y : Module.End k (ModelSpace k)) :
    closedVal (X * Qab q a b * Y) =
      ∑ i : Fin (min a b + 1), dumbbellWeight q a b i * closedVal (X * (Vop q a b i * Wop q a b i) * Y) := by
  rw [Qab_eq_sum_dumbbell q a b hd hq2, Finset.mul_sum, Finset.sum_mul, closedVal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, closedVal_smul]

/-- **Gluing with the theta nets**: the same with the weight written as `Δ_c` over the closed value of the theta net. -/
theorem closedVal_glue_theta [CharZero k] (q : kˣ) (a b : ℕ)
    (hd : ∀ j, j ≤ a + b → chebD (loopVal q) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ a + b + 1 → (q : k) ^ (2 * j) ≠ 1)
    (X Y : Module.End k (ModelSpace k)) :
    closedVal (X * Qab q a b * Y) =
      ∑ i : Fin (min a b + 1), chebD (loopVal q) (a + b - 2 * i) /
        closedVal (nestCap q 0 (a + b - 2 * i) * (Wop q a b i * Vop q a b i) * nestCup q 0 (a + b - 2 * i)) *
          closedVal (X * (Vop q a b i * Wop q a b i) * Y) := by
  rw [closedVal_glue q a b hd hq2]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hia : (i : ℕ) ≤ a := by have := i.2; omega
  have hib : (i : ℕ) ≤ b := by have := i.2; omega
  rw [← thetaVal_eq_closedVal q hia hib hd]
  rfl

end Lightlike.TemperleyLieb
