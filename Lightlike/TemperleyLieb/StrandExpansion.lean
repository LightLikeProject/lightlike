import Mathlib
import Lightlike.TemperleyLieb.StrandWord
import Lightlike.TemperleyLieb.Kappa
import Lightlike.TemperleyLieb.ChannelFusion
import Lightlike.TemperleyLieb.CrossingCup

/-!
# The generators of the network words as combinations of strand words

A formal combination of strand words (`SPoly`) evaluates to the corresponding combination of operators
(`SPoly.eval`); sums, scalars, products and translations of combinations evaluate to sums, scalars, products and
translations (`SPoly.eval_mul`, `SPoly.eval_shift`). The Jones–Wenzl projector `jwAt q s n` is the evaluation of the
combination `jwExp` given by its recursion, the generator `e_i` being the strand word `cup_i cap_i`
(`jwAt_eq_eval`). The nests of cups and caps are single strand words (`nestCup_eq_eval`, `nestCap_eq_eval`), and so
the vertices `Vop`, `Wop` (`Vop_eq_eval`, `Wop_eq_eval`) and the bundle crossings, a crossing being `c + c⁻¹ e_i`
(`bundleX_eq_eval`), are combinations of strand words. With `closedVal_sWordEval`, the closed value of any word of
these generators is a combination of powers of the loop value.

Beyond QU2: every network word of the library (spin networks, 6j and 15j symbols, link diagrams) is a combination of strand words through these expansions.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- A formal combination of strand words. -/
abbrev SPoly (k : Type*) := List (k × List SGen)

/-- The operator of a combination of strand words. -/
noncomputable def SPoly.eval (q : kˣ) (P : SPoly k) : Module.End k (ModelSpace k) :=
  (P.map fun x => x.1 • sWordEval q x.2).sum

/-- The product of two combinations: all products of their words. -/
def SPoly.mul (P Q : SPoly k) : SPoly k := P.flatMap fun x => Q.map fun y => (x.1 * y.1, x.2 ++ y.2)

/-- A scalar multiple of a combination. -/
def SPoly.smul (c : k) (P : SPoly k) : SPoly k := P.map fun x => (c * x.1, x.2)

/-- A generator translated by `s` strands. -/
def SGen.shift (s : ℕ) : SGen → SGen
  | .cup i => .cup (i + s)
  | .cap i => .cap (i + s)

/-- A combination translated by `s` strands. -/
def SPoly.shift (s : ℕ) (P : SPoly k) : SPoly k := P.map fun x => (x.1, x.2.map (SGen.shift s))

/-- The operator of a concatenation of strand words is the product. -/
lemma sWordEval_append (q : kˣ) (t u : List SGen) :
    sWordEval q (t ++ u) = (sWordEval q t * sWordEval q u : Module.End k (ModelSpace k)) := by
  simp [sWordEval, List.map_append, List.prod_append]

/-- The operator of a single word with coefficient one. -/
lemma SPoly.eval_single (q : kˣ) (t : List SGen) :
    SPoly.eval q [((1 : k), t)] = (sWordEval q t : Module.End k (ModelSpace k)) := by
  simp [SPoly.eval]

/-- Sums of combinations evaluate to sums. -/
lemma SPoly.eval_append (q : kˣ) (P Q : SPoly k) : SPoly.eval q (P ++ Q) = SPoly.eval q P + SPoly.eval q Q := by
  simp [SPoly.eval, List.map_append, List.sum_append]

/-- Scalar multiples evaluate to scalar multiples. -/
lemma SPoly.eval_smul (q : kˣ) (c : k) (P : SPoly k) : SPoly.eval q (SPoly.smul c P) = c • SPoly.eval q P := by
  simp only [SPoly.eval, SPoly.smul, List.map_map]
  rw [List.smul_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp [mul_smul]

/-- Multiplying every word of a combination on the left by one coefficient and word. -/
lemma SPoly.eval_map_left (q : kˣ) (x : k × List SGen) (Q : SPoly k) :
    SPoly.eval q (Q.map fun y => (x.1 * y.1, x.2 ++ y.2)) = (x.1 • sWordEval q x.2) * SPoly.eval q Q := by
  induction Q with
  | nil => simp [SPoly.eval]
  | cons y Q ih =>
    have h1 : SPoly.eval q ((y :: Q).map fun y => (x.1 * y.1, x.2 ++ y.2)) =
        (x.1 * y.1) • sWordEval q (x.2 ++ y.2) + SPoly.eval q (Q.map fun y => (x.1 * y.1, x.2 ++ y.2)) := by
      simp [SPoly.eval]
    have h2 : SPoly.eval q (y :: Q) = y.1 • sWordEval q y.2 + SPoly.eval q Q := by simp [SPoly.eval]
    rw [h1, h2, ih, mul_add, sWordEval_append, smul_mul_smul_comm]

/-- Products of combinations evaluate to products. -/
lemma SPoly.eval_mul (q : kˣ) (P Q : SPoly k) : SPoly.eval q (SPoly.mul P Q) = SPoly.eval q P * SPoly.eval q Q := by
  induction P with
  | nil => simp [SPoly.mul, SPoly.eval]
  | cons x P ih =>
    have hx : SPoly.mul (x :: P) Q = (Q.map fun y => (x.1 * y.1, x.2 ++ y.2)) ++ SPoly.mul P Q := by
      simp [SPoly.mul]
    have hP : SPoly.eval q (x :: P) = x.1 • sWordEval q x.2 + SPoly.eval q P := by simp [SPoly.eval]
    rw [hx, SPoly.eval_append, ih, SPoly.eval_map_left, hP, add_mul]

/-- A translated generator is the translated operator. -/
lemma SGen.op_shift (q : kˣ) (s : ℕ) (g : SGen) :
    (g.shift s).op q = (sh s (g.op q) : Module.End k (ModelSpace k)) := by
  cases g <;> simp [SGen.shift, SGen.op, sh_cupOp, sh_capOp]

/-- A translated word is the translated operator. -/
lemma sWordEval_shift (q : kˣ) (s : ℕ) (t : List SGen) :
    sWordEval q (t.map (SGen.shift s)) = (sh s (sWordEval q t) : Module.End k (ModelSpace k)) := by
  induction t with
  | nil => simp [sWordEval, sh_one]
  | cons g t ih =>
    simp only [sWordEval, List.map_cons, List.prod_cons] at ih ⊢
    rw [sh_mul, ← ih, SGen.op_shift]

/-- A translated combination is the translated operator. -/
lemma SPoly.eval_shift (q : kˣ) (s : ℕ) (P : SPoly k) :
    SPoly.eval q (SPoly.shift s P) = (sh s (SPoly.eval q P) : Module.End k (ModelSpace k)) := by
  induction P with
  | nil => simp [SPoly.shift, SPoly.eval, sh_zero]
  | cons x P ih =>
    have h1 : SPoly.eval q (SPoly.shift s (x :: P)) = x.1 • sWordEval q (x.2.map (SGen.shift s)) +
        SPoly.eval q (SPoly.shift s P) := by simp [SPoly.shift, SPoly.eval]
    have h2 : SPoly.eval q (x :: P) = x.1 • sWordEval q x.2 + SPoly.eval q P := by simp [SPoly.eval]
    rw [h1, h2, ih, sWordEval_shift, sh_add, sh_smul]

/-- The generator `e_i` as a strand word: a cup after a cap. -/
lemma modelE_eq_sWordEval (q : kˣ) (i : ℕ) :
    (modelE q i : Module.End k (ModelSpace k)) = sWordEval q [.cup i, .cap i] := by
  simp [sWordEval, SGen.op, cup_cap]

/-- The Jones–Wenzl projector on the strands `s, …, s + n - 1` as a combination of strand words, by its
recursion. -/
noncomputable def jwExp (q : kˣ) (s : ℕ) : ℕ → SPoly k
  | 0 => [(1, [])]
  | 1 => [(1, [])]
  | n + 2 => jwExp q s (n + 1) ++ SPoly.smul (-(chebD (loopVal q) n / chebD (loopVal q) (n + 1)))
      (SPoly.mul (jwExp q s (n + 1)) (SPoly.mul [(1, [SGen.cup (n + s), SGen.cap (n + s)])] (jwExp q s (n + 1))))

/-- **The Jones–Wenzl projector is a combination of strand words.** -/
theorem jwAt_eq_eval (q : kˣ) (s : ℕ) : ∀ n, (jwAt q s n : Module.End k (ModelSpace k)) = SPoly.eval q (jwExp q s n)
  | 0 => by simp [jwAt, jw, jwExp, SPoly.eval, sWordEval]
  | 1 => by simp [jwAt, jw, jwExp, SPoly.eval, sWordEval]
  | n + 2 => by
    have ih := jwAt_eq_eval q s (n + 1)
    have hrec : (jwAt q s (n + 2) : Module.End k (ModelSpace k)) = jwAt q s (n + 1) -
        (chebD (loopVal q) n / chebD (loopVal q) (n + 1)) •
          (jwAt q s (n + 1) * modelE q (n + s) * jwAt q s (n + 1)) := by
      simp only [jwAt, jw]
    rw [hrec, jwExp, SPoly.eval_append, SPoly.eval_smul, SPoly.eval_mul, SPoly.eval_mul, SPoly.eval_single,
      ← ih, ← modelE_eq_sWordEval]
    simp only [mul_assoc]
    exact (sub_eq_add_neg _ _).trans (congrArg _ (neg_smul (M := Module.End k (ModelSpace k))
      (chebD (loopVal q) n / chebD (loopVal q) (n + 1)) _).symm)

/-- The strand word of `i` nested cups at the junction `l`. -/
def nestCupW (l : ℕ) : ℕ → List SGen
  | 0 => []
  | i + 1 => .cup (l + i) :: nestCupW l i

/-- The strand word of `i` nested caps at the junction `l`. -/
def nestCapW (l : ℕ) : ℕ → List SGen
  | 0 => []
  | i + 1 => nestCapW l i ++ [.cap (l + i)]

/-- Nested cups are a strand word. -/
theorem nestCup_eq_eval (q : kˣ) (l : ℕ) : ∀ i,
    (nestCup q l i : Module.End k (ModelSpace k)) = sWordEval q (nestCupW l i)
  | 0 => by simp [nestCup, nestCupW, sWordEval]
  | i + 1 => by
    rw [nestCup, nestCupW, nestCup_eq_eval q l i]
    simp [sWordEval, SGen.op]

/-- Nested caps are a strand word. -/
theorem nestCap_eq_eval (q : kˣ) (l : ℕ) : ∀ i,
    (nestCap q l i : Module.End k (ModelSpace k)) = sWordEval q (nestCapW l i)
  | 0 => by simp [nestCap, nestCapW, sWordEval]
  | i + 1 => by
    rw [nestCap, nestCapW, nestCap_eq_eval q l i, sWordEval_append]
    simp [sWordEval, SGen.op]

/-- The vertex `V(a, b; i)` as a combination of strand words. -/
noncomputable def VopExp (q : kˣ) (a b i : ℕ) : SPoly k :=
  SPoly.mul (SPoly.mul (jwExp q 0 a) (jwExp q a b)) (SPoly.mul [(1, nestCupW (a - i) i)] (jwExp q 0 (a + b - 2 * i)))

/-- **The vertex is a combination of strand words.** -/
theorem Vop_eq_eval (q : kˣ) (a b i : ℕ) :
    (Vop q a b i : Module.End k (ModelSpace k)) = SPoly.eval q (VopExp q a b i) := by
  rw [Vop, Qab, VopExp, SPoly.eval_mul, SPoly.eval_mul, SPoly.eval_mul, SPoly.eval_single, ← jwAt_eq_eval,
    ← jwAt_eq_eval, ← jwAt_eq_eval, ← nestCup_eq_eval, mul_assoc]

/-- The dual vertex `W(a, b; i)` as a combination of strand words. -/
noncomputable def WopExp (q : kˣ) (a b i : ℕ) : SPoly k :=
  SPoly.mul (SPoly.mul (jwExp q 0 (a + b - 2 * i)) [(1, nestCapW (a - i) i)]) (SPoly.mul (jwExp q 0 a) (jwExp q a b))

/-- **The dual vertex is a combination of strand words.** -/
theorem Wop_eq_eval (q : kˣ) (a b i : ℕ) :
    (Wop q a b i : Module.End k (ModelSpace k)) = SPoly.eval q (WopExp q a b i) := by
  rw [Wop, Qab, WopExp, SPoly.eval_mul, SPoly.eval_mul, SPoly.eval_mul, SPoly.eval_single, ← jwAt_eq_eval,
    ← jwAt_eq_eval, ← jwAt_eq_eval, ← nestCap_eq_eval]

/-- A crossing `c + c⁻¹ e_i` as a combination of strand words. -/
def crossExp (c : k) (i : ℕ) : SPoly k := [(c, []), (c⁻¹, [.cup i, .cap i])]

/-- A crossing of the model is a combination of strand words. -/
lemma cross_eq_eval (a : kˣ) (c : k) (i : ℕ) :
    (cross c (eA a) i : Module.End k (ModelSpace k)) = SPoly.eval (a ^ 2) (crossExp c i) := by
  simp [cross, crossExp, SPoly.eval, eA, modelE_eq_sWordEval, sWordEval]

/-- The strand crossing `T(s, m)` as a combination of strand words. -/
def strandTExp (c : k) (s : ℕ) : ℕ → SPoly k
  | 0 => [(1, [])]
  | m + 1 => SPoly.mul (strandTExp c s m) (crossExp c (s + m))

/-- The bundle crossing `X(s; m, n)` as a combination of strand words. -/
def bundleXExp (c : k) (s m : ℕ) : ℕ → SPoly k
  | 0 => [(1, [])]
  | n + 1 => SPoly.mul (strandTExp c (s + n) m) (bundleXExp c s m n)

/-- **The bundle crossing is a combination of strand words.** -/
theorem bundleX_eq_eval (a : kˣ) (c : k) (s m : ℕ) : ∀ n,
    (bundleX c (eA a) s m n : Module.End k (ModelSpace k)) = SPoly.eval (a ^ 2) (bundleXExp c s m n)
  | 0 => by simp [bundleX, bundleXExp, SPoly.eval, sWordEval]
  | n + 1 => by
    have hT : ∀ t, (strandT c (eA a) (s + n) t : Module.End k (ModelSpace k)) =
        SPoly.eval (a ^ 2) (strandTExp c (s + n) t) := by
      intro t
      induction t with
      | zero => simp [strandT, strandTExp, SPoly.eval, sWordEval]
      | succ t ih => rw [strandT, strandTExp, SPoly.eval_mul, ← ih, ← cross_eq_eval]
    rw [bundleX, bundleXExp, SPoly.eval_mul, ← hT, ← bundleX_eq_eval a c s m n]

end Lightlike.TemperleyLieb
