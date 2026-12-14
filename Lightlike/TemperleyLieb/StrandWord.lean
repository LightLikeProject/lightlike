import Mathlib
import Lightlike.TemperleyLieb.RainbowSlide
import Lightlike.TemperleyLieb.Closed

/-!
# Closed words of single-strand cups and caps evaluate to a power of the loop value

A strand word is a list of single-strand cups `cupOp q i` and caps `capOp q i`; the head of the list acts last.
Applied to the vacuum, the cups made so far form a state `cupsOp q cs (vac k)`, recorded by the list `cs` of their
positions. A cap at `p` meets this state in one of four ways (`capThrough`): it closes the last cup into a loop
(`cap_cup`), it straightens a zigzag with the last cup (`cap_cup_succ`, `cap_succ_cup`), or it lies to the left or
to the right of the last cup and commutes with it after a shift of two (`capOp_mul_cupOp_far`,
`cupOp_mul_capOp_le`). A cap that passes every cup acts on the vacuum and gives `0`.

So every strand word applied to the vacuum is `loopVal q ^ L` times a cup state, computed by `sRun`, and its closed
value is `loopVal q ^ L` when no cup is left and `0` otherwise (`closedVal_sWordEval`). The statement is generic in
the word: no case of a particular word is used.

Beyond QU2: the evaluation of any closed Temperley–Lieb diagram (Kauffman bracket states, Jones polynomial and Turaev–Viro/Crane–Yetter network evaluations) reduces to this loop count.
-/

namespace Lightlike.TemperleyLieb

open Finsupp

variable {k : Type*} [Field k]

/-- A generator of a strand word: a single-strand cup or cap at a position. -/
inductive SGen
  | cup (i : ℕ)
  | cap (i : ℕ)
  deriving DecidableEq

/-- The operator of a generator of a strand word. -/
noncomputable def SGen.op (q : kˣ) : SGen → Module.End k (ModelSpace k)
  | .cup i => cupOp q i
  | .cap i => capOp q i

/-- The operator of a strand word: the product of its generators, the head acting last. -/
noncomputable def sWordEval (q : kˣ) (w : List SGen) : Module.End k (ModelSpace k) :=
  (w.map (SGen.op q)).prod

/-- The product of the cups at the positions of `cs`, the head acting last. -/
noncomputable def cupsOp (q : kˣ) : List ℕ → Module.End k (ModelSpace k)
  | [] => 1
  | c :: cs => cupOp q c * cupsOp q cs

/-- A cap at `p` against the cups `cs` (the head made last): `some (e, cs')` when it meets one of them, with
`e = 1` if it closes a loop and `e = 0` if it straightens a zigzag, and `cs'` the cups left; `none` when it passes
every cup. -/
def capThrough : ℕ → List ℕ → Option (ℕ × List ℕ)
  | _, [] => none
  | p, c :: cs =>
    if p = c then some (1, cs)
    else if p + 1 = c ∨ p = c + 1 then some (0, cs)
    else if p + 2 ≤ c then (capThrough p cs).map fun r => (r.1, (c - 2) :: r.2)
    else (capThrough (p - 2) cs).map fun r => (r.1, c :: r.2)

/-- One generator against a state `(L, cs)`: a cup is recorded, a cap goes through `capThrough`. -/
def sStep : SGen → ℕ × List ℕ → Option (ℕ × List ℕ)
  | .cup i, (L, cs) => some (L, i :: cs)
  | .cap p, (L, cs) => (capThrough p cs).map fun r => (L + r.1, r.2)

/-- The state of a strand word applied to the vacuum: the number of loops closed and the cups left, or `none` when
a cap acts on the vacuum. -/
def sRun : List SGen → Option (ℕ × List ℕ)
  | [] => some (0, [])
  | g :: w => (sRun w).bind (sStep g)

/-- The loop `cap_i ∘ cup_i` as a scalar multiple. -/
lemma capOp_mul_cupOp_self (q : kˣ) (i : ℕ) (X : Module.End k (ModelSpace k)) :
    capOp q i * (cupOp q i * X) = loopVal q • X := by
  rw [← mul_assoc, cap_cup, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rfl

/-- A cap meeting a cup of the state: `capOp p * cupsOp cs = loopVal q ^ e • cupsOp cs'`. -/
theorem capOp_mul_cupsOp_of_capThrough (q : kˣ) :
    ∀ (cs : List ℕ) (p e : ℕ) (cs' : List ℕ), capThrough p cs = some (e, cs') →
      capOp q p * cupsOp q cs = loopVal q ^ e • cupsOp q cs'
  | [], _, _, _, h => by simp [capThrough] at h
  | c :: cs, p, e, cs', h => by
    unfold capThrough at h
    by_cases h1 : p = c
    · simp only [h1, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      subst h1
      simp only [cupsOp, pow_one]
      exact capOp_mul_cupOp_self q p _
    simp only [h1, ↓reduceIte] at h
    by_cases h2 : p + 1 = c ∨ p = c + 1
    · simp only [h2, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      simp only [cupsOp, pow_zero, one_smul]
      rcases h2 with rfl | rfl
      · rw [← mul_assoc, cap_cup_succ, one_mul]
      · rw [← mul_assoc, cap_succ_cup, one_mul]
    simp only [h2, ↓reduceIte] at h
    by_cases h3 : p + 2 ≤ c
    · simp only [h3, ↓reduceIte] at h
      obtain ⟨r, hr, hre⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hre
      obtain ⟨t, rfl⟩ : ∃ t, c = p + 2 + t := ⟨c - (p + 2), by omega⟩
      have hc : p + 2 + t - 2 = p + t := by omega
      simp only [cupsOp, hc]
      rw [← mul_assoc, capOp_mul_cupOp_far, mul_assoc,
        capOp_mul_cupsOp_of_capThrough q cs p r.1 r.2 hr, mul_smul_comm]
    · simp only [h3, ↓reduceIte] at h
      obtain ⟨r, hr, hre⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hre
      have hp : p = p - 2 + 2 := by omega
      have hcomm : capOp q p * cupOp q c = (cupOp q c * capOp q (p - 2) : Module.End k (ModelSpace k)) := by
        rw [cupOp_mul_capOp_le q (j := c) (s := p - 2) (by omega), ← hp]
      simp only [cupsOp]
      rw [← mul_assoc, hcomm, mul_assoc, capOp_mul_cupsOp_of_capThrough q cs (p - 2) r.1 r.2 hr,
        mul_smul_comm]

/-- A cap on the vacuum gives `0`. -/
lemma capOp_vac (q : kˣ) (p : ℕ) : capOp q p (vac k) = 0 := by
  simp [vac, capBasis, vacSeq, capWeight]

/-- A cap that passes every cup of the state gives `0` on the vacuum. -/
theorem capOp_cupsOp_vac_of_capThrough_none (q : kˣ) :
    ∀ (cs : List ℕ) (p : ℕ), capThrough p cs = none → capOp q p (cupsOp q cs (vac k)) = 0
  | [], p, _ => by simpa [cupsOp] using capOp_vac q p
  | c :: cs, p, h => by
    unfold capThrough at h
    by_cases h1 : p = c
    · simp only [h1, ↓reduceIte] at h; exact absurd h (Option.some_ne_none _)
    simp only [h1, ↓reduceIte] at h
    by_cases h2 : p + 1 = c ∨ p = c + 1
    · simp only [h2, ↓reduceIte] at h; exact absurd h (Option.some_ne_none _)
    simp only [h2, ↓reduceIte] at h
    by_cases h3 : p + 2 ≤ c
    · simp only [h3, ↓reduceIte, Option.map_eq_none_iff] at h
      obtain ⟨t, rfl⟩ : ∃ t, c = p + 2 + t := ⟨c - (p + 2), by omega⟩
      have e := congrArg (fun T : Module.End k (ModelSpace k) => T (cupsOp q cs (vac k)))
        (capOp_mul_cupOp_far (k := k) q p t)
      simp only [Module.End.mul_apply] at e
      simp only [cupsOp, Module.End.mul_apply, e, capOp_cupsOp_vac_of_capThrough_none q cs p h, map_zero]
    · simp only [h3, ↓reduceIte, Option.map_eq_none_iff] at h
      have hp : p = p - 2 + 2 := by omega
      have hcomm : capOp q p * cupOp q c = (cupOp q c * capOp q (p - 2) : Module.End k (ModelSpace k)) := by
        rw [cupOp_mul_capOp_le q (j := c) (s := p - 2) (by omega), ← hp]
      have e := congrArg (fun T : Module.End k (ModelSpace k) => T (cupsOp q cs (vac k))) hcomm
      simp only [Module.End.mul_apply] at e
      simp only [cupsOp, Module.End.mul_apply, e, capOp_cupsOp_vac_of_capThrough_none q cs (p - 2) h,
        map_zero]

/-- **A strand word on the vacuum**: `loopVal q ^ L` times the cup state of `sRun`, or `0` when `sRun` gives
`none`. -/
theorem sWordEval_vac (q : kˣ) : ∀ w : List SGen,
    sWordEval q w (vac k) = match sRun w with
      | Option.some (L, cs) => loopVal q ^ L • cupsOp q cs (vac k)
      | Option.none => 0
  | [] => by simp [sWordEval, sRun, cupsOp]
  | g :: w => by
    have ih := sWordEval_vac q w
    have hev : sWordEval q (g :: w) (vac k) = SGen.op q g (sWordEval q w (vac k)) := by
      simp [sWordEval, Module.End.mul_apply]
    rw [hev, ih]
    simp only [sRun]
    rcases hw : sRun w with _ | ⟨L, cs⟩
    · simp
    · simp only [Option.bind_some]
      cases g with
      | cup i => simp [sStep, SGen.op, cupsOp, Module.End.mul_apply]
      | cap p =>
        simp only [sStep, SGen.op, map_smul]
        rcases hc : capThrough p cs with _ | ⟨e, cs'⟩
        · simp [capOp_cupsOp_vac_of_capThrough_none q cs p hc]
        · have h := capOp_mul_cupsOp_of_capThrough q cs p e cs' hc
          have h' := congrArg (fun T : Module.End k (ModelSpace k) => T (vac k)) h
          simp only [Module.End.mul_apply, LinearMap.smul_apply] at h'
          simp only [Option.map_some, h', smul_smul, pow_add]

/-- A cup never leaves the vacuum sequence in the support: the vacuum coefficient of `cupOp q c v` is `0`. -/
lemma cupOp_apply_vacSeq (q : kˣ) (c : ℕ) (v : ModelSpace k) : cupOp q c v vacSeq = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp [map_add, hu, hw]
  | single σ a =>
    have h1 : insertTwo σ c false true ≠ vacSeq := fun h => by
      have := congrFun h (c + 1); simp [insertTwo, vacSeq] at this
    have h2 : insertTwo σ c true false ≠ vacSeq := fun h => by
      have := congrFun h c; simp [insertTwo, vacSeq] at this
    simp [cupBasis, h1, h2]

/-- The vacuum coefficient of a nonempty cup state is `0`. -/
lemma cupsOp_vac_apply_vacSeq (q : kˣ) (c : ℕ) (cs : List ℕ) :
    cupsOp q (c :: cs) (vac k) vacSeq = 0 := by
  simp [cupsOp, Module.End.mul_apply, cupOp_apply_vacSeq]

/-- **Closed strand words evaluate to a power of the loop value**: the closed value of a strand word is
`loopVal q ^ L` when `sRun` closes `L` loops and leaves no cup, and `0` otherwise. -/
theorem closedVal_sWordEval (q : kˣ) (w : List SGen) :
    closedVal (sWordEval q w) = match sRun w with
      | Option.some (L, []) => loopVal q ^ L
      | _ => 0 := by
  unfold closedVal
  rw [sWordEval_vac q w]
  rcases hw : sRun w with _ | ⟨L, _ | ⟨c, cs⟩⟩
  · simp
  · simp [cupsOp, vac]
  · simp only [Finsupp.smul_apply, cupsOp_vac_apply_vacSeq, smul_zero]

/-- Two nested cups closed by two caps close two loops. -/
example : sRun [.cap 0, .cap 1, .cup 1, .cup 0] = some (2, []) := by decide

/-- A zigzag closed by a cap closes one loop. -/
example : sRun [.cap 0, .cap 2, .cup 1, .cup 0] = some (1, []) := by decide

/-- A cap on the vacuum gives `none`, so the closed value `0`. -/
example : sRun [.cap 0] = none := by decide

end Lightlike.TemperleyLieb
