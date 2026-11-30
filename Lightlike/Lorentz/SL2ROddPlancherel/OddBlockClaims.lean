import Mathlib
import Lightlike.Lorentz.SL2ROddPlancherel.OddClaimStep

/-!
# The norm claims of all odd blocks

By induction along the ladder paths from the base block `(1/2, -1/2)` (`oppClaim_zero_zero`), with the induction step
`claimGen_step`: each raising step at index `a` multiplies the spectral weight by `(a + 1/2)² + ρ²`, a lowering step
`ladDown a b = - ladUp (-a) (-b)` is a raising step of the negated type.

* `oppClaim_all s l`: the opposite-sign block `(1/2 + s, -(1/2 + l))`, weight `Wn s * Wn l`;
* `sameClaim_all j k`: the same-sign block `(1/2 + j, 1/2 + k)`, weight `ρ² * Wn j * Wn k`.
-/

open MeasureTheory Set Filter
open scoped ContDiff ComplexConjugate

noncomputable section

namespace Lightlike.Lorentz.SL2ROddPlancherel

open Lightlike.Lorentz.SL2RPlancherel

lemma GoodProf.congrType {P : (ℝ → ℂ) → ℝ → ℂ} {a r a' r' : ℝ} {p : ℕ} (h : GoodProf P a r p)
    (ha : a = a') (hr : r = r') : GoodProf P a' r' p := by
  subst ha; subst hr; exact h

lemma GoodProf.congrFun {P Q : (ℝ → ℂ) → ℝ → ℂ} {a r : ℝ} {p : ℕ} (h : GoodProf P a r p)
    (hPQ : ∀ G ξ, Q G ξ = P G ξ) : GoodProf Q a r p := by
  have e : Q = P := by funext G ξ; exact hPQ G ξ
  rw [e]; exact h

/-- The base profile map is good, of type `(1/2, -1/2)` and order `0`. -/
lemma good_prof0 : GoodProf (fun G => prof0 G) (1 / 2) (-(1 / 2)) 0 := by
  refine ⟨fun G hG => closed_prof0 hG, fun G H c hG hH ξ hξ => ?_, fun G hG ξ hξ => radialCasimir_prof0 hG hξ⟩
  simp only [prof0, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma closed_neg {p : ℕ} {f : ℝ → ℂ} (h : Closed p f) : Closed p (fun ξ => -f ξ) := by
  obtain ⟨u, hu, ⟨R, hR⟩, hfu⟩ := h
  exact ⟨fun v => -u v, hu.neg, ⟨R, fun v hv => by simp [hR v hv]⟩, fun ξ hξ => by simp [hfu ξ hξ]⟩

lemma ladUp_eq_neg_ladDown (a b : ℝ) (F : ℝ → ℂ) (ξ : ℝ) :
    ladUp (-a) (-b) F ξ = -ladDown a b F ξ := by
  rw [ladDown_eq_neg_ladUp, neg_neg]

/-- **A lowering step of a good profile map is good**, of type `(-a + 1, -b)`. -/
lemma GoodProf.down {P : (ℝ → ℂ) → ℝ → ℂ} {a b : ℝ} {p p' : ℕ} (h : GoodProf P a b p)
    (hp' : ∀ G, IsGen G → Closed p' (ladDown a b (P G))) :
    GoodProf (fun G => ladDown a b (P G)) (-a + 1) (-b) p' := by
  have hp'' : ∀ G, IsGen G → Closed p' (ladUp (-a) (-b) (P G)) := fun G hG => by
    have := closed_neg (hp' G hG)
    have e : ladUp (-a) (-b) (P G) = fun ξ => -ladDown a b (P G) ξ := funext fun ξ => ladUp_eq_neg_ladDown a b _ ξ
    rw [e]; exact this
  have := (h.neg.up hp'').negMap
  refine this.congrFun (fun G ξ => ?_)
  rw [ladUp_eq_neg_ladDown]; ring

/-- **The claim step for a lowering step**: the weight is multiplied by `(-a + 1/2)² + ρ²`. -/
theorem claimGen_down {P : (ℝ → ℂ) → ℝ → ℂ} {a b : ℝ} {p p' : ℕ} (h : GoodProf P a b p)
    (hp' : ∀ G, IsGen G → Closed p' (ladDown a b (P G))) {W : ℝ → ℝ} (hW : ClaimGen P W) :
    ClaimGen (fun G => ladDown a b (P G)) (fun ρ => W ρ * ((-a + 1 / 2) ^ 2 + ρ ^ 2)) := by
  have hp'' : ∀ G, IsGen G → Closed p' (ladUp (-a) (-b) (P G)) := fun G hG => by
    have := closed_neg (hp' G hG)
    have e : ladUp (-a) (-b) (P G) = fun ξ => -ladDown a b (P G) ξ := funext fun ξ => ladUp_eq_neg_ladDown a b _ ξ
    rw [e]; exact this
  have := (claimGen_step h.neg hp'' hW).negMap
  intro G hG
  obtain ⟨i, e⟩ := this G hG
  refine ⟨i, ?_⟩
  simpa only [ladUp_eq_neg_ladDown, neg_neg] using e

/-- The good profile map of the lowering chain: `oppLow · l` has type `(1/2, -(1/2 + l))` and order `l`. -/
lemma good_oppLow : ∀ l : ℕ, GoodProf (fun G => oppLow G l) (1 / 2) (-(1 / 2) - l) l
  | 0 => good_prof0.congrType (by norm_num) (by simp)
  | l + 1 => by
    have h1 : GoodProf (fun G => oppLow G l) (-(1 / 2) - l) (1 / 2) l := (good_oppLow l).symm
    have h2 := h1.down (p' := l + 1) (fun G hG => by
      have := closed_oppLow hG (l + 1)
      simpa [oppLow] using this)
    exact ((h2.symm.neg).congrType (by ring) (by push_cast; ring)).congrFun (fun G ξ => rfl)

lemma GoodProf.congrOrder {P : (ℝ → ℂ) → ℝ → ℂ} {a r : ℝ} {p p' : ℕ} (h : GoodProf P a r p) (hp : p = p') :
    GoodProf P a r p' := by
  subst hp; exact h

/-- The good profile map of an opposite-sign block `(1/2 + s, -(1/2 + l))`, of order `|s - l|`. -/
lemma good_oppProf (l : ℕ) : ∀ s : ℕ, GoodProf (fun G => oppProf G s l) (1 / 2 + s) (-(1 / 2) - l)
    (Int.natAbs ((s : ℤ) - l))
  | 0 => ((good_oppLow l).congrType (by simp) rfl).congrOrder (by simp)
  | s + 1 => by
    have h := good_oppProf l s
    have h2 := h.up (p' := Int.natAbs (((s + 1 : ℕ) : ℤ) - l)) (fun G hG => by
      have := closed_oppProf hG (s + 1) l
      simpa [oppProf] using this)
    exact (h2.congrType (by push_cast; ring) rfl).congrFun (fun G ξ => rfl)

/-- The good profile map of the crossing family `(1/2, 1/2 + k)`, of order `k + 1`. -/
lemma good_sameLow : ∀ k : ℕ, GoodProf (fun G => sameLow G k) (1 / 2) (1 / 2 + k) (k + 1)
  | 0 => by
    have h := good_prof0.neg.up (p' := 0 + 1) (fun G hG => by
      simpa [sameLow] using closed_sameLow hG 0)
    refine (h.congrType (a' := 1 / 2) (r' := 1 / 2 + ((0 : ℕ) : ℝ)) (by norm_num) (by norm_num)).congrFun
      (fun G ξ => ?_)
    show ladUp (-(1 / 2)) (1 / 2) (prof0 G) ξ = ladUp (-(1 / 2)) (- -(1 / 2)) (prof0 G) ξ
    rw [neg_neg]
  | k + 1 => by
    have h := (good_sameLow k).symm
    have h2 := h.up (p' := k + 1 + 1) (fun G hG => by
      simpa [sameLow] using closed_sameLow hG (k + 1))
    exact ((h2.symm).congrType (by ring) (by push_cast; ring)).congrFun (fun G ξ => rfl)

/-- The good profile map of a same-sign block `(1/2 + j, 1/2 + k)`, of order `j + k + 1`. -/
lemma good_sameProf (k : ℕ) : ∀ j : ℕ, GoodProf (fun G => sameProf G j k) (1 / 2 + j) (1 / 2 + k) (j + k + 1)
  | 0 => ((good_sameLow k).congrType (by simp) rfl).congrOrder (by simp)
  | j + 1 => by
    have h := good_sameProf k j
    have h2 := h.up (p' := j + 1 + k + 1) (fun G hG => by
      simpa [sameProf] using closed_sameProf hG (j + 1) k)
    exact (h2.congrType (by push_cast; ring) rfl).congrFun (fun G ξ => rfl)

/-- **Piece B1**: a raising step of the opposite-sign block. -/
theorem oppClaim_succ_left (s l : ℕ) (h : OppClaim s l) : OppClaim (s + 1) l := by
  have hp' : ∀ G, IsGen G → Closed (Int.natAbs (((s + 1 : ℕ) : ℤ) - l)) (ladUp (1 / 2 + s) (-(1 / 2) - l)
      (oppProf G s l)) := fun G hG => by
    simpa [oppProf] using closed_oppProf hG (s + 1) l
  have := claimGen_step (good_oppProf l s) hp' ((oppClaim_iff s l).mp h)
  have hw : (fun ρ : ℝ => Wn (s + 1) ρ * Wn l ρ) =
      fun ρ => Wn s ρ * Wn l ρ * (((1 / 2 + s : ℝ) + 1 / 2) ^ 2 + ρ ^ 2) := by
    funext ρ; rw [Wn_succ]; ring
  show ClaimGen (fun G => oppProf G (s + 1) l) (fun ρ => Wn (s + 1) ρ * Wn l ρ)
  rw [hw]
  exact this

/-- **Piece B2**: a lowering step of the second index. -/
theorem oppClaim_succ_right (l : ℕ) (h : OppClaim 0 l) : OppClaim 0 (l + 1) := by
  have h1 : GoodProf (fun G => oppLow G l) (-(1 / 2) - l) (1 / 2) l := (good_oppLow l).symm
  have hp' : ∀ G, IsGen G → Closed (l + 1) (ladDown (-(1 / 2) - l) (1 / 2) (oppLow G l)) := fun G hG => by
    simpa [oppLow] using closed_oppLow hG (l + 1)
  have := claimGen_down h1 hp' ((oppClaim_iff 0 l).mp h)
  have hw : (fun ρ : ℝ => Wn 0 ρ * Wn (l + 1) ρ) =
      fun ρ => Wn 0 ρ * Wn l ρ * ((-(-(1 / 2 : ℝ) - l) + 1 / 2) ^ 2 + ρ ^ 2) := by
    funext ρ; rw [Wn_succ]; ring
  show ClaimGen (fun G => oppLow G (l + 1)) (fun ρ => Wn 0 ρ * Wn (l + 1) ρ)
  rw [hw]
  exact this

/-- **Piece B3**: the crossing step from the base block to the same-sign block `(1/2, 1/2)`. -/
theorem sameClaim_zero_zero (h : OppClaim 0 0) : SameClaim 0 0 := by
  have h0 : GoodProf (fun G => prof0 G) (-(1 / 2)) (1 / 2) 0 :=
    good_prof0.neg.congrType rfl (by norm_num)
  have hp' : ∀ G, IsGen G → Closed (0 + 1) (ladUp (-(1 / 2)) (1 / 2) (prof0 G)) := fun G hG => by
    simpa [sameLow] using closed_sameLow hG 0
  have := claimGen_step h0 hp' ((oppClaim_iff 0 0).mp h)
  have hw : (fun ρ : ℝ => ρ ^ 2 * Wn 0 ρ * Wn 0 ρ) =
      fun ρ => Wn 0 ρ * Wn 0 ρ * ((-(1 / 2 : ℝ) + 1 / 2) ^ 2 + ρ ^ 2) := by
    funext ρ; simp only [Wn_zero]; ring
  show ClaimGen (fun G => sameProf G 0 0) (fun ρ => ρ ^ 2 * Wn 0 ρ * Wn 0 ρ)
  rw [hw]
  exact this

/-- **Piece B4**: a raising step of the second index of a same-sign block. -/
theorem sameClaim_succ_right (k : ℕ) (h : SameClaim 0 k) : SameClaim 0 (k + 1) := by
  have h1 : GoodProf (fun G => sameLow G k) (1 / 2 + k) (1 / 2) (k + 1) := (good_sameLow k).symm
  have hp' : ∀ G, IsGen G → Closed (k + 1 + 1) (ladUp (1 / 2 + k) (1 / 2) (sameLow G k)) := fun G hG => by
    simpa [sameLow] using closed_sameLow hG (k + 1)
  have := claimGen_step h1 hp' ((sameClaim_iff 0 k).mp h)
  have hw : (fun ρ : ℝ => ρ ^ 2 * Wn 0 ρ * Wn (k + 1) ρ) =
      fun ρ => ρ ^ 2 * Wn 0 ρ * Wn k ρ * (((1 / 2 + k : ℝ) + 1 / 2) ^ 2 + ρ ^ 2) := by
    funext ρ; rw [Wn_succ]; ring
  show ClaimGen (fun G => sameLow G (k + 1)) (fun ρ => ρ ^ 2 * Wn 0 ρ * Wn (k + 1) ρ)
  rw [hw]
  exact this

/-- **Piece B5**: a raising step of the first index of a same-sign block. -/
theorem sameClaim_succ_left (j k : ℕ) (h : SameClaim j k) : SameClaim (j + 1) k := by
  have hp' : ∀ G, IsGen G → Closed (j + 1 + k + 1) (ladUp (1 / 2 + j) (1 / 2 + k) (sameProf G j k)) :=
    fun G hG => by simpa [sameProf] using closed_sameProf hG (j + 1) k
  have := claimGen_step (good_sameProf k j) hp' ((sameClaim_iff j k).mp h)
  have hw : (fun ρ : ℝ => ρ ^ 2 * Wn (j + 1) ρ * Wn k ρ) =
      fun ρ => ρ ^ 2 * Wn j ρ * Wn k ρ * (((1 / 2 + j : ℝ) + 1 / 2) ^ 2 + ρ ^ 2) := by
    funext ρ; rw [Wn_succ]; ring
  show ClaimGen (fun G => sameProf G (j + 1) k) (fun ρ => ρ ^ 2 * Wn (j + 1) ρ * Wn k ρ)
  rw [hw]
  exact this

/-- **The norm claim of every opposite-sign odd block.** -/
theorem oppClaim_all : ∀ s l : ℕ, OppClaim s l := by
  intro s l
  have h0 : ∀ l : ℕ, OppClaim 0 l := by
    intro l
    induction l with
    | zero => exact oppClaim_zero_zero
    | succ l ih => exact oppClaim_succ_right l ih
  induction s with
  | zero => exact h0 l
  | succ s ih => exact oppClaim_succ_left s l ih

/-- **The norm claim of every same-sign odd block.** -/
theorem sameClaim_all : ∀ j k : ℕ, SameClaim j k := by
  intro j k
  have h0 : ∀ k : ℕ, SameClaim 0 k := by
    intro k
    induction k with
    | zero => exact sameClaim_zero_zero oppClaim_zero_zero
    | succ k ih => exact sameClaim_succ_right k ih
  induction j with
  | zero => exact h0 k
  | succ j ih => exact sameClaim_succ_left j k ih

end Lightlike.Lorentz.SL2ROddPlancherel
