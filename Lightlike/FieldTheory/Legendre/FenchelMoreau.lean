import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Algebra.Module.StrongTopology
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic

/-!
# The Legendre–Fenchel transform and the Fenchel–Moreau theorem

For an extended-real function `f : X → EReal` on a real normed space `X`, the **Legendre–Fenchel transform** (convex
conjugate) is `f*(φ) = sup_x (φ x − f x)` on the dual `X →L[ℝ] ℝ` (`fenchelConj`), and the biconjugate is
`f**(x) = sup_φ (φ x − f*(φ))` on `X` (`fenchelBiconj`). Convexity of an extended-real function is convexity of its
epigraph `{(x, s) | f x ≤ s}` in `X × ℝ` (`EConvex`), and `f` is proper when it never takes the value `⊥` and is not
identically `⊤` (`EProper`). (In `EReal`, `a − ⊤ = ⊥` for real `a`, so points where `f = ⊤` drop out of the
suprema.)

* `fenchelConj_econvex'`, `fenchelConj_lowerSemicontinuous'`: the conjugate of every extended-real function is convex
  and lower semicontinuous (if `f` takes the value `⊥`, its conjugate is identically `⊤`).
* `fenchelBiconj_le`: `f** ≤ f`.
* **Fenchel–Moreau** (`fenchelBiconj_eq`, `fenchelBiconj_eq_iff`): a proper convex lower-semicontinuous function equals
  its biconjugate; for a proper `f`, `f** = f` if and only if `f` is convex and lower semicontinuous
  (`fenchelMoreau_euclidean` states it on `ℝⁿ`). This is
  C. Clason, *Nonsmooth Analysis and Optimization*, arXiv:1708.04180, Theorem 5.1 (i) and (iii) (chapter 5, p. 44). The space
  `ℝⁿ` is the case `X = EuclideanSpace ℝ (Fin n)`.

The proof separates a point `(x₀, t)` below the graph from the closed convex epigraph in `X × ℝ`
(`geometric_hahn_banach_point_closed`), which gives a continuous affine minorant of `f` above `t` at `x₀`; a
separating hyperplane that is vertical is tilted with an affine minorant found at a point of the domain.

Trust checks on `ℝ`: `fenchelConj_half_sq` (`x²/2` is its own conjugate, `f*(φ) = (φ 1)²/2`) and
`fenchelBiconj_half_sq`; a lower-semicontinuous function that is not convex (`0` at `0`, `1` elsewhere) differs from
its biconjugate at `1` (`fenchelBiconj_ne_of_not_convex`); and a convex function that is not lower semicontinuous
(the indicator of the open interval `(0, 1)`) differs from its biconjugate at `0` (`fenchelBiconj_ne_of_not_lsc`).
-/

open Set Filter
open scoped Topology

namespace Lightlike.FieldTheory

section defs

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]

/-- The epigraph `{(y, s) | f y ≤ s}` of an extended-real function, in `Y × ℝ`. -/
def epi (f : Y → EReal) : Set (Y × ℝ) := {p | f p.1 ≤ (p.2 : EReal)}

/-- An extended-real function is **convex** when its epigraph is convex. -/
def EConvex (f : Y → EReal) : Prop := Convex ℝ (epi f)

/-- An extended-real function is **proper** when it never takes the value `⊥` and is not identically `⊤`. -/
def EProper (f : Y → EReal) : Prop := (∀ y, f y ≠ ⊥) ∧ ∃ y, f y ≠ ⊤

end defs

lemma EReal.eq_top_or_coe {c : EReal} (hc : c ≠ ⊥) : c = ⊤ ∨ ∃ r : ℝ, c = r := by
  induction c using EReal.rec with
  | bot => exact absurd rfl hc
  | coe r => exact Or.inr ⟨r, rfl⟩
  | top => exact Or.inl rfl

/-- `a − c ≤ r` in `EReal` as soon as `a − r ≤ c`. -/
lemma EReal.coe_sub_le_of_le {a r : ℝ} {c : EReal} (h : ((a - r : ℝ) : EReal) ≤ c) : (a : EReal) - c ≤ r := by
  induction c using EReal.rec with
  | bot => exact absurd (le_bot_iff.mp h) (EReal.coe_ne_bot _)
  | coe c =>
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    rw [EReal.coe_le_coe_iff] at h
    linarith
  | top => rw [EReal.sub_top]; exact bot_le

section affine

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] {ι : Type*}

/-- The epigraph of a supremum of continuous affine functions `y ↦ L i y − c i` (with `c i ≠ ⊥`) is convex. -/
theorem econvex_iSup_affine (L : ι → Y → ℝ) (hL : ∀ i, IsLinearMap ℝ (L i)) (c : ι → EReal)
    (hc : ∀ i, c i ≠ ⊥) : EConvex fun y => ⨆ i, ((L i y : ℝ) : EReal) - c i := by
  have he : epi (fun y => ⨆ i, ((L i y : ℝ) : EReal) - c i) =
      ⋂ i, {p : Y × ℝ | ((L i p.1 : ℝ) : EReal) - c i ≤ (p.2 : EReal)} := by
    ext p
    simp [epi, iSup_le_iff]
  rw [EConvex, he]
  refine convex_iInter fun i => ?_
  rcases EReal.eq_top_or_coe (hc i) with h | ⟨r, h⟩
  · have : {p : Y × ℝ | ((L i p.1 : ℝ) : EReal) - c i ≤ (p.2 : EReal)} = univ := by
      ext p; simp [h, EReal.sub_top]
    rw [this]
    exact convex_univ
  · have hlin : IsLinearMap ℝ fun p : Y × ℝ => L i p.1 - p.2 :=
      ⟨fun p q => by simp only [Prod.fst_add, Prod.snd_add, (hL i).map_add]; ring,
        fun a p => by simp only [Prod.smul_fst, Prod.smul_snd, (hL i).map_smul, smul_eq_mul]; ring⟩
    have : {p : Y × ℝ | ((L i p.1 : ℝ) : EReal) - c i ≤ (p.2 : EReal)} = {p | L i p.1 - p.2 ≤ r} := by
      ext p
      simp only [mem_setOf_eq, h, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      constructor <;> intro <;> linarith
    rw [this]
    exact convex_halfSpace_le hlin r

/-- A supremum of continuous affine functions `y ↦ L i y − c i` (with `c i ≠ ⊥`) is lower semicontinuous. -/
theorem lowerSemicontinuous_iSup_affine [TopologicalSpace Y] (L : ι → Y → ℝ) (hL : ∀ i, Continuous (L i)) (c : ι → EReal)
    (hc : ∀ i, c i ≠ ⊥) : LowerSemicontinuous fun y => ⨆ i, ((L i y : ℝ) : EReal) - c i := by
  refine lowerSemicontinuous_iSup fun i => ?_
  rcases EReal.eq_top_or_coe (hc i) with h | ⟨r, h⟩
  · have : (fun y => ((L i y : ℝ) : EReal) - c i) = fun _ => ⊥ := by
      funext y; simp [h, EReal.sub_top]
    rw [this]
    exact lowerSemicontinuous_const
  · have : (fun y => ((L i y : ℝ) : EReal) - c i) = fun y => ((L i y - r : ℝ) : EReal) := by
      funext y; simp [h]
    rw [this]
    exact (continuous_coe_real_ereal.comp ((hL i).sub continuous_const)).lowerSemicontinuous

end affine

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **The Legendre–Fenchel transform** (convex conjugate) `f*(φ) = sup_x (φ x − f x)` on the dual space. -/
noncomputable def fenchelConj (f : X → EReal) (φ : X →L[ℝ] ℝ) : EReal := ⨆ x, ((φ x : ℝ) : EReal) - f x

/-- **The biconjugate** `f**(x) = sup_φ (φ x − f*(φ))`, on `X`. -/
noncomputable def fenchelBiconj (f : X → EReal) (x : X) : EReal :=
  ⨆ φ : X →L[ℝ] ℝ, ((φ x : ℝ) : EReal) - fenchelConj f φ

/-- **The conjugate is convex**, for every `f` that never takes the value `⊥`. -/
theorem fenchelConj_econvex {f : X → EReal} (hf : ∀ x, f x ≠ ⊥) : EConvex (fenchelConj f) :=
  econvex_iSup_affine (fun x (φ : X →L[ℝ] ℝ) => φ x) (fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩) f hf

/-- **The conjugate is lower semicontinuous**, for every `f` that never takes the value `⊥`. -/
theorem fenchelConj_lowerSemicontinuous {f : X → EReal} (hf : ∀ x, f x ≠ ⊥) :
    LowerSemicontinuous (fenchelConj f) :=
  lowerSemicontinuous_iSup_affine (fun x (φ : X →L[ℝ] ℝ) => φ x) (fun x => continuous_eval_const x) f hf

/-- If `f` takes the value `⊥` somewhere, its conjugate is identically `⊤`. -/
theorem fenchelConj_eq_top_of_bot {f : X → EReal} {x₁ : X} (h : f x₁ = ⊥) (φ : X →L[ℝ] ℝ) :
    fenchelConj f φ = ⊤ := by
  refine top_le_iff.mp (le_trans (le_of_eq ?_) (le_iSup (fun x => ((φ x : ℝ) : EReal) - f x) x₁))
  rw [h, EReal.coe_sub_bot]

/-- **The conjugate of every extended-real function is convex.** -/
theorem fenchelConj_econvex' (f : X → EReal) : EConvex (fenchelConj f) := by
  by_cases hf : ∀ x, f x ≠ ⊥
  · exact fenchelConj_econvex hf
  · push Not at hf
    obtain ⟨x₁, h⟩ := hf
    have he : epi (fenchelConj f) = ∅ := by
      ext p
      simp [epi, fenchelConj_eq_top_of_bot h]
    rw [EConvex, he]
    exact convex_empty

/-- **The conjugate of every extended-real function is lower semicontinuous.** -/
theorem fenchelConj_lowerSemicontinuous' (f : X → EReal) : LowerSemicontinuous (fenchelConj f) := by
  by_cases hf : ∀ x, f x ≠ ⊥
  · exact fenchelConj_lowerSemicontinuous hf
  · push Not at hf
    obtain ⟨x₁, h⟩ := hf
    have he : fenchelConj f = fun _ => ⊤ := funext (fenchelConj_eq_top_of_bot h)
    rw [he]
    exact lowerSemicontinuous_const

/-- The conjugate of a proper function never takes the value `⊥`. -/
theorem fenchelConj_ne_bot {f : X → EReal} (hp : EProper f) (φ : X →L[ℝ] ℝ) : fenchelConj f φ ≠ ⊥ := by
  obtain ⟨x₁, h₁⟩ := hp.2
  rcases EReal.eq_top_or_coe (hp.1 x₁) with h | ⟨r, h⟩
  · exact absurd h h₁
  have : ((φ x₁ - r : ℝ) : EReal) ≤ fenchelConj f φ := by
    rw [EReal.coe_sub, ← h]
    exact le_iSup (fun x => ((φ x : ℝ) : EReal) - f x) x₁
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) this

/-- **`f** ≤ f`**, for every `f` that never takes the value `⊥`. -/
theorem fenchelBiconj_le {f : X → EReal} (hf : ∀ x, f x ≠ ⊥) (x : X) : fenchelBiconj f x ≤ f x := by
  refine iSup_le fun φ => ?_
  rcases EReal.eq_top_or_coe (hf x) with h | ⟨r, h⟩
  · rw [h]; exact le_top
  rw [h]
  refine EReal.coe_sub_le_of_le ?_
  rw [EReal.coe_sub, ← h]
  exact le_iSup (fun x => ((φ x : ℝ) : EReal) - f x) x

/-- An affine minorant `ψ + β ≤ f` bounds the biconjugate from below: `ψ x₀ + β ≤ f**(x₀)`. -/
theorem le_fenchelBiconj_of_minorant {f : X → EReal} (ψ : X →L[ℝ] ℝ) (β : ℝ)
    (h : ∀ x, ((ψ x + β : ℝ) : EReal) ≤ f x) (x₀ : X) : ((ψ x₀ + β : ℝ) : EReal) ≤ fenchelBiconj f x₀ := by
  have hc : fenchelConj f ψ ≤ ((-β : ℝ) : EReal) := by
    refine iSup_le fun x => EReal.coe_sub_le_of_le ?_
    have := h x
    calc ((ψ x - -β : ℝ) : EReal) = ((ψ x + β : ℝ) : EReal) := by rw [sub_neg_eq_add]
      _ ≤ f x := this
  calc ((ψ x₀ + β : ℝ) : EReal) = ((ψ x₀ : ℝ) : EReal) - ((-β : ℝ) : EReal) := by
        rw [← EReal.coe_sub, sub_neg_eq_add]
    _ ≤ ((ψ x₀ : ℝ) : EReal) - fenchelConj f ψ := EReal.sub_le_sub le_rfl hc
    _ ≤ fenchelBiconj f x₀ := le_iSup (fun φ : X →L[ℝ] ℝ => ((φ x₀ : ℝ) : EReal) - fenchelConj f φ) ψ

/-- The epigraph of a lower-semicontinuous function is closed. -/
theorem isClosed_epi {f : X → EReal} (hl : LowerSemicontinuous f) : IsClosed (epi f) := by
  have h := hl.isClosed_epigraph
  exact h.preimage (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))

/-- **Separation from the epigraph**: a point `(x₀, t)` outside the closed convex epigraph is separated from it by a
continuous linear functional `(x, s) ↦ φ x + μ s`. -/
theorem exists_sep {f : X → EReal} (hc : EConvex f) (hl : LowerSemicontinuous f) {x₀ : X} {t : ℝ}
    (ht : (t : EReal) < f x₀) :
    ∃ (φ : X →L[ℝ] ℝ) (μ u : ℝ), φ x₀ + μ * t < u ∧ ∀ x (s : ℝ), f x ≤ s → u < φ x + μ * s := by
  have hnot : (x₀, t) ∉ epi f := fun h => (not_le.mpr ht) h
  obtain ⟨ℓ, u, hℓ, hb⟩ := geometric_hahn_banach_point_closed hc (isClosed_epi hl) hnot
  let φ : X →L[ℝ] ℝ := ℓ.comp (ContinuousLinearMap.inl ℝ X ℝ)
  have hdec : ∀ x (s : ℝ), ℓ (x, s) = φ x + ℓ (0, 1) * s := fun x s => by
    have e : ((x, s) : X × ℝ) = (x, 0) + s • ((0 : X), (1 : ℝ)) := by ext <;> simp
    rw [e, map_add, map_smul, smul_eq_mul, mul_comm]
    rfl
  refine ⟨φ, ℓ (0, 1), u, by rw [← hdec]; exact hℓ, fun x s hs => ?_⟩
  rw [← hdec]
  exact hb (x, s) hs

/-- The separation coefficient of the vertical direction is nonnegative. -/
lemma sep_coeff_nonneg {f : X → EReal} (hp : EProper f) {φ : X →L[ℝ] ℝ} {μ u : ℝ}
    (hs : ∀ x (s : ℝ), f x ≤ s → u < φ x + μ * s) : 0 ≤ μ := by
  obtain ⟨x₁, h₁⟩ := hp.2
  rcases EReal.eq_top_or_coe (hp.1 x₁) with h | ⟨r, h⟩
  · exact absurd h h₁
  by_contra hμ
  rw [not_le] at hμ
  set s := max r ((u - φ x₁) / μ)
  have h1 := hs x₁ s (by rw [h]; exact EReal.coe_le_coe_iff.mpr (le_max_left _ _))
  have h2 : μ * s ≤ μ * ((u - φ x₁) / μ) := mul_le_mul_of_nonpos_left (le_max_right _ _) hμ.le
  rw [mul_div_cancel₀ _ hμ.ne] at h2
  linarith

/-- **Non-vertical case**: a separation with a positive vertical coefficient gives an affine minorant above `t` at
`x₀`. -/
lemma minorant_of_pos {f : X → EReal} (hbot : ∀ x, f x ≠ ⊥) {x₀ : X} {t : ℝ} {φ : X →L[ℝ] ℝ} {μ u : ℝ}
    (hμ : 0 < μ)
    (h0 : φ x₀ + μ * t < u) (hs : ∀ x (s : ℝ), f x ≤ s → u < φ x + μ * s) :
    ∃ ψ : X →L[ℝ] ℝ, ∃ β : ℝ, (∀ x, ((ψ x + β : ℝ) : EReal) ≤ f x) ∧ t < ψ x₀ + β := by
  refine ⟨-(μ⁻¹ • φ), μ⁻¹ * u, fun x => ?_, ?_⟩
  · by_cases hx : f x = ⊤
    · rw [hx]; exact le_top
    obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r := by
      rcases EReal.eq_top_or_coe (hbot x) with h | h
      · exact absurd h hx
      · exact h
    rw [hr, EReal.coe_le_coe_iff]
    have := hs x r (by rw [hr])
    simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [← sub_nonneg]
    have e : r - (-(μ⁻¹ * φ x) + μ⁻¹ * u) = μ⁻¹ * (φ x + μ * r - u) := by field_simp; ring
    rw [e]
    exact mul_nonneg (inv_nonneg.mpr hμ.le) (by linarith)
  · simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [← sub_pos]
    have e : -(μ⁻¹ * φ x₀) + μ⁻¹ * u - t = μ⁻¹ * (u - (φ x₀ + μ * t)) := by field_simp; ring
    rw [e]
    exact mul_pos (inv_pos.mpr hμ) (by linarith)

/-- **An affine minorant above any level below `f x₀`**, for a proper convex lower-semicontinuous `f`. The vertical
case is tilted by an affine minorant found at a point of the domain. -/
theorem exists_minorant {f : X → EReal} (hp : EProper f) (hc : EConvex f) (hl : LowerSemicontinuous f) (x₀ : X)
    {t : ℝ} (ht : (t : EReal) < f x₀) :
    ∃ ψ : X →L[ℝ] ℝ, ∃ β : ℝ, (∀ x, ((ψ x + β : ℝ) : EReal) ≤ f x) ∧ t < ψ x₀ + β := by
  obtain ⟨φ, μ, u, h0, hs⟩ := exists_sep hc hl ht
  rcases (sep_coeff_nonneg hp hs).lt_or_eq with hμ | hμ
  · exact minorant_of_pos hp.1 hμ h0 hs
  -- the vertical case `μ = 0`
  subst hμ
  simp only [zero_mul, add_zero] at h0 hs
  -- an affine minorant at a point of the domain
  obtain ⟨x₁, h₁⟩ := hp.2
  obtain ⟨r₁, hr₁⟩ : ∃ r : ℝ, f x₁ = r := by
    rcases EReal.eq_top_or_coe (hp.1 x₁) with h | h
    · exact absurd h h₁
    · exact h
  have ht₁ : ((r₁ - 1 : ℝ) : EReal) < f x₁ := by rw [hr₁, EReal.coe_lt_coe_iff]; linarith
  obtain ⟨φ₁, μ₁, u₁, h₁0, hs₁⟩ := exists_sep hc hl ht₁
  have hμ₁ : 0 < μ₁ := by
    rcases (sep_coeff_nonneg hp hs₁).lt_or_eq with h | h
    · exact h
    · subst h
      have := hs₁ x₁ r₁ (by rw [hr₁])
      simp only [zero_mul, add_zero] at h₁0 this
      linarith
  obtain ⟨ψ₀, β₀, hmin₀, -⟩ := minorant_of_pos hp.1 hμ₁ h₁0 hs₁
  -- tilt it along `u − φ`, which is negative on the domain and positive at `x₀`
  have hd : 0 < u - φ x₀ := by linarith
  set lam : ℝ := max 0 ((t - (ψ₀ x₀ + β₀)) / (u - φ x₀)) + 1
  have hlam : 0 ≤ lam := by positivity
  refine ⟨ψ₀ - lam • φ, β₀ + lam * u, fun x => ?_, ?_⟩
  · by_cases hx : f x = ⊤
    · rw [hx]; exact le_top
    obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r := by
      rcases EReal.eq_top_or_coe (hp.1 x) with h | h
      · exact absurd h hx
      · exact h
    have hux := hs x r (by rw [hr])
    have hm := hmin₀ x
    rw [hr, EReal.coe_le_coe_iff] at hm ⊢
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    nlinarith
  · simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    have h1 : (t - (ψ₀ x₀ + β₀)) / (u - φ x₀) < lam := by
      have := le_max_right 0 ((t - (ψ₀ x₀ + β₀)) / (u - φ x₀)); linarith
    rw [div_lt_iff₀ hd] at h1
    nlinarith

/-- **Fenchel–Moreau**: a proper convex lower-semicontinuous function equals its biconjugate. -/
theorem fenchelBiconj_eq {f : X → EReal} (hp : EProper f) (hc : EConvex f) (hl : LowerSemicontinuous f) :
    fenchelBiconj f = f := by
  funext x₀
  refine le_antisymm (fenchelBiconj_le hp.1 x₀) (not_lt.mp fun h => ?_)
  obtain ⟨t, ht1, ht2⟩ := EReal.lt_iff_exists_real_btwn.mp h
  obtain ⟨ψ, β, hmin, hgt⟩ := exists_minorant hp hc hl x₀ ht2
  have h1 := le_fenchelBiconj_of_minorant ψ β hmin x₀
  have h2 : (t : EReal) < ((ψ x₀ + β : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr hgt
  exact lt_irrefl _ (ht1.trans (h2.trans_le h1))

/-- **Fenchel–Moreau–Rockafellar** (Clason, Theorem 5.1 (iii)): a proper function equals its biconjugate if and only if
it is convex and lower semicontinuous. -/
theorem fenchelBiconj_eq_iff {f : X → EReal} (hp : EProper f) :
    fenchelBiconj f = f ↔ EConvex f ∧ LowerSemicontinuous f := by
  refine ⟨fun h => ?_, fun h => fenchelBiconj_eq hp h.1 h.2⟩
  rw [← h]
  exact ⟨econvex_iSup_affine (fun φ (x : X) => (φ : X →L[ℝ] ℝ) x) (fun φ => ⟨φ.map_add, φ.map_smul⟩)
      (fenchelConj f) (fenchelConj_ne_bot hp),
    lowerSemicontinuous_iSup_affine (fun φ (x : X) => (φ : X →L[ℝ] ℝ) x) (fun φ => φ.continuous)
      (fenchelConj f) (fenchelConj_ne_bot hp)⟩

/-- **Fenchel–Moreau on `ℝⁿ`**: for every extended-real function on `ℝⁿ` (as `EuclideanSpace ℝ (Fin n)`, conjugated
on its dual), the conjugate is convex and lower semicontinuous, and a proper function equals its biconjugate if and only
if it is convex and lower semicontinuous. -/
theorem fenchelMoreau_euclidean (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → EReal) :
    EConvex (fenchelConj f) ∧ LowerSemicontinuous (fenchelConj f) ∧
      (EProper f → (fenchelBiconj f = f ↔ EConvex f ∧ LowerSemicontinuous f)) :=
  ⟨fenchelConj_econvex' f, fenchelConj_lowerSemicontinuous' f, fun hp => fenchelBiconj_eq_iff hp⟩

/-! ### Trust checks on `ℝ` -/

section checks

lemma clm_real_apply (φ : ℝ →L[ℝ] ℝ) (x : ℝ) : φ x = x * φ 1 := by
  rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

/-- **`x²/2` is its own conjugate**: `f*(φ) = (φ 1)²/2` for `f x = x²/2` on `ℝ`. -/
theorem fenchelConj_half_sq (φ : ℝ →L[ℝ] ℝ) :
    fenchelConj (fun x : ℝ => ((x ^ 2 / 2 : ℝ) : EReal)) φ = (((φ 1) ^ 2 / 2 : ℝ) : EReal) := by
  refine le_antisymm (iSup_le fun x => ?_) ?_
  · rw [← EReal.coe_sub, EReal.coe_le_coe_iff, clm_real_apply φ x]
    nlinarith [sq_nonneg (x - φ 1)]
  · refine le_iSup_of_le (φ 1) ?_
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, clm_real_apply φ (φ 1)]
    nlinarith

/-- **The biconjugate of `x²/2` is `x²/2`** (by Fenchel–Moreau: the function is proper, convex and continuous). -/
theorem fenchelBiconj_half_sq :
    fenchelBiconj (fun x : ℝ => ((x ^ 2 / 2 : ℝ) : EReal)) = fun x => ((x ^ 2 / 2 : ℝ) : EReal) := by
  refine fenchelBiconj_eq ⟨fun x => EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩ ?_
    (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous
  have hconv : ConvexOn ℝ univ fun x : ℝ => x ^ 2 / 2 := by
    have := (Even.convexOn_pow (𝕜 := ℝ) even_two).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
    refine this.congr fun x _ => ?_
    simp only [smul_eq_mul]
    ring
  have he : epi (fun x : ℝ => ((x ^ 2 / 2 : ℝ) : EReal)) = {p : ℝ × ℝ | p.1 ∈ univ ∧ p.1 ^ 2 / 2 ≤ p.2} := by
    ext p
    simp [epi, EReal.coe_le_coe_iff]
  rw [EConvex, he]
  exact hconv.convex_epigraph

/-- The non-convex control: `0` at `0` and `1` elsewhere. -/
noncomputable def spikeDown (x : ℝ) : EReal := if x = 0 then 0 else 1

/-- **A non-convex function differs from its biconjugate**: for `spikeDown` (lower semicontinuous, not convex),
`f**(1) ≤ 0 < 1 = f(1)`. -/
theorem fenchelBiconj_ne_of_not_convex : fenchelBiconj spikeDown 1 ≠ spikeDown 1 := by
  have hle : fenchelBiconj spikeDown 1 ≤ 0 := by
    refine iSup_le fun φ => ?_
    rcases le_or_gt (φ 1) 0 with h | h
    · -- `f*(φ) ≥ φ 0 − f 0 = 0`
      have hc : (0 : EReal) ≤ fenchelConj spikeDown φ := by
        refine le_trans ?_ (le_iSup (fun x => ((φ x : ℝ) : EReal) - spikeDown x) 0)
        simp [spikeDown]
      calc ((φ 1 : ℝ) : EReal) - fenchelConj spikeDown φ ≤ ((φ 1 : ℝ) : EReal) - 0 := EReal.sub_le_sub le_rfl hc
        _ ≤ 0 := by rw [sub_zero]; exact EReal.coe_nonpos.mpr h
    · -- `f*(φ) ≥ φ x − 1 = φ 1` at `x = 1 + 1 / φ 1`
      have hx : (1 + 1 / φ 1 : ℝ) ≠ 0 := by positivity
      have hc : ((φ 1 : ℝ) : EReal) ≤ fenchelConj spikeDown φ := by
        have := le_iSup (fun x => ((φ x : ℝ) : EReal) - spikeDown x) (1 + 1 / φ 1)
        simp only [spikeDown, hx, if_false] at this
        refine le_trans (le_of_eq ?_) this
        rw [← EReal.coe_one, ← EReal.coe_sub, clm_real_apply φ (1 + 1 / φ 1)]
        congr 1
        field_simp
        ring
      exact EReal.coe_sub_le_of_le (by rw [sub_zero]; exact hc)
  intro h
  rw [h, spikeDown, if_neg one_ne_zero] at hle
  exact absurd hle (by norm_num)

/-- The non-lower-semicontinuous convex control: the indicator of the open interval `(0, 1)` (`0` on it, `⊤` off it). -/
noncomputable def openIndicator (x : ℝ) : EReal := if x ∈ Ioo (0 : ℝ) 1 then 0 else ⊤

theorem openIndicator_econvex : EConvex openIndicator := by
  have he : epi openIndicator = Ioo (0 : ℝ) 1 ×ˢ Ici 0 := by
    ext ⟨x, s⟩
    by_cases hx : 0 < x ∧ x < 1 <;> simp [epi, openIndicator, mem_Ioo, hx, EReal.coe_nonneg]
  rw [EConvex, he]
  exact (convex_Ioo 0 1).prod (convex_Ici 0)

/-- **A convex function that is not lower semicontinuous differs from its biconjugate**: for the indicator of `(0, 1)`,
`f**(0) ≤ 0 < ⊤ = f(0)`. With `fenchelBiconj_eq` this shows that it is not lower semicontinuous. -/
theorem fenchelBiconj_ne_of_not_lsc : fenchelBiconj openIndicator 0 ≠ openIndicator 0 := by
  have hle : fenchelBiconj openIndicator 0 ≤ 0 := by
    refine iSup_le fun φ => ?_
    -- `f*(φ) ≥ 0`: `a x → 0` as `x → 0⁺` inside `(0, 1)`
    have hc : (0 : EReal) ≤ fenchelConj openIndicator φ := by
      by_contra hneg
      rw [not_le] at hneg
      obtain ⟨s, hs1, hs2⟩ := EReal.lt_iff_exists_real_btwn.mp hneg
      have hs : s < 0 := EReal.coe_lt_coe_iff.mp (by simpa using hs2)
      set a := φ 1
      set x : ℝ := min (1 / 2) (-s / (2 * (|a| + 1)))
      have hx0 : 0 < x := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
      have hx1 : x < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hxs : x ≤ -s / (2 * (|a| + 1)) := min_le_right _ _
      have hval : s < a * x := by
        have h1 : -|a| * x ≤ a * x := by nlinarith [neg_abs_le a]
        have h2 : |a| * x ≤ |a| * (-s / (2 * (|a| + 1))) := mul_le_mul_of_nonneg_left hxs (abs_nonneg a)
        have h3 : |a| * (-s / (2 * (|a| + 1))) < -s := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [abs_nonneg a]
        linarith
      have := le_iSup (fun y => ((φ y : ℝ) : EReal) - openIndicator y) x
      simp only [openIndicator, mem_Ioo, hx0, hx1, and_self, if_true, sub_zero] at this
      rw [clm_real_apply φ x] at this
      have h4 : ((s : ℝ) : EReal) < ((x * a : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
      exact absurd (h4.trans_le this) (not_lt.mpr hs1.le)
    calc ((φ 0 : ℝ) : EReal) - fenchelConj openIndicator φ ≤ ((φ 0 : ℝ) : EReal) - 0 := EReal.sub_le_sub le_rfl hc
      _ = 0 := by simp
  intro h
  rw [h] at hle
  simp [openIndicator] at hle

end checks

end Lightlike.FieldTheory
