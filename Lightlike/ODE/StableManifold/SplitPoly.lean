import Lightlike.ODE.LinearizedStability
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# The stable and unstable factors of a real characteristic polynomial

For a real polynomial `χ` with no complex root on the imaginary axis, `χ` is associated to `q_s * q_u` where every
complex root of `q_s` has negative real part and every complex root of `q_u` has positive real part, and `q_s`, `q_u`
are coprime (`exists_stable_unstable_factors`). The factors are the products of the irreducible real factors of `χ`,
sorted by the sign of the real part of their roots: an irreducible real polynomial has degree at most `2`, and its
complex roots all have the same real part (`re_eq_of_irreducible`).
-/

namespace Lightlike.ODE

open Polynomial Complex

/-- The complex roots of a real polynomial `p`: the `z` with `aeval z p = 0`. -/
abbrev IsCRoot (p : ℝ[X]) (z : ℂ) : Prop := aeval z p = 0

theorem isCRoot_conj {p : ℝ[X]} {z : ℂ} (h : IsCRoot p z) : IsCRoot p (starRingEnd ℂ z) := by
  unfold IsCRoot at *
  have e := Polynomial.aeval_algHom_apply (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) z p
  simp only [AlgEquiv.coe_algHom, Complex.conjAe_coe] at e
  rw [e, h, map_zero]

/-- A real irreducible polynomial has no real root unless it has degree one. -/
theorem natDegree_eq_one_of_isRoot {p : ℝ[X]} (hp : Irreducible p) {r : ℝ} (hr : p.IsRoot r) : p.natDegree = 1 := by
  have hdvd : X - C r ∣ p := Polynomial.dvd_iff_isRoot.mpr hr
  obtain ⟨q, hq⟩ := hdvd
  rcases hp.isUnit_or_isUnit hq with h | h
  · exact absurd h (Polynomial.not_isUnit_X_sub_C r)
  · rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) (h.ne_zero),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_eq_zero_of_isUnit h]

/-- **All complex roots of a real irreducible polynomial have the same real part.** -/
theorem re_eq_of_irreducible {p : ℝ[X]} (hp : Irreducible p) {z w : ℂ} (hz : IsCRoot p z) (hw : IsCRoot p w) :
    z.re = w.re := by
  classical
  have hp0 : p ≠ 0 := hp.ne_zero
  set P : ℂ[X] := p.map (algebraMap ℝ ℂ) with hP
  have hP0 : P ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr hp0
  have hdeg : P.natDegree ≤ 2 := by
    rw [hP, Polynomial.natDegree_map]; exact hp.natDegree_le_two
  have hmem : ∀ u : ℂ, IsCRoot p u → u ∈ P.roots := fun u hu => by
    rw [Polynomial.mem_roots hP0, Polynomial.IsRoot.def, hP, Polynomial.eval_map_algebraMap]; exact hu
  have hcard : P.roots.toFinset.card ≤ 2 :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hdeg)
  by_cases him : z.im = 0
  · -- a real root: the polynomial has degree one, hence a single root
    have hreal : p.IsRoot z.re := by
      have hz' : (z.re : ℂ) = z := Complex.ext rfl (by simp [him])
      have : aeval (algebraMap ℝ ℂ z.re) p = 0 := by rw [Complex.coe_algebraMap, hz']; exact hz
      rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval] at this
      exact (map_eq_zero_iff _ (algebraMap ℝ ℂ).injective).mp this
    have h1 := natDegree_eq_one_of_isRoot hp hreal
    have hc1 : P.roots.toFinset.card ≤ 1 :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans (by
        rw [hP, Polynomial.natDegree_map, h1]))
    have hzw : z = w := by
      by_contra hne
      have hsub : ({z, w} : Finset ℂ) ⊆ P.roots.toFinset := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rw [Multiset.mem_toFinset]
        rcases hu with rfl | rfl
        · exact hmem _ hz
        · exact hmem _ hw
      have := (Finset.card_le_card hsub).trans hc1
      rw [Finset.card_pair hne] at this
      omega
    rw [hzw]
  · -- a non-real root: its conjugate is a second root, and there is no room for a third
    have hzc : z ≠ starRingEnd ℂ z := fun h => him (by
      have := congrArg Complex.im h; simp at this; linarith)
    by_contra hne
    have hw1 : w ≠ z := fun h => hne (by rw [h])
    have hw2 : w ≠ starRingEnd ℂ z := fun h => hne (by rw [h, Complex.conj_re])
    have hsub : ({z, starRingEnd ℂ z, w} : Finset ℂ) ⊆ P.roots.toFinset := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [Multiset.mem_toFinset]
      rcases hu with rfl | rfl | rfl
      · exact hmem _ hz
      · exact hmem _ (isCRoot_conj hz)
      · exact hmem _ hw
    have h3 : ({z, starRingEnd ℂ z, w} : Finset ℂ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hw2.symm]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hzc, hw1.symm⟩
    have := (Finset.card_le_card hsub).trans hcard
    omega

theorem isCRoot_of_dvd {p q : ℝ[X]} (h : p ∣ q) {z : ℂ} (hz : IsCRoot p z) : IsCRoot q z := by
  obtain ⟨r, rfl⟩ := h
  unfold IsCRoot at *
  rw [map_mul, hz, zero_mul]

theorem exists_isCRoot_of_isCRoot_prod {m : Multiset ℝ[X]} {z : ℂ} (h : IsCRoot m.prod z) :
    ∃ f ∈ m, IsCRoot f z := by
  unfold IsCRoot at h
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff] at h
  obtain ⟨f, hf, hf0⟩ := Multiset.mem_map.mp h
  exact ⟨f, hf, hf0⟩

/-- **The stable and unstable factors.** A nonzero real polynomial `χ` with no complex root on the imaginary axis is
associated to `q_s * q_u`, with `q_s`, `q_u` coprime, every complex root of `q_s` in the left half-plane and every
complex root of `q_u` in the right half-plane. -/
theorem exists_stable_unstable_factors {χ : ℝ[X]} (hχ : χ ≠ 0) (hyp : ∀ z, IsCRoot χ z → z.re ≠ 0) :
    ∃ qs qu : ℝ[X], Associated (qs * qu) χ ∧ IsCoprime qs qu ∧ (∀ z, IsCRoot qs z → z.re < 0) ∧
      (∀ z, IsCRoot qu z → 0 < z.re) := by
  classical
  set F := UniqueFactorizationMonoid.factors χ
  set stab : ℝ[X] → Prop := fun f => ∃ z, IsCRoot f z ∧ z.re < 0
  have hirr : ∀ f ∈ F, Irreducible f := fun f hf => UniqueFactorizationMonoid.irreducible_of_factor f hf
  have hdvd : ∀ f ∈ F, f ∣ χ := fun f hf => UniqueFactorizationMonoid.dvd_of_mem_factors hf
  have hs : ∀ z, IsCRoot (F.filter stab).prod z → z.re < 0 := by
    intro z hz
    obtain ⟨f, hf, hfz⟩ := exists_isCRoot_of_isCRoot_prod hz
    obtain ⟨hfF, z0, hz0, hre⟩ := Multiset.mem_filter.mp hf
    rw [re_eq_of_irreducible (hirr f hfF) hfz hz0]; exact hre
  have hu : ∀ z, IsCRoot (F.filter fun f => ¬ stab f).prod z → 0 < z.re := by
    intro z hz
    obtain ⟨f, hf, hfz⟩ := exists_isCRoot_of_isCRoot_prod hz
    obtain ⟨hfF, hns⟩ := Multiset.mem_filter.mp hf
    have hge : 0 ≤ z.re := by
      by_contra hlt; exact hns ⟨z, hfz, not_le.mp hlt⟩
    exact lt_of_le_of_ne hge (hyp z (isCRoot_of_dvd (hdvd f hfF) hfz)).symm
  refine ⟨(F.filter stab).prod, (F.filter fun f => ¬ stab f).prod, ?_, ?_, hs, hu⟩
  · rw [Multiset.prod_filter_mul_prod_filter_not]
    exact UniqueFactorizationMonoid.factors_prod hχ
  · rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℝ ℂ]
    intro a
    by_contra h
    simp only [not_or, not_not] at h
    have h1 := hs a h.1
    have h2 := hu a h.2
    linarith

end Lightlike.ODE
