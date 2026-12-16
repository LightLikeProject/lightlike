import Lightlike.Lorentz.SL2RDiscreteGeneratorL2
import Lightlike.Lorentz.SL2RIrreducible.Discrete

/-!
# The Stone generators of the antiholomorphic discrete series on the Bergman space

For `n ≥ 2` the antiholomorphic discrete series `D_n⁻` (`discreteSeriesMinus n`) is the
holomorphic discrete series `D_n⁺` composed with the outer automorphism `g ↦ J g J`,
`J = diag(1, -1)` (`flipHom`), of `SL(2,ℝ)`, acting on the same Bergman space `A²_n`. This
automorphism fixes the diagonal subgroup `exp(tH)` and inverts the two unipotent subgroups:

  `flipHom (lower t) = lower (-t)`, `flipHom (upper t) = upper (-t)`, `flipHom (expH t) = expH t`.

Hence along the one-parameter subgroups `γ_X`, `X = F, E, H`, the group `D_n⁻(γ_X(t))` is
`D_n⁺(γ_X(s_X t))` with `s_F = s_E = -1`, `s_H = 1` (`curveUDMinus_eq`); each is a strongly
continuous one-parameter unitary group.

The Stone quotient of the time-reversed group `t ↦ U(-t)` at `ψ` is minus the Stone quotient of
`U` at `ψ`, evaluated at `-t` (`generatorQuotient_reverse`). So `U` and its time reversal have the
same generator domain (`domain_reverse`) and `dπ(t ↦ U(-t)) = -dπ(U)` on it (`dpiOf_reverse`).
For `D_n⁻`:

  `dπ⁻(F) = -dπ⁺(F)`, `dπ⁻(E) = -dπ⁺(E)` on the common generator domains, `dπ⁻(H) = dπ⁺(H)`.

The Casimir element `Ω = dπ(H)²/4 + (dπ(E) dπ(F) + dπ(F) dπ(E))/2` is unchanged: the two sign
flips cancel in each product `dπ(E) dπ(F)`, `dπ(F) dπ(E)`.

## Main results

* `flipHom_lower`, `flipHom_upper`, `flipHom_expH`, `flipHom_curve`: the action of `flipHom` on
  the one-parameter subgroups.
* `isOneParameterUnitaryGroup_curveUDMinus`, `isStronglyContinuous_curveUDMinus`:
  `t ↦ D_n⁻(exp(tX))` is a strongly continuous one-parameter unitary group on `A²_n`.
* `generatorQuotient_reverse`, `domain_reverse`, `dpiOf_reverse`: time reversal of a
  one-parameter unitary group, for an arbitrary group `U`.
* `dpiDMinus_F`, `dpiDMinus_E`, `dpiDMinus_H`: the derived actions of `D_n⁻`.
* `casimirDomainDMinus_eq`, `casimirDMinus_eq`: the Casimir domain and the Casimir operator of
  `D_n⁻` agree with those of `D_n⁺`.
* `casimir_discreteMinus_L2`: there is a dense subspace of `A²_n` inside the domain on which the
  Casimir of `D_n⁻` is defined by the Stone generators, on which `Ω = (n/2)(n/2 - 1)`.

## Limits

As for `D_n⁺`, the Casimir value is shown on a dense subspace (the span of the `K`-weight
vectors), not on the full domain of the generators; nothing is said about the closure of `Ω`. The
equivalence of `D_n⁻` with the complex conjugate of `D_n⁺` is not used.
-/

open Filter Topology Lightlike.OperatorAlgebras.Spectral.Stone

noncomputable section

namespace Lightlike.Lorentz.SL2R

/-! ## Time reversal of a one-parameter unitary group -/

section TimeReversal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The map `t ↦ -t` of `ℝ` sends the punctured neighbourhood filter of `0` to itself. -/
lemma tendsto_neg_nhdsNE_zero_real : Tendsto (fun t : ℝ => -t) (𝓝[≠] (0 : ℝ)) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h := (continuous_neg (G := ℝ)).tendsto (0 : ℝ)
    rw [neg_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using ht

/-- **The Stone quotient of the time reversal.** For `Ũ(t) = U(-t)`,
`(1/i)(Ũ(t) ψ - ψ)/t = -(1/i)(U(-t) ψ - ψ)/(-t)`. -/
lemma generatorQuotient_reverse (U : ℝ → (H ≃ₗᵢ[ℂ] H)) (ψ : H) (t : ℝ) :
    generatorQuotient (fun s => U (-s)) ψ t = -generatorQuotient U ψ (-t) := by
  simp only [generatorQuotient, Complex.ofReal_neg, mul_neg, inv_neg, neg_smul, neg_neg]

/-- If the Stone quotients of `U` at `ψ` converge to `χ`, those of the time reversal
`t ↦ U(-t)` converge to `-χ`. -/
lemma tendsto_generatorQuotient_reverse {U : ℝ → (H ≃ₗᵢ[ℂ] H)} {ψ χ : H}
    (h : Tendsto (generatorQuotient U ψ) (𝓝[≠] 0) (𝓝 χ)) :
    Tendsto (generatorQuotient (fun s => U (-s)) ψ) (𝓝[≠] 0) (𝓝 (-χ)) := by
  have e : generatorQuotient (fun s => U (-s)) ψ = fun t => -generatorQuotient U ψ (-t) :=
    funext (generatorQuotient_reverse U ψ)
  rw [e]
  exact (h.comp tendsto_neg_nhdsNE_zero_real).neg

/-- The generator domain of `U` lies in that of its time reversal. -/
lemma domain_le_reverse (U : ℝ → (H ≃ₗᵢ[ℂ] H)) :
    (generator U).domain ≤ (generator (fun s => U (-s))).domain := fun ψ hψ =>
  ((exists_generator_eq_iff _ ψ _).2
    (tendsto_generatorQuotient_reverse ((exists_generator_eq_iff U ψ _).1 ⟨hψ, rfl⟩))).1

/-- **The time reversal `t ↦ U(-t)` has the same generator domain as `U`.** -/
lemma domain_reverse (U : ℝ → (H ≃ₗᵢ[ℂ] H)) :
    (generator (fun s => U (-s))).domain = (generator U).domain := by
  refine le_antisymm ?_ (domain_le_reverse U)
  have h := domain_le_reverse (fun s => U (-s))
  simp only [neg_neg] at h
  exact h

/-- **`dπ` of the time reversal is `-dπ`**: for `ψ` in the generator domain of `U`,
`dπ(t ↦ U(-t)) ψ = -dπ(U) ψ`. -/
lemma dpiOf_reverse {U : ℝ → (H ≃ₗᵢ[ℂ] H)} {ψ : H} (h : ψ ∈ (generator U).domain) :
    dpiOf (fun s => U (-s)) ψ = -dpiOf U ψ := by
  have hq := (exists_generator_eq_iff U ψ _).1 ⟨h, rfl⟩
  rw [dpiOf_eq_of_tendsto (tendsto_generatorQuotient_reverse hq), dpiOf_eq_of_tendsto hq,
    smul_neg]

end TimeReversal

/-! ## The outer automorphism on the one-parameter subgroups -/

/-- `J lower(t) J = lower(-t)`. -/
lemma flipHom_lower (t : ℝ) : flipHom (lower t) = lower (-t) := by
  apply ext_of_entries <;> simp [flipHom, lower]

/-- `J upper(t) J = upper(-t)`. -/
lemma flipHom_upper (t : ℝ) : flipHom (upper t) = upper (-t) := by
  apply ext_of_entries <;> simp [flipHom, upper]

/-- `J exp(tH) J = exp(tH)`. -/
lemma flipHom_expH (t : ℝ) : flipHom (expH t) = expH t := by
  apply ext_of_entries <;> simp [flipHom, expH, diagSL]

/-- The sign `s_X` by which `g ↦ J g J` reparametrises the one-parameter subgroup `γ_X`:
`-1` for `F`, `E` and `+1` for `H`. -/
def DGen.flipSign : DGen → ℝ
  | .F => -1
  | .E => -1
  | .H => 1

/-- `J γ_X(t) J = γ_X(s_X t)`. -/
lemma flipHom_curve (g : DGen) (t : ℝ) : flipHom (g.curve t) = g.curve (g.flipSign * t) := by
  cases g
  · simp only [DGen.curve, DGen.flipSign, flipHom_lower, neg_mul, one_mul]
  · simp only [DGen.curve, DGen.flipSign, flipHom_upper, neg_mul, one_mul]
  · simp only [DGen.curve, DGen.flipSign, flipHom_expH, one_mul]

/-! ## The one-parameter unitary groups of `D_n⁻` -/

/-- **The one-parameter unitary group** `t ↦ D_n⁻(γ_X(t)) = D_n⁺(J γ_X(t) J)` of `A²_n`, for
`X ∈ {F, E, H}`. -/
def curveUDMinus (n : ℕ) (g : DGen) : ℝ → (holoSubmodule n ≃ₗᵢ[ℂ] holoSubmodule n) :=
  fun t => discreteEquiv n (flipHom (g.curve t))

/-- `curveUDMinus` is `D_n⁻` along `γ_X`. -/
lemma curveUDMinus_apply (n : ℕ) (g : DGen) (t : ℝ) (ψ : holoSubmodule n) :
    curveUDMinus n g t ψ = discreteSeriesMinus n (g.curve t) ψ := rfl

/-- `D_n⁻(γ_X(t)) = D_n⁺(γ_X(s_X t))`. -/
lemma curveUDMinus_eq (n : ℕ) (g : DGen) (t : ℝ) :
    curveUDMinus n g t = curveUD n g (g.flipSign * t) := by
  unfold curveUDMinus curveUD
  rw [flipHom_curve]

/-- `D_n⁻(lower t) = D_n⁺(lower(-t))`: the time reversal of the `F`-group. -/
lemma curveUDMinus_F (n : ℕ) : curveUDMinus n .F = fun t => curveUD n .F (-t) := by
  funext t
  rw [curveUDMinus_eq]
  simp [DGen.flipSign]

/-- `D_n⁻(upper t) = D_n⁺(upper(-t))`: the time reversal of the `E`-group. -/
lemma curveUDMinus_E (n : ℕ) : curveUDMinus n .E = fun t => curveUD n .E (-t) := by
  funext t
  rw [curveUDMinus_eq]
  simp [DGen.flipSign]

/-- `D_n⁻(exp tH) = D_n⁺(exp tH)`: the `H`-group is unchanged. -/
lemma curveUDMinus_H (n : ℕ) : curveUDMinus n .H = curveUD n .H := by
  funext t
  rw [curveUDMinus_eq]
  simp [DGen.flipSign]

/-- `t ↦ D_n⁻(γ_X(t))` is a one-parameter unitary group. -/
theorem isOneParameterUnitaryGroup_curveUDMinus (n : ℕ) (g : DGen) :
    IsOneParameterUnitaryGroup (curveUDMinus n g) :=
  isOneParameterUnitaryGroup_discreteEquiv (γ := fun t => flipHom (g.curve t))
    (by simp [DGen.curve_zero]) (fun s t => by simp [DGen.curve_add, map_mul]) n

/-- `t ↦ D_n⁻(γ_X(t))` is strongly continuous. -/
theorem isStronglyContinuous_curveUDMinus (n : ℕ) (g : DGen) :
    IsStronglyContinuous (curveUDMinus n g) :=
  isStronglyContinuous_discreteEquiv (γ := fun t => flipHom (g.curve t))
    (by
      simp only [flipHom_curve]
      exact g.continuous_curve.comp (continuous_const.mul continuous_id)) n

/-! ## The derived action `dπ⁻(X)` and the Casimir of `D_n⁻` -/

/-- **The derived action `dπ⁻(X) = i A_X⁻` on `A²_n`**, for `X ∈ {F, E, H}`, where `A_X⁻` is the
Stone generator of `t ↦ D_n⁻(γ_X(t))`. A total function; it is meaningful on `domDMinus n X`. -/
def dpiDMinus (n : ℕ) (g : DGen) (ψ : holoSubmodule n) : holoSubmodule n :=
  dpiOf (curveUDMinus n g) ψ

/-- The domain of the Stone generator `A_X⁻` of `D_n⁻`. -/
def domDMinus (n : ℕ) (g : DGen) : Submodule ℂ (holoSubmodule n) :=
  (generator (curveUDMinus n g)).domain

/-- The generator domains of `F` agree for `D_n⁺` and `D_n⁻`. -/
lemma domDMinus_F (n : ℕ) : domDMinus n .F = domD n .F := by
  unfold domDMinus domD
  rw [curveUDMinus_F]
  exact domain_reverse (curveUD n .F)

/-- The generator domains of `E` agree for `D_n⁺` and `D_n⁻`. -/
lemma domDMinus_E (n : ℕ) : domDMinus n .E = domD n .E := by
  unfold domDMinus domD
  rw [curveUDMinus_E]
  exact domain_reverse (curveUD n .E)

/-- The generator domains of `H` agree for `D_n⁺` and `D_n⁻`. -/
lemma domDMinus_H (n : ℕ) : domDMinus n .H = domD n .H := by
  unfold domDMinus domD
  rw [curveUDMinus_H]

/-- `dπ⁻(F) = -dπ⁺(F)` on the generator domain. -/
lemma dpiDMinus_F {n : ℕ} {ψ : holoSubmodule n} (h : ψ ∈ domD n .F) :
    dpiDMinus n .F ψ = -dpiD n .F ψ := by
  unfold dpiDMinus dpiD
  rw [curveUDMinus_F]
  exact dpiOf_reverse (U := curveUD n .F) h

/-- `dπ⁻(E) = -dπ⁺(E)` on the generator domain. -/
lemma dpiDMinus_E {n : ℕ} {ψ : holoSubmodule n} (h : ψ ∈ domD n .E) :
    dpiDMinus n .E ψ = -dpiD n .E ψ := by
  unfold dpiDMinus dpiD
  rw [curveUDMinus_E]
  exact dpiOf_reverse (U := curveUD n .E) h

/-- `dπ⁻(H) = dπ⁺(H)`. -/
lemma dpiDMinus_H (n : ℕ) : dpiDMinus n .H = dpiD n .H := by
  funext ψ
  unfold dpiDMinus dpiD
  rw [curveUDMinus_H]

/-- `dπ⁻(X)` is additive on `domDMinus n X`. -/
lemma dpiDMinus_add {n : ℕ} {g : DGen} {ψ φ : holoSubmodule n} (hψ : ψ ∈ domDMinus n g)
    (hφ : φ ∈ domDMinus n g) : dpiDMinus n g (ψ + φ) = dpiDMinus n g ψ + dpiDMinus n g φ :=
  dpiOf_add hψ hφ

/-- `dπ⁻(X)` is homogeneous on `domDMinus n X`. -/
lemma dpiDMinus_smul {n : ℕ} {g : DGen} (c : ℂ) {ψ : holoSubmodule n}
    (hψ : ψ ∈ domDMinus n g) : dpiDMinus n g (c • ψ) = c • dpiDMinus n g ψ :=
  dpiOf_smul c hψ

/-- `dπ⁻(X) 0 = 0`. -/
lemma dpiDMinus_zero (n : ℕ) (g : DGen) : dpiDMinus n g 0 = 0 := dpiOf_zero _

/-- `dπ⁺(X)` commutes with negation on `domD n X`. -/
lemma dpiD_neg_apply {n : ℕ} {g : DGen} {ψ : holoSubmodule n} (hψ : ψ ∈ domD n g) :
    dpiD n g (-ψ) = -dpiD n g ψ := by
  have h := dpiD_add hψ (neg_mem hψ)
  rw [add_neg_cancel, dpiD_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- **The Casimir element `Ω = H²/4 + (EF + FE)/2` of `D_n⁻` from the Stone generators**, with
`dπ⁻(X) = i A_X⁻` (`dpiDMinus`). A total function on `A²_n`; it is meaningful on
`casimirDomainDMinus n`. -/
def casimirDMinus (n : ℕ) (ψ : holoSubmodule n) : holoSubmodule n :=
  (1 / 4 : ℂ) • dpiDMinus n .H (dpiDMinus n .H ψ) +
    (1 / 2 : ℂ) • (dpiDMinus n .E (dpiDMinus n .F ψ) + dpiDMinus n .F (dpiDMinus n .E ψ))

/-- **The vectors on which `Ω` of `D_n⁻` is defined by the Stone generators**: `ψ` and `dπ⁻(H) ψ`
lie in the domain of `A_H⁻`, `ψ` lies in the domains of `A_F⁻`, `A_E⁻`, `dπ⁻(F) ψ` in that of
`A_E⁻` and `dπ⁻(E) ψ` in that of `A_F⁻`. -/
def casimirDomainDMinus (n : ℕ) : Submodule ℂ (holoSubmodule n) where
  carrier := {ψ | ψ ∈ domDMinus n .H ∧ dpiDMinus n .H ψ ∈ domDMinus n .H ∧
    ψ ∈ domDMinus n .F ∧ dpiDMinus n .F ψ ∈ domDMinus n .E ∧ ψ ∈ domDMinus n .E ∧
    dpiDMinus n .E ψ ∈ domDMinus n .F}
  add_mem' := by
    rintro ψ φ ⟨h1, h2, h3, h4, h5, h6⟩ ⟨h1', h2', h3', h4', h5', h6'⟩
    refine ⟨add_mem h1 h1', ?_, add_mem h3 h3', ?_, add_mem h5 h5', ?_⟩
    · rw [dpiDMinus_add h1 h1']; exact add_mem h2 h2'
    · rw [dpiDMinus_add h3 h3']; exact add_mem h4 h4'
    · rw [dpiDMinus_add h5 h5']; exact add_mem h6 h6'
  zero_mem' := by
    refine ⟨zero_mem _, ?_, zero_mem _, ?_, zero_mem _, ?_⟩ <;>
      (rw [dpiDMinus_zero]; exact zero_mem _)
  smul_mem' := by
    rintro c ψ ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨Submodule.smul_mem _ c h1, ?_, Submodule.smul_mem _ c h3, ?_,
      Submodule.smul_mem _ c h5, ?_⟩
    · rw [dpiDMinus_smul c h1]; exact Submodule.smul_mem _ c h2
    · rw [dpiDMinus_smul c h3]; exact Submodule.smul_mem _ c h4
    · rw [dpiDMinus_smul c h5]; exact Submodule.smul_mem _ c h6

/-- **The Casimir domain of `D_n⁻` is that of `D_n⁺`.** -/
theorem casimirDomainDMinus_eq (n : ℕ) : casimirDomainDMinus n = casimirDomainD n := by
  ext ψ
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    rw [domDMinus_H] at h1
    rw [dpiDMinus_H, domDMinus_H] at h2
    rw [domDMinus_F] at h3
    rw [domDMinus_E] at h5
    rw [dpiDMinus_F h3, domDMinus_E, neg_mem_iff] at h4
    rw [dpiDMinus_E h5, domDMinus_F, neg_mem_iff] at h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [domDMinus_H]; exact h1
    · rw [dpiDMinus_H, domDMinus_H]; exact h2
    · rw [domDMinus_F]; exact h3
    · rw [dpiDMinus_F h3, domDMinus_E]; exact neg_mem h4
    · rw [domDMinus_E]; exact h5
    · rw [dpiDMinus_E h5, domDMinus_F]; exact neg_mem h6

/-- **The Casimir of `D_n⁻` equals that of `D_n⁺` on the Casimir domain**: the sign flips of
`dπ⁻(E)` and `dπ⁻(F)` cancel in `dπ(E) dπ(F) + dπ(F) dπ(E)`, and `dπ⁻(H) = dπ⁺(H)`. -/
theorem casimirDMinus_eq {n : ℕ} {ψ : holoSubmodule n} (hψ : ψ ∈ casimirDomainD n) :
    casimirDMinus n ψ = casimirD n ψ := by
  obtain ⟨_, _, h3, h4, h5, h6⟩ := hψ
  unfold casimirDMinus casimirD
  rw [dpiDMinus_H, dpiDMinus_F h3, dpiDMinus_E h5, dpiDMinus_E (neg_mem h4),
    dpiDMinus_F (neg_mem h6), dpiD_neg_apply h4, dpiD_neg_apply h6, neg_neg, neg_neg]

/-- **The Casimir values of the antiholomorphic discrete series, on `A²_n`.** Let `A_F⁻`, `A_E⁻`,
`A_H⁻` be the Stone generators (`A = -i d/dt`, `U(t) = e^{itA}`) of the strongly continuous
one-parameter unitary groups `D_n⁻(lower t)`, `D_n⁻(upper t)`, `D_n⁻(exp tH)` of the
antiholomorphic discrete series on the Bergman space `A²_n`, `n ≥ 2`, and `dπ⁻(X) = i A_X⁻`. The
span `D` of the classes `e_k = (z - i)^k (z + i)^{-(n+k)}` is dense in `A²_n`, lies in the domain
on which `Ω = dπ⁻(H)²/4 + (dπ⁻(E) dπ⁻(F) + dπ⁻(F) dπ⁻(E))/2` is defined by the Stone generators
(every intermediate vector lies in the domain of the next generator), and there
`Ω ψ = (n/2)(n/2 - 1) ψ`, the value for `D_n⁺`. -/
theorem casimir_discreteMinus_L2 {n : ℕ} (hn : 2 ≤ n) :
    ∃ D : Submodule ℂ (holoSubmodule n), D.topologicalClosure = ⊤ ∧
      D ≤ casimirDomainDMinus n ∧
      ∀ ψ ∈ D, casimirDMinus n ψ = (((n : ℂ) / 2) * ((n : ℂ) / 2 - 1)) • ψ := by
  obtain ⟨D, hD, hle, hval⟩ := casimir_discrete_L2 hn
  refine ⟨D, hD, hle.trans (casimirDomainDMinus_eq n).ge, fun ψ hψ => ?_⟩
  rw [casimirDMinus_eq (hle hψ)]
  exact hval ψ hψ

end Lightlike.Lorentz.SL2R

end
