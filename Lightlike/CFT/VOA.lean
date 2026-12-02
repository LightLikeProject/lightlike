import Lightlike.CFT.FreeBoson
import Mathlib.Algebra.Vertex.VertexOperator

/-!
# Vertex operator algebras

A **vertex operator algebra** (`VertexOperatorAlgebra`) on a vector space `V`, on Mathlib's `VertexOperator`: a linear
map `Y : V → VertexOperator K V`, `u ↦ Y(u, z) = Σ u_(n) z^{-n-1}` (the modes `u_(n)` are `ncoeff (Y u) n`; that
`u_(n) v = 0` for `n ≫ 0` is built into the Laurent-series values), a vacuum `|0⟩`, a translation operator `T`, a
conformal vector `ω` with central charge `c` and a grading `V = ⊕ₙ V_n`, with the axioms of Frenkel–Ben-Zvi,
*Vertex Algebras and Algebraic Curves*, Definition 1.3.1 (vacuum, translation, locality) and §2.5 (conformal vector,
`ℤ`-graded vertex algebra, vertex operator algebra):

* vacuum: `Y(|0⟩, z) = id`; creation: `Y(u, z)|0⟩ ∈ V[[z]]` with constant term `u`;
* translation: `T|0⟩ = 0` and `[T, u_(n)] = -n u_(n-1)` (`[T, Y(u, z)] = ∂_z Y(u, z)`);
* locality, in place of the Jacobi identity: for all `u, v` there is `N` with `(z - w)^N [Y(u, z), Y(v, w)] = 0`,
  stated coefficient by coefficient;
* the modes `L_n = ω_(n+1)` satisfy the Virasoro relations with central charge `c` (`IsVirasoroRel`), `L_{-1} = T`;
* the grading: `V` is the internal direct sum of the `V_n`, each finite-dimensional, `V_n = 0` for `n ≪ 0`, `L₀ = n`
  on `V_n`, and the modes respect it: `|0⟩ ∈ V_0`, `ω ∈ V_2`, and `u_(n) v ∈ V_{m+k-n-1}` for `u ∈ V_m`, `v ∈ V_k`.
  These last three are part of the definition of a `ℤ`-graded vertex algebra (Frenkel–Ben-Zvi §2.5); they are not
  derived here from the others.

The axioms with the Jacobi identity in place of locality (Dong, arXiv:q-alg/9504017, (2.4)–(2.9); Lepowsky–Li,
Definition 3.1.22) are equivalent to these, a standard theorem not proved here. The comparison with the cited
definitions at their locations is pending.

Non-vacuity: the one-dimensional vertex operator algebra `K` with `c = 0` (`trivialVOA`).
-/

open Finsupp

namespace Lightlike.CFT

/-- **A vertex operator algebra** over a field `K` (Frenkel–Ben-Zvi, Definition 1.3.1 and §2.5): see the module
docstring for the axioms. `ncoeff (Y u) n` is the mode `u_(n)`, the coefficient of `z^{-n-1}`. -/
structure VertexOperatorAlgebra (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V] where
  /-- The state-field correspondence `u ↦ Y(u, z)`. -/
  Y : V →ₗ[K] VertexOperator K V
  /-- The vacuum `|0⟩`. -/
  vac : V
  /-- The translation operator. -/
  T : Module.End K V
  /-- The conformal vector. -/
  ω : V
  /-- The central charge. -/
  c : K
  /-- The graded pieces `V_n`. -/
  wt : ℤ → Submodule K V
  vacuum : ∀ n : ℤ, (Y vac).ncoeff n = if n = -1 then LinearMap.id else 0
  creation : ∀ u : V, (∀ n : ℤ, 0 ≤ n → (Y u).ncoeff n vac = 0) ∧ (Y u).ncoeff (-1) vac = u
  translation_vac : T vac = 0
  translation : ∀ (u : V) (n : ℤ),
    T ∘ₗ (Y u).ncoeff n - (Y u).ncoeff n ∘ₗ T = (-(n : K)) • (Y u).ncoeff (n - 1)
  locality : ∀ u v : V, ∃ N : ℕ, ∀ p q : ℤ, ∑ i ∈ Finset.range (N + 1),
    ((-1 : K) ^ i * (N.choose i : K)) • ((Y u).ncoeff (p + N - i) ∘ₗ (Y v).ncoeff (q + i) -
      (Y v).ncoeff (q + i) ∘ₗ (Y u).ncoeff (p + N - i)) = 0
  virasoro : IsVirasoroRel (fun n => (Y ω).ncoeff (n + 1)) c
  L_neg_one : (Y ω).ncoeff 0 = T
  grading : DirectSum.IsInternal wt
  finiteDim : ∀ n, FiniteDimensional K (wt n)
  bdd_below : ∃ N : ℤ, ∀ n < N, wt n = ⊥
  L_zero : ∀ (n : ℤ), ∀ v ∈ wt n, (Y ω).ncoeff 1 v = (n : K) • v
  vac_mem : vac ∈ wt 0
  ω_mem : ω ∈ wt 2
  mode_mem : ∀ {m k : ℤ} {u v : V}, u ∈ wt m → v ∈ wt k → ∀ n : ℤ, (Y u).ncoeff n v ∈ wt (m + k - n - 1)

section ofModes

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- The vertex operator with prescribed modes `f n = u_(n)`, given that `f n v = 0` for `n ≫ 0`. -/
noncomputable def ofModes (f : ℤ → Module.End K V) (hf : ∀ v : V, ∃ N : ℤ, ∀ n, N ≤ n → f n v = 0) :
    VertexOperator K V :=
  VertexOperator.of_coeff (fun k => f (-k - 1)) fun v => by
    obtain ⟨N, hN⟩ := hf v
    refine ⟨-N, fun k hk => ?_⟩
    by_contra h
    exact hk (hN _ (by omega))

@[simp]
lemma ncoeff_ofModes (f : ℤ → Module.End K V) (hf : ∀ v : V, ∃ N : ℤ, ∀ n, N ≤ n → f n v = 0) (n : ℤ) :
    (ofModes f hf).ncoeff n = f n := by
  rw [ofModes, VertexOperator.ncoeff_of_coeff]; congr 1; ring

end ofModes

/-! ### Non-vacuity: the one-dimensional vertex operator algebra -/

section trivial

variable (K : Type*) [Field K]

/-- The identity field `Y(|0⟩, z) = id`: the mode `(-1)` is the identity, all others vanish. -/
noncomputable def idField : VertexOperator K K :=
  ofModes (fun n => if n = -1 then LinearMap.id else 0) fun _ => ⟨0, fun n hn => by rw [ite_eq_right (by omega)]; rfl⟩

@[simp]
lemma ncoeff_idField (n : ℤ) : (idField K).ncoeff n = if n = -1 then LinearMap.id else 0 := by
  simp [idField]

/-- **The one-dimensional vertex operator algebra** `K`, `Y(u, z) = u · id`, central charge `0`, all of `K` in degree `0`:
the axioms can be met. -/
noncomputable def trivialVOA : VertexOperatorAlgebra K K where
  Y := LinearMap.toSpanSingleton K _ (idField K)
  vac := 1
  T := 0
  ω := 0
  c := 0
  wt n := if n = 0 then ⊤ else ⊥
  vacuum n := by simp
  creation u := ⟨fun n hn => by simp [show n ≠ -1 by omega], by simp⟩
  translation_vac := rfl
  translation u n := by
    by_cases h : n - 1 = -1
    · have : n = 0 := by omega
      subst this; simp
    · simp [h]
  locality u v := ⟨0, fun p q => by
    ext
    simp only [LinearMap.toSpanSingleton_apply, map_smul]
    by_cases hp : p = -1 <;> by_cases hq : q = -1 <;> simp [hp, hq, mul_comm]⟩
  virasoro m n := by simp
  L_neg_one := by simp
  grading := by
    refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨?_, ?_⟩
    · intro i
      dsimp only
      by_cases hi : i = 0
      · subst hi
        rw [ite_eq_left rfl, top_disjoint]
        refine le_antisymm (iSup₂_le fun j hj => ?_) bot_le
        rw [ite_eq_right hj]
      · rw [ite_eq_right hi]; exact disjoint_bot_left
    · exact eq_top_iff.mpr (le_iSup_of_le 0 (by rw [ite_eq_left rfl]))
  finiteDim n := by split_ifs <;> infer_instance
  bdd_below := ⟨0, fun n hn => by rw [ite_eq_right (by omega)]⟩
  L_zero n v hv := by
    by_cases hn : n = 0
    · subst hn; simp
    · rw [ite_eq_right hn, Submodule.mem_bot] at hv; subst hv; simp
  vac_mem := by simp
  ω_mem := by simp
  mode_mem {m k u v} hu hv n := by
    by_cases hm : m = 0
    · by_cases hk : k = 0
      · subst hm hk
        by_cases hn : n = -1 <;> simp [hn]
      · rw [ite_eq_right hk, Submodule.mem_bot] at hv; subst hv; simp
    · rw [ite_eq_right hm, Submodule.mem_bot] at hu; subst hu; simp

end trivial

end Lightlike.CFT
