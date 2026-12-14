import Lightlike.CFT.BetaGamma
import Lightlike.CFT.Majorana

/-!
# The central charges of the free fields and the cancellation of the ghosts

The central charge of a nontrivial module is determined by the Virasoro relations (`IsVirasoroRel.unique`). The
central charges proved for the free fields, each from its Fock module:

* the free boson, `c = 1` (`bosonL_isVirasoroRel`, from `bosonL_comm`);
* the Majorana fermion, `c = 1/2` (`majL_isVirasoroRel`);
* the bc system at `λ = 2`, `c = -26` (`bcL_two_isVirasoroRel`);
* the βγ system at `λ = 3/2`, `c = 11` (`bgL_three_halves_isVirasoroRel`).

So 26 free bosons cancel the bc ghosts, `-26 + 26 · 1 = 0`, and 10 free bosons with 10 free (Majorana) fermions
cancel the bc and βγ ghosts together, `-26 + 11 + 10 · 1 + 10 · ½ = 0` (`free_field_ghost_cancellation`). On a tensor product of modules the operators `L_m ⊗ 1 + 1 ⊗ L'_m`
satisfy the Virasoro relations with the sum of the central charges (`IsVirasoroRel.tensor`,
`VirMod.tensorList_isVirasoroRel`), so the total system has central charge `0`: the bc ghosts with `26` free bosons
(`bosonicStringSystem_isVirasoroRel`), and the bc and βγ ghosts with `10` free bosons and `10` Majorana fermions
(`superStringSystem_isVirasoroRel`).
-/

namespace Lightlike.CFT

variable {K : Type*} [Field K] [CharZero K]

/-- **The central charge is determined by the relations**: on a nontrivial module, operators satisfying the Virasoro
relations with central charges `c` and `c'` have `c = c'` (compare `[L₂, L₋₂]`). -/
theorem IsVirasoroRel.unique {V : Type*} [AddCommGroup V] [Module K V] [Nontrivial V] {L : ℤ → Module.End K V}
    {c c' : K} (h : IsVirasoroRel L c) (h' : IsVirasoroRel L c') : c = c' := by
  have e := (h 2 (-2)).symm.trans (h' 2 (-2))
  rw [add_right_inj, ite_eq_left (by norm_num), ite_eq_left (by norm_num)] at e
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have := congrArg (fun f => f v) e
  simp only [LinearMap.smul_apply, LinearMap.id_apply] at this
  have h2 := smul_left_injective K hv this
  norm_num at h2
  exact h2

/-- **Trust check (t1): the ghost central charges cancel against free fields.** Each central charge is the one
proved for its Fock module: `-26` for the bc system at `λ = 2`, `11` for the βγ system at `λ = 3/2`, `1` for the free
boson of every momentum and `1/2` for the Majorana fermion; then `-26 + 26 · 1 = 0` and
`-26 + 11 + 10 · 1 + 10 · ½ = 0`. -/
theorem free_field_ghost_cancellation :
    IsVirasoroRel (bcL K 2) (-26) ∧ IsVirasoroRel (bgL K (3 / 2)) 11 ∧
      (∀ p : K, IsVirasoroRel (bosonL K p) 1) ∧ IsVirasoroRel (majL K) (1 / 2) ∧
      (-26 : K) + 26 * 1 = 0 ∧ (-26 : K) + 11 + 10 * 1 + 10 * (1 / 2) = 0 :=
  ⟨bcL_two_isVirasoroRel, bgL_three_halves_isVirasoroRel, bosonL_isVirasoroRel, majL_isVirasoroRel,
    by norm_num, by norm_num⟩

/-- The Fock module of the bc system is nontrivial, so its central charge `-2(6λ² - 6λ + 1)` is the only one. -/
theorem bcL_centralCharge_unique (lam c : K) (h : IsVirasoroRel (bcL K lam) c) :
    c = -2 * (6 * lam ^ 2 - 6 * lam + 1) :=
  h.unique (bcL_isVirasoroRel lam)

/-- The central charge `2(6λ² - 6λ + 1)` of the βγ system is the only one. -/
theorem bgL_centralCharge_unique (lam c : K) (h : IsVirasoroRel (bgL K lam) c) :
    c = 2 * (6 * lam ^ 2 - 6 * lam + 1) :=
  h.unique (bgL_isVirasoroRel lam)

/-! ### Tensor products: the central charge of the total system -/

section Tensor

open TensorProduct

universe u

variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

omit [CharZero K] in
/-- The Virasoro operators of a tensor product of two modules: `L_m ⊗ 1 + 1 ⊗ L'_m`. -/
noncomputable def virTensor (L : ℤ → Module.End K V) (L' : ℤ → Module.End K W) (m : ℤ) :
    Module.End K (V ⊗[K] W) :=
  LinearMap.rTensor W (L m) + LinearMap.lTensor V (L' m)

omit [CharZero K] in
/-- The commutator of two operators of the form `A ⊗ 1 + 1 ⊗ B`. -/
lemma tensor_commutator (A C : Module.End K V) (B D : Module.End K W) :
    (LinearMap.rTensor W A + LinearMap.lTensor V B) ∘ₗ (LinearMap.rTensor W C + LinearMap.lTensor V D) -
        (LinearMap.rTensor W C + LinearMap.lTensor V D) ∘ₗ (LinearMap.rTensor W A + LinearMap.lTensor V B) =
      LinearMap.rTensor W (A ∘ₗ C - C ∘ₗ A) + LinearMap.lTensor V (B ∘ₗ D - D ∘ₗ B) := by
  simp only [LinearMap.add_comp, LinearMap.comp_add, LinearMap.rTensor_sub, LinearMap.lTensor_sub,
    LinearMap.rTensor_comp, LinearMap.lTensor_comp, LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
  abel

omit [CharZero K] in
/-- **The central charges of a tensor product add**: if `L` satisfies the Virasoro relations with central charge `c`
on `V` and `L'` with `c'` on `W`, then `L_m ⊗ 1 + 1 ⊗ L'_m` satisfies them with `c + c'` on `V ⊗ W`. -/
theorem IsVirasoroRel.tensor {L : ℤ → Module.End K V} {L' : ℤ → Module.End K W} {c c' : K}
    (h : IsVirasoroRel L c) (h' : IsVirasoroRel L' c') : IsVirasoroRel (virTensor L L') (c + c') := by
  intro m n
  simp only [virTensor]
  rw [tensor_commutator, h m n, h' m n]
  simp only [LinearMap.rTensor_add, LinearMap.lTensor_add, LinearMap.rTensor_smul, LinearMap.lTensor_smul,
    LinearMap.rTensor_id, LinearMap.lTensor_id]
  split_ifs <;> module

/-- A module with Virasoro operators. -/
structure VirMod (K : Type u) [Field K] where
  /-- the module -/
  carrier : Type u
  [instAddCommGroup : AddCommGroup carrier]
  [instModule : Module K carrier]
  /-- the operators `L_m` -/
  L : ℤ → Module.End K carrier

attribute [instance] VirMod.instAddCommGroup VirMod.instModule

omit [CharZero K] in
/-- The tensor product of two modules with Virasoro operators, with `L_m ⊗ 1 + 1 ⊗ L'_m`. -/
noncomputable def VirMod.tensor (A B : VirMod K) : VirMod K := ⟨A.carrier ⊗[K] B.carrier, virTensor A.L B.L⟩

omit [CharZero K] in
/-- The trivial module `K` with `L_m = 0`, the unit of the tensor product. -/
noncomputable def VirMod.unit : VirMod K := ⟨K, fun _ => 0⟩

omit [CharZero K] in
/-- The tensor product of a list of modules with Virasoro operators. -/
noncomputable def VirMod.tensorList : List (VirMod K) → VirMod K
  | [] => VirMod.unit
  | A :: as => A.tensor (VirMod.tensorList as)

omit [CharZero K] in
lemma VirMod.unit_isVirasoroRel : IsVirasoroRel (VirMod.unit (K := K)).L 0 := by
  have h : IsVirasoroRel (fun _ : ℤ => (0 : Module.End K K)) 0 := by
    intro m n
    simp
  exact h

omit [CharZero K] in
/-- **The central charge of a tensor product of a list of modules is the sum of their central charges.** -/
theorem VirMod.tensorList_isVirasoroRel (as : List (VirMod K × K)) (h : ∀ p ∈ as, IsVirasoroRel p.1.L p.2) :
    IsVirasoroRel (VirMod.tensorList (as.map Prod.fst)).L (as.map Prod.snd).sum := by
  induction as with
  | nil => exact VirMod.unit_isVirasoroRel (K := K)
  | cons p as ih =>
    simp only [List.map_cons, List.sum_cons]
    exact IsVirasoroRel.tensor (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

/-- The worldsheet system of the bosonic string: the bc ghosts of weight `2` and `26` free bosons of momenta `p i`,
tensored together. -/
noncomputable def bosonicStringSystem (p : Fin 26 → K) : VirMod K :=
  VirMod.tensorList (⟨Finset ℕ →₀ K, bcL K 2⟩ :: List.ofFn fun i => (⟨Multiset ℕ+ →₀ K, bosonL K (p i)⟩ : VirMod K))

/-- **The total central charge of the bosonic string vanishes**: on the tensor product of the bc ghost module
(`λ = 2`) with `26` free boson modules (any momenta), the total Virasoro operators have central charge `0`. -/
theorem bosonicStringSystem_isVirasoroRel (p : Fin 26 → K) : IsVirasoroRel (bosonicStringSystem p).L 0 := by
  have h := VirMod.tensorList_isVirasoroRel
    (((⟨Finset ℕ →₀ K, bcL K 2⟩ : VirMod K), (-26 : K)) ::
      List.ofFn fun i => ((⟨Multiset ℕ+ →₀ K, bosonL K (p i)⟩ : VirMod K), (1 : K))) (by
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact bcL_two_isVirasoroRel
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
        exact bosonL_isVirasoroRel _)
  have e1 : (((⟨Finset ℕ →₀ K, bcL K 2⟩ : VirMod K), (-26 : K)) ::
      List.ofFn fun i => ((⟨Multiset ℕ+ →₀ K, bosonL K (p i)⟩ : VirMod K), (1 : K))).map Prod.fst =
      (⟨Finset ℕ →₀ K, bcL K 2⟩ : VirMod K) :: List.ofFn fun i => (⟨Multiset ℕ+ →₀ K, bosonL K (p i)⟩ : VirMod K) := by
    simp
  have e2 : ((((⟨Finset ℕ →₀ K, bcL K 2⟩ : VirMod K), (-26 : K)) ::
      List.ofFn fun i => ((⟨Multiset ℕ+ →₀ K, bosonL K (p i)⟩ : VirMod K), (1 : K))).map Prod.snd).sum = 0 := by
    simp
    norm_num
  rw [e1, e2] at h
  exact h

/-- The worldsheet system of the type II superstring: the bc ghosts of weight `2`, the βγ ghosts of weight `3/2`,
`10` free bosons of momenta `p i` and `10` Majorana fermions, tensored together. -/
noncomputable def superStringSystem (p : Fin 10 → K) : VirMod K :=
  VirMod.tensorList (⟨Finset ℕ →₀ K, bcL K 2⟩ :: ⟨Multiset ℕ →₀ K, bgL K (3 / 2)⟩ ::
    ((List.ofFn fun i => (⟨Multiset ℕ+ →₀ K, bosonL K (p i)⟩ : VirMod K)) ++
      List.ofFn fun _ : Fin 10 => (⟨Finset ℕ →₀ K, majL K⟩ : VirMod K)))

/-- **The total central charge of the superstring vanishes**: on the tensor product of the bc ghosts (`λ = 2`), the
βγ ghosts (`λ = 3/2`), `10` free bosons and `10` Majorana fermions, the total Virasoro operators have central
charge `0`. -/
theorem superStringSystem_isVirasoroRel (p : Fin 10 → K) : IsVirasoroRel (superStringSystem p).L 0 := by
  have h := VirMod.tensorList_isVirasoroRel
    (((⟨Finset ℕ →₀ K, bcL K 2⟩ : VirMod K), (-26 : K)) :: ((⟨Multiset ℕ →₀ K, bgL K (3 / 2)⟩ : VirMod K), (11 : K)) ::
      ((List.ofFn fun i => ((⟨Multiset ℕ+ →₀ K, bosonL K (p i)⟩ : VirMod K), (1 : K))) ++
        List.ofFn fun _ : Fin 10 => ((⟨Finset ℕ →₀ K, majL K⟩ : VirMod K), (1 / 2 : K)))) (by
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact bcL_two_isVirasoroRel
      rcases List.mem_cons.1 hq with rfl | hq
      · exact bgL_three_halves_isVirasoroRel
      rcases List.mem_append.1 hq with hq | hq
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
        exact bosonL_isVirasoroRel _
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
        exact majL_isVirasoroRel)
  have e1 : (((⟨Finset ℕ →₀ K, bcL K 2⟩ : VirMod K), (-26 : K)) ::
      ((⟨Multiset ℕ →₀ K, bgL K (3 / 2)⟩ : VirMod K), (11 : K)) ::
      ((List.ofFn fun i => ((⟨Multiset ℕ+ →₀ K, bosonL K (p i)⟩ : VirMod K), (1 : K))) ++
        List.ofFn fun _ : Fin 10 => ((⟨Finset ℕ →₀ K, majL K⟩ : VirMod K), (1 / 2 : K)))).map Prod.fst =
      (⟨Finset ℕ →₀ K, bcL K 2⟩ : VirMod K) :: (⟨Multiset ℕ →₀ K, bgL K (3 / 2)⟩ : VirMod K) ::
        ((List.ofFn fun i => (⟨Multiset ℕ+ →₀ K, bosonL K (p i)⟩ : VirMod K)) ++
          List.ofFn fun _ : Fin 10 => (⟨Finset ℕ →₀ K, majL K⟩ : VirMod K)) := by
    simp
  have e2 : ((((⟨Finset ℕ →₀ K, bcL K 2⟩ : VirMod K), (-26 : K)) ::
      ((⟨Multiset ℕ →₀ K, bgL K (3 / 2)⟩ : VirMod K), (11 : K)) ::
      ((List.ofFn fun i => ((⟨Multiset ℕ+ →₀ K, bosonL K (p i)⟩ : VirMod K), (1 : K))) ++
        List.ofFn fun _ : Fin 10 => ((⟨Finset ℕ →₀ K, majL K⟩ : VirMod K), (1 / 2 : K)))).map Prod.snd).sum = 0 := by
    simp
    norm_num
  rw [e1, e2] at h
  exact h

end Tensor

end Lightlike.CFT
