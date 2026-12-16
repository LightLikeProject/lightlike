import Lightlike.CFT.VOAReconstruction

/-!
# The Heisenberg vertex operator algebra

The free boson at momentum `0` (`bosonA`, on the Fock module `Multiset ℕ+ →₀ K` with vacuum `bosonVac`) generates a
vertex operator algebra by the reconstruction theorem (`vReconstruction`): the field `a(z) = Σ aₙ z^{-n-1}` is local
with itself of order `2` (`[a_m, a_n] = m δ_{m+n,0}`), translation covariant for `T = L_{-1}`, regular on the vacuum,
and its monomials `a_{-s₁} ⋯ a_{-s_k} |0⟩` are the basis states (`heis_word`). The conformal vector is
`ω = ½ a_{-1}² |0⟩`; its field is `Σ Lₙ z^{-n-2}` with the free-boson Virasoro operators (`heisY_ω`), of central charge
`1`, and the grading is by degree, `V_n` the span of the partitions of `n` (finite-dimensional, `bosonDeg`).

`heisenbergVOA` is the vertex operator algebra (`VertexOperatorAlgebra`), `heisenberg_isVOA` states what it is.
The comparison with a stated source location is pending.
-/

open Finsupp

namespace Lightlike.CFT

variable {K : Type*} [Field K]

section generator

/-- The free boson field `a(z) = Σ aₙ z^{-n-1}` at momentum `0` is a field. -/
lemma isVField_bosonA : IsVField (bosonA K (0 : K)) := by
  intro v
  classical
  refine ⟨(v.support.sup fun s => (deg s : ℕ) : ℕ) + 1, fun n hn => ?_⟩
  conv_lhs => rw [← Finsupp.sum_single v]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [← smul_single_one, map_smul, bosonA_single_eq_zero, smul_zero]
  have := Finset.le_sup (f := fun s => (deg s : ℕ)) hs
  push_cast at hn; omega

/-- `[a_m, a_n] = m δ_{m+n,0}` gives locality of order `2`. -/
lemma vlocal_bosonA : VLocal (bosonA K (0 : K)) (bosonA K 0) 2 := fun p q => by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bosonA_comm]
  by_cases hpq : p + q + 2 = 0
  · rw [ite_eq_left (by push_cast; omega), ite_eq_left (by push_cast; omega), ite_eq_left (by push_cast; omega),
      smul_smul, smul_smul, smul_smul, ← add_smul, ← add_smul]
    convert zero_smul K (LinearMap.id : Module.End K (Multiset ℕ+ →₀ K)) using 2
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self]
    push_cast; ring
  · rw [ite_eq_right (by push_cast; omega), ite_eq_right (by push_cast; omega), ite_eq_right (by push_cast; omega)]
    simp

/-- The vacuum is killed by the modes `aₙ`, `n ≥ 0`, at momentum `0`. -/
lemma bosonA_zero_vac {n : ℤ} (hn : 0 ≤ n) : bosonA K (0 : K) n (bosonVac K) = 0 := by
  rcases eq_or_lt_of_le hn with h | h
  · subst h; rw [bosonA_zero]; simp
  · exact bosonA_vac_eq_zero h

/-- `L₋₁ |0⟩ = 0` at momentum `0`. -/
lemma bosonL_neg_one_vac : bosonL K (0 : K) (-1) (bosonVac K) = 0 := by
  rw [bosonVac, bosonL_single, bosonLs, LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_eq_zero, smul_zero]
  intro k _
  unfold bosonNord
  split_ifs with h
  · rw [LinearMap.comp_apply, bosonA_single_eq_zero (by rw [deg_zero]; exact_mod_cast h), map_zero]
  · rw [LinearMap.comp_apply]
    by_cases hk : 0 ≤ k
    · rw [← bosonVac, bosonA_zero_vac hk, map_zero]
    · obtain rfl : k = -1 := by omega
      rw [show (-1 : ℤ) - -1 = 0 by norm_num, bosonA_zero]; simp

variable [CharZero K]

/-- `L₋₁` is the translation operator: `[L₋₁, aₙ] = -n a_{n-1}`. -/
lemma vcov_bosonA : VCov K (bosonL K (0 : K) (-1)) (bosonA K 0) := fun n => by
  rw [bosonL_comm_bosonA, show (-1 : ℤ) + n = n - 1 by ring]

/-- The monomials `a_{-s₁} ⋯ a_{-s_k} |0⟩` span the Fock module. -/
lemma span_vMono_bosonA :
    Submodule.span K (Set.range (vMono (fun _ : Unit => bosonA K (0 : K)) (bosonVac K))) = ⊤ := by
  set M := Submodule.span K (Set.range (vMono (fun _ : Unit => bosonA K (0 : K)) (bosonVac K)))
  have hinv : ∀ (n : ℤ) (x : Multiset ℕ+ →₀ K), x ∈ M → bosonA K 0 n x ∈ M := by
    intro n x hx
    induction hx using Submodule.span_induction with
    | mem y hy => obtain ⟨w, rfl⟩ := hy; exact Submodule.subset_span ⟨((), n) :: w, rfl⟩
    | zero => rw [map_zero]; exact M.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact M.add_mem hx hy
    | smul r x _ hx => rw [map_smul]; exact M.smul_mem r hx
  have hs : ∀ s : Multiset ℕ+, single s (1 : K) ∈ M := by
    intro s
    induction s using Multiset.induction_on with
    | empty => exact Submodule.subset_span ⟨[], rfl⟩
    | cons m t ih =>
      rw [← insPart_single, ← bosonA_neg (K := K) (p := 0) m]
      exact hinv _ _ ih
  refine eq_top_iff.mpr fun x _ => ?_
  rw [← Finsupp.sum_single x]
  refine Submodule.sum_mem _ fun s _ => ?_
  rw [← smul_single_one]
  exact M.smul_mem _ (hs s)

end generator

section grading

variable (K : Type*) [Field K]

/-- The states of degree `n` are the partitions of `n`. -/
noncomputable def degPartition (n : ℕ) : {t : Multiset ℕ+ // deg t = n} → Nat.Partition n := fun t =>
  ⟨t.1.map (fun p : ℕ+ => (p : ℕ)), fun {i} hi => by
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hi; exact a.pos, t.2⟩

lemma degPartition_injective (n : ℕ) : Function.Injective (degPartition n) := fun t t' h => by
  have := congrArg Nat.Partition.parts h
  exact Subtype.ext (Multiset.map_injective PNat.coe_injective this)

lemma degPartition_surjective (n : ℕ) : Function.Surjective (degPartition n) := fun P => by
  set t : Multiset ℕ+ := P.parts.pmap (fun i hi => Nat.toPNat i hi) fun i hi => P.parts_pos hi with ht
  have hm : t.map (fun p : ℕ+ => (p : ℕ)) = P.parts := by
    rw [ht, Multiset.map_pmap]
    show Multiset.pmap (fun a _ => a) _ _ = _
    rw [Multiset.pmap_eq_map, Multiset.map_id']
  exact ⟨⟨t, by rw [deg, hm]; exact P.parts_sum⟩, Nat.Partition.ext hm⟩

lemma finite_deg (n : ℤ) : {t : Multiset ℕ+ | (deg t : ℤ) = n}.Finite := by
  by_cases hn : 0 ≤ n
  · have : Finite {t : Multiset ℕ+ // deg t = n.toNat} := Finite.of_injective _ (degPartition_injective n.toNat)
    refine Set.Finite.subset (Set.finite_coe_iff.mp this) fun t ht => ?_
    have h : (deg t : ℤ) = n := ht
    show deg t = n.toNat
    omega
  · convert Set.finite_empty
    ext t
    simp only [Set.mem_empty_iff_false, iff_false]
    intro h; have h' : (deg t : ℤ) = n := h; omega

lemma bosonDeg_finiteDimensional (n : ℤ) : FiniteDimensional K (bosonDeg K n) := by
  have : Finite {t : Multiset ℕ+ | (deg t : ℤ) = n} := (finite_deg n).to_subtype
  exact LinearEquiv.finiteDimensional (Finsupp.supportedEquivFinsupp (M := K) (R := K) _).symm

lemma bosonDeg_neg {n : ℤ} (hn : n < 0) : bosonDeg K n = ⊥ := by
  rw [bosonDeg, show {t : Multiset ℕ+ | (deg t : ℤ) = n} = ∅ by
    ext t; simp only [Set.mem_empty_iff_false, iff_false]; intro h; have h' : (deg t : ℤ) = n := h; omega]
  exact Finsupp.supported_empty

lemma bosonDeg_isInternal : DirectSum.IsInternal (bosonDeg K) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun i => ?_, ?_⟩
  · refine Disjoint.mono_right (c := Finsupp.supported K K {t : Multiset ℕ+ | (deg t : ℤ) ≠ i})
      (iSup₂_le fun j hj => Finsupp.supported_mono fun t ht => ?_) ?_
    · have h : (deg t : ℤ) = j := ht
      show (deg t : ℤ) ≠ i
      rw [h]; exact hj
    · exact Finsupp.disjoint_supported_supported (Set.disjoint_left.mpr fun t ht ht' => ht' ht)
  · rw [show (⨆ j, bosonDeg K j) = Finsupp.supported K K (⋃ j : ℤ, {t : Multiset ℕ+ | (deg t : ℤ) = j}) by
      simp only [Finsupp.supported_iUnion, bosonDeg]]
    rw [show (⋃ j : ℤ, {t : Multiset ℕ+ | (deg t : ℤ) = j}) = Set.univ from
      Set.eq_univ_of_forall fun t => Set.mem_iUnion.mpr ⟨_, rfl⟩]
    exact Finsupp.supported_univ

variable {K} [CharZero K]

/-- `L₀` is the degree at momentum `0`: `L₀ v = n v` for `v` of degree `n`. -/
lemma bosonL_zero_single (s : Multiset ℕ+) :
    bosonL K (0 : K) 0 (single s 1) = (deg s : K) • single s 1 := by
  induction s using Multiset.induction_on with
  | empty => rw [← bosonVac, bosonL_zero_vac]; simp [deg_zero]
  | cons m t ih =>
    have h := congrArg (fun f => f (single t (1 : K))) (bosonL_comm_bosonA (K := K) (p := 0) 0 (-(m : ℤ)))
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, zero_add, ih, map_smul] at h
    rw [bosonA_neg, insPart_single] at h
    rw [deg_cons]; push_cast
    rw [sub_eq_iff_eq_add] at h; rw [h]; push_cast; module

lemma bosonL_zero_mem {n : ℤ} {v : Multiset ℕ+ →₀ K} (hv : v ∈ bosonDeg K n) : bosonL K (0 : K) 0 v = (n : K) • v := by
  rw [bosonDeg, Finsupp.supported_eq_span_single] at hv
  induction hv using Submodule.span_induction with
  | mem x hx => obtain ⟨s, hs, rfl⟩ := hx; rw [bosonL_zero_single]; congr 1; exact_mod_cast hs
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul r x _ hx => rw [map_smul, hx, smul_comm]

end grading

section heisenberg

variable (K : Type*) [Field K]

/-- The Virasoro field `T(z) = Σ Lₙ z^{-n-2}` as a mode family: its mode `(n)` is `L_{n-1}`. -/
noncomputable def heisL : ℤ → Module.End K (Multiset ℕ+ →₀ K) := fun n => bosonL K (0 : K) (n - 1)

variable {K}

lemma isVField_heisL : IsVField (heisL K) := by
  intro v
  classical
  refine ⟨(v.support.sup fun s => (deg s : ℕ) : ℕ) + 2, fun n hn => ?_⟩
  conv_lhs => rw [← Finsupp.sum_single v]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [← smul_single_one, map_smul]
  have := Finset.le_sup (f := fun s => (deg s : ℕ)) hs
  have hmem := bosonL_mem_bosonDeg (K := K) (p := 0) (n - 1) rfl (single_mem_bosonDeg (K := K) (s := s) rfl)
  rw [bosonDeg_neg K (by push_cast at hn ⊢; omega), Submodule.mem_bot] at hmem
  rw [heisL, hmem, smul_zero]

/-- `L₋₂ |0⟩ = ½ a₋₁² |0⟩ = ω`. -/
lemma bosonL_neg_two_vac :
    bosonL K (0 : K) (-2) (bosonVac K) = (1 / 2 : K) • bosonA K 0 (-1) (bosonA K 0 (-1) (bosonVac K)) := by
  rw [bosonVac, bosonL_single, bosonLs, LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_eq_single (-1 : ℤ)]
  · unfold bosonNord
    rw [show (-2 : ℤ) - -1 = -1 by norm_num, ite_eq_right (by norm_num : ¬ (0 : ℤ) < -1), LinearMap.comp_apply]
  · intro k _ hk
    unfold bosonNord
    split_ifs with h
    · rw [LinearMap.comp_apply, bosonA_single_eq_zero (by rw [deg_zero]; exact_mod_cast h), map_zero]
    · rw [LinearMap.comp_apply]
      by_cases hk0 : 0 ≤ k
      · rw [← bosonVac, bosonA_zero_vac hk0, map_zero]
      · obtain rfl : k = -2 := by omega
        rw [show (-2 : ℤ) - -2 = 0 by norm_num, bosonA_zero]; simp
  · intro h; exact absurd (Finset.mem_Icc.mpr ⟨by simp [deg_zero], by simp only [deg_zero]; norm_num⟩) h

variable [CharZero K]

lemma vcov_heisL : VCov K (bosonL K (0 : K) (-1)) (heisL K) := fun n => by
  have h := bosonL_isVirasoroRel (K := K) (0 : K) (-1) (n - 1)
  simp only [heisL]
  rw [h, show (-1 : ℤ) + (n - 1) = n - 1 - 1 by ring]
  have hc : (((-1 : ℤ) : K) ^ 3 - ((-1 : ℤ) : K)) = 0 := by push_cast; ring
  rw [hc, zero_div, mul_zero, ite_self, zero_smul, add_zero]
  congr 1; push_cast; ring

lemma vlocal_heisL : VLocal (heisL K) (bosonA K (0 : K)) 2 := fun p q => by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, heisL, bosonL_comm_bosonA]
  rw [show p + ((2 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - 1 + (q + ((0 : ℕ) : ℤ)) = p + q + 1 by push_cast; ring,
    show p + ((2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) - 1 + (q + ((1 : ℕ) : ℤ)) = p + q + 1 by push_cast; ring,
    show p + ((2 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) - 1 + (q + ((2 : ℕ) : ℤ)) = p + q + 1 by push_cast; ring,
    smul_smul, smul_smul, smul_smul, ← add_smul, ← add_smul]
  convert zero_smul K (bosonA K (0 : K) (p + q + 1)) using 2
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self]
  push_cast; ring

end heisenberg

section VOA

variable (K : Type*) [Field K] [CharZero K]

/-- The generator `a(z) = Σ aₙ z^{-n-1}` of the Heisenberg vertex algebra (one generator, indexed by `Unit`). -/
noncomputable def heisGen : Unit → ℤ → Module.End K (Multiset ℕ+ →₀ K) := fun _ => bosonA K 0

lemma heis_field : ∀ s, IsVField (heisGen K s) := fun _ => isVField_bosonA

lemma heis_loc : ∀ s t : Unit, ∃ N, VLocal (heisGen K s) (heisGen K t) N := fun _ _ => ⟨2, vlocal_bosonA⟩

lemma heis_cov : ∀ s, VCov K (bosonL K (0 : K) (-1)) (heisGen K s) := fun _ => vcov_bosonA

lemma heis_cr : ∀ s k, 0 ≤ k → heisGen K s k (bosonVac K) = 0 := fun _ _ hk => bosonA_zero_vac hk

lemma heis_span : Submodule.span K (Set.range (vMono (heisGen K) (bosonVac K))) = ⊤ := span_vMono_bosonA

/-- The state-field correspondence of the Heisenberg vertex algebra, given by the reconstruction theorem. -/
noncomputable def heisY : (Multiset ℕ+ →₀ K) →ₗ[K] (ℤ → Module.End K (Multiset ℕ+ →₀ K)) :=
  vRecY (heisGen K) (heis_field K) (bosonVac K) (bosonL K 0 (-1)) (heis_loc K) (heis_cov K) (heis_cr K)
    bosonL_neg_one_vac (heis_span K)

lemma heisY_spec :
    (∀ u, IsVField (heisY K u)) ∧ heisY K (bosonVac K) = idModes K _ ∧
      (∀ u, (∀ n : ℤ, 0 ≤ n → heisY K u n (bosonVac K) = 0) ∧ heisY K u (-1) (bosonVac K) = u) ∧
      (∀ u, VCov K (bosonL K 0 (-1)) (heisY K u)) ∧ (∀ u v, ∃ N, VLocal (heisY K u) (heisY K v) N) ∧
      (∀ s, heisY K (heisGen K s (-1) (bosonVac K)) = heisGen K s) :=
  vReconstruction (heis_loc K) (heis_cov K) (heis_cr K) bosonL_neg_one_vac (heis_span K)

/-- The conformal vector `ω = ½ a₋₁² |0⟩`. -/
noncomputable def heisω : Multiset ℕ+ →₀ K := (1 / 2 : K) • bosonA K 0 (-1) (bosonA K 0 (-1) (bosonVac K))

/-- `Y(ω, z) = Σ Lₙ z^{-n-2}`: the modes of the conformal vector are the free-boson Virasoro operators. -/
lemma heisY_ω : heisY K (heisω K) = heisL K := by
  obtain ⟨-, -, hcr, hcov, hloc, hgen⟩ := heisY_spec K
  have hloc1 : ∀ s, ∃ N, VLocal (heisY K (heisω K) + (-1 : K) • heisL K) (heisGen K s) N := by
    intro s
    refine vlocal_exists_add_left ?_ ⟨2, vlocal_heisL.smul_left _⟩
    obtain ⟨N, h⟩ := hloc (heisω K) (heisGen K s (-1) (bosonVac K))
    rw [hgen] at h
    exact ⟨N, h⟩
  have hG := vfield_eq_zero (a := heisGen K) (ha := heis_field K) (T := bosonL K 0 (-1)) bosonL_neg_one_vac
    (heis_span K) (G := heisY K (heisω K) + (-1 : K) • heisL K) ((hcov _).add (vcov_heisL.smul _)) hloc1
    (fun n hn => ?_)
  · rw [← sub_eq_zero, sub_eq_add_neg, ← neg_one_smul K (heisL K)]; exact hG
  · simp only [Pi.add_apply, Pi.smul_apply, LinearMap.add_apply, LinearMap.smul_apply, heisL]
    rcases eq_or_lt_of_le hn with h | h
    · subst h
      rw [(hcr _).2, show (-1 : ℤ) - 1 = -2 by norm_num, bosonL_neg_two_vac, heisω]; module
    · rw [(hcr _).1 n (by omega), zero_add]
      rcases (show n = 0 ∨ n = 1 ∨ 1 < n by omega) with rfl | rfl | h1
      · rw [show (0 : ℤ) - 1 = -1 by norm_num, bosonL_neg_one_vac, smul_zero]
      · rw [show (1 : ℤ) - 1 = 0 by norm_num, bosonL_zero_vac]; simp
      · rw [bosonL_vac_pos (by omega), smul_zero]

/-- The Heisenberg states are monomials: `|s⟩ = a_{-s₁} ⋯ a_{-s_k} |0⟩`, of weight `deg s`. -/
lemma heis_word (s : Multiset ℕ+) : ∃ w : List (Unit × ℤ),
    vMono (heisGen K) (bosonVac K) w = single s 1 ∧ vWordWt (fun _ => (1 : ℤ)) w = deg s := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨[], rfl, by simp [vWordWt, deg_zero]⟩
  | cons m t ih =>
    obtain ⟨w, h1, h2⟩ := ih
    refine ⟨((), -(m : ℤ)) :: w, ?_, ?_⟩
    · show bosonA K 0 (-(m : ℤ)) (vMono (heisGen K) (bosonVac K) w) = _
      rw [h1, bosonA_neg, insPart_single]
    · simp only [vWordWt, h2, deg_cons]; push_cast; ring

/-- **The Heisenberg vertex operator algebra** of central charge `1`, on the Fock module at momentum `0`. -/
noncomputable def heisenbergVOA : VertexOperatorAlgebra K (Multiset ℕ+ →₀ K) where
  Y := vToVO (heisY K) (heisY_spec K).1
  vac := bosonVac K
  T := bosonL K 0 (-1)
  ω := heisω K
  c := 1
  wt := bosonDeg K
  vacuum n := by rw [ncoeff_vToVO, (heisY_spec K).2.1]; rfl
  creation u := by simp only [ncoeff_vToVO]; exact (heisY_spec K).2.2.1 u
  translation_vac := bosonL_neg_one_vac
  translation u n := by simp only [ncoeff_vToVO]; exact (heisY_spec K).2.2.2.1 u n
  locality u v := by
    obtain ⟨N, h⟩ := (heisY_spec K).2.2.2.2.1 u v
    exact ⟨N, fun p q => by simpa only [ncoeff_vToVO] using h p q⟩
  virasoro := by
    have : (fun n => (vToVO (heisY K) (heisY_spec K).1 (heisω K)).ncoeff (n + 1)) = bosonL K 0 :=
      funext fun n => by rw [ncoeff_vToVO, heisY_ω]; simp [heisL]
    rw [this]; exact bosonL_isVirasoroRel 0
  L_neg_one := by rw [ncoeff_vToVO, heisY_ω]; simp [heisL]
  grading := bosonDeg_isInternal K
  finiteDim := bosonDeg_finiteDimensional K
  bdd_below := ⟨0, fun _ hn => bosonDeg_neg K hn⟩
  L_zero n v hv := by rw [ncoeff_vToVO, heisY_ω]; simp only [heisL, sub_self]; exact bosonL_zero_mem hv
  vac_mem := single_mem_bosonDeg (by simp [deg_zero])
  ω_mem := Submodule.smul_mem _ _ (bosonA_mem_bosonDeg (d := 1) (e := 2) (-1) (by norm_num)
    (bosonA_mem_bosonDeg (d := 0) (e := 1) (-1) (by norm_num) (single_mem_bosonDeg (by simp [deg_zero]))))
  mode_mem {m d u v} hu hv n := by
    rw [ncoeff_vToVO]
    refine vRecY_mode_mem (heis_loc K) (heis_cov K) (heis_cr K) bosonL_neg_one_vac (heis_span K) (bosonDeg K)
      (fun _ => 1) (fun _ n d v hv => bosonA_mem_bosonDeg n (by ring) hv) (fun m => ?_) hu hv n
    rw [bosonDeg, Finsupp.supported_eq_span_single]
    refine Submodule.span_mono ?_
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨w, hw1, hw2⟩ := heis_word K s
    exact ⟨w, by rw [Set.mem_setOf_eq, hw2]; exact hs, hw1⟩

/-- **The Heisenberg vertex operator algebra exists** (source location not yet compared): on the Fock module
`Multiset ℕ+ →₀ K` at momentum `0`, with vacuum `|0⟩`, central charge `1`, conformal vector `ω = ½ a₋₁² |0⟩`,
`Y(a₋₁|0⟩, z) = a(z)`, `Y(ω, z) = Σ Lₙ z^{-n-2}` with the free-boson Virasoro operators, and weight spaces the
degree spaces. -/
theorem heisenberg_isVOA : ∃ A : VertexOperatorAlgebra K (Multiset ℕ+ →₀ K),
    A.vac = bosonVac K ∧ A.c = 1 ∧ A.ω = (1 / 2 : K) • bosonA K 0 (-1) (bosonA K 0 (-1) (bosonVac K)) ∧
    (∀ n, (A.Y (bosonA K 0 (-1) (bosonVac K))).ncoeff n = bosonA K 0 n) ∧
    (∀ n, (A.Y A.ω).ncoeff (n + 1) = bosonL K 0 n) ∧ (∀ n : ℤ, A.wt n = bosonDeg K n) := by
  refine ⟨heisenbergVOA K, rfl, rfl, rfl, fun n => ?_, fun n => ?_, fun _ => rfl⟩
  · show (vToVO (heisY K) _ (heisGen K () (-1) (bosonVac K))).ncoeff n = _
    rw [ncoeff_vToVO, (heisY_spec K).2.2.2.2.2 ()]; rfl
  · show (vToVO (heisY K) _ (heisω K)).ncoeff (n + 1) = _
    rw [ncoeff_vToVO, heisY_ω]; simp [heisL]

/-- **The basis-state formula** of the Heisenberg vertex algebra: `Y(a_{k₁} ⋯ a_{k_r} |0⟩, z)` is the iterated
product `a(z)_(k₁) (⋯ (a(z)_(k_r) id))` (`vRecY_vMono`); for `kᵢ = -sᵢ` it is the normally ordered product
`:∂^{(s₁-1)}a(z) ⋯ ∂^{(s_r-1)}a(z):` with the creation parts on the left. -/
lemma heisenbergVOA_Y_vMono (w : List (Unit × ℤ)) (n : ℤ) :
    ((heisenbergVOA K).Y (vMono (heisGen K) (bosonVac K) w)).ncoeff n = (vWordF (heisGen K) (heis_field K) w).1 n := by
  show (vToVO (heisY K) _ _).ncoeff n = _
  rw [ncoeff_vToVO]
  exact congrFun (vRecY_vMono (heis_loc K) (heis_cov K) (heis_cr K) bosonL_neg_one_vac (heis_span K) w) n

end VOA

end Lightlike.CFT
