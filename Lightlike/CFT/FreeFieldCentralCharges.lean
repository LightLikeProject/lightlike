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
cancel the bc and βγ ghosts together, `-26 + 11 + 10 · 1 + 10 · ½ = 0` (`free_field_ghost_cancellation`). These are
sums of the central charges of the separate modules; the central charge of a tensor product of modules is not
constructed here.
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

end Lightlike.CFT
