import Lightlike.GR.ParkeTaylorAll

/-!
# The Parke-Taylor formula from the full BCFW recursion

Elvang-Huang derive the Parke-Taylor formula (2.80) by the BCFW recursion (3.7), a sum over all factorization
channels and both internal helicities, in which every diagram but one vanishes: a side with at least four
lines and at most one negative helicity is zero (2.79)–(2.80), and a three-point side of the wrong type is
zero on the shifted kinematics (2.77)–(2.78), where its angle (or square) spinors are proportional.
`IsBCFWFamilyMHV` (`ParkeTaylorAll.lean`) assumes the recursion already reduced to the surviving diagram. Here
the recursion is assumed in full and the reduction is proved.

* **The family** `A n h l lt`: colour-ordered tree amplitudes of `n` gluons, for every helicity configuration
  `h : Fin n → Bool` (`true` is `+`), square spinors `l` and angle spinors `lt`. Gluons `1, …, n` of the source
  are `0, …, n − 1` here, and `|−P⟩ = −|P⟩`, `|−P] = |P]`.
* **`IsFullBCFWFamily A`** (hypotheses on `A`, all on momentum-conserving kinematics `Conserved l lt`):
  the three-point amplitudes (2.77), (2.78) on their kinematic branches (`three_mhv`, `three_anti`),
  the vanishing of the anti-MHV amplitude on the branch where its square brackets vanish
  (`three_anti_degenerate`) and of the all-plus three-point amplitude (`three_allplus`); the vanishing of the
  `n ≥ 4` amplitudes with at most one negative helicity (`vanishing`, (2.79)–(2.80)); and the recursion (3.7) for
  the adjacent `[0, 1⟩` shift `|0̂] = |0] + z|1]`, `|1̂⟩ = |1⟩ − z|0⟩` with `¬ (h 0 = + ∧ h 1 = −)`
  (`recursion`): `A_n = Σ_I Σ_h A_R(1̂, …, r+2, −P̂^{−h}) A_L(0̂, P̂^{h}, r+3, …, n−1) / P_I²`, over all channels
  `I = {1, …, r + 2}`, `0 ≤ r ≤ n − 4`, and both helicities `h`, each term at the pole `z_I` of `P̂_I²` and for
  every choice of the spinors `|P̂], ⟨P̂|` of the on-shell `P̂_I` (as in `ptShift_factorization`).
  No division by a possibly vanishing bracket enters the hypotheses: the three-point formulas carry the
  nonvanishing of their denominators, and the other branch is the separate field `three_anti_degenerate`.
* **Nondegeneracy** (`IsPoleFamily`, `BCFWGood`): every channel invariant `P_I² ≠ 0`, every pole `z_I` exists
  (`P̂_I(z_I)² = 0`), and the poles are pairwise distinct (simple), for the kinematics and for the merged
  `(n−1)`-point kinematics `reduceSq`, at every level of the recursion.
* **The result** (`eq_parkeTaylor_of_bcfw_full`): for such a family and such kinematics with nonvanishing
  angle brackets, `A_n[0⁻ ⋯ j⁻ ⋯] = ⟨0 j⟩⁴/(⟨01⟩ ⋯ ⟨n−1 0⟩)`. Proof: all channels but `{1, 2}` vanish
  (`chanTerm_dead`: a side with `≥ 4` lines and `≤ 1` negative helicity, an all-plus three-point side, or the
  three-point side `(0̂⁻, P̂⁺, n−1⁺)` whose square brackets vanish at the pole), the surviving diagram is
  the Parke-Taylor recursion of `ParkeTaylorBCFW.lean` and `ParkeTaylorAll.lean` (`chanTerm_kept`), and induction.

## References

* H. Elvang, Y. Huang, *Scattering Amplitudes*, arXiv:1308.1697: (2.77)–(2.80), pp. 23–24; the shifts and the
  recursion (3.1)–(3.8), §3.1–3.2, pp. 34–36; (3.11), p. 37; (3.12)–(3.22), pp. 37–39.
-/

open Matrix

noncomputable section

namespace Lightlike.SpinorHelicity

/-- Line number `a` of the `m + 4` gluons, taken modulo `m + 4`. -/
def lineMod (m a : ℕ) : Fin (m + 4) := ⟨a % (m + 4), Nat.mod_lt _ (by omega)⟩

/-- The line `a` is `a` itself when `a < m + 4`. -/
lemma lineMod_val {m a : ℕ} (h : a < m + 4) : (lineMod m a : ℕ) = a := Nat.mod_eq_of_lt h

/-- The line of an index is that index. -/
lemma lineMod_coe {m : ℕ} (x : Fin (m + 4)) : lineMod m x = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)

/-- The momentum `Σ p_k` of the cyclic interval of lines `1, …, r + 2`. -/
def arcMom {m : ℕ} (l lt : Fin (m + 4) → Fin 2 → ℂ) (r : ℕ) : Fin 4 → ℂ :=
  ∑ a ∈ Finset.range (r + 2), nullMom (l (lineMod m (a + 1))) (lt (lineMod m (a + 1)))

/-- The data of the right amplitude `A_R(1̂, …, r+2, −P̂)`: those of the lines `1, …, r + 2`, then `p` for
the internal line. -/
def rightLines {α : Type*} {m : ℕ} (r : ℕ) (X : Fin (m + 4) → α) (p : α) : Fin (r + 3) → α :=
  fun a => if (a : ℕ) < r + 2 then X (lineMod m (a + 1)) else p

/-- The data of the left amplitude `A_L(0̂, P̂, r+3, …, n−1)`, `n = r + ℓ + 4`: those of line `0`, then `p`
for the internal line, then those of the lines `r + 3, …, r + ℓ + 3`. -/
def leftLines {α : Type*} {m : ℕ} (r ℓ : ℕ) (X : Fin (m + 4) → α) (p : α) : Fin (ℓ + 3) → α :=
  (Fin.cons (X 0) (Fin.cons p (fun k : Fin (ℓ + 1) => X (lineMod m (r + 3 + k)))) :
    Fin (ℓ + 3) → α)

/-- **Simple poles in every channel**: for the `[0, 1⟩` shift, `z r` is a pole of the channel `{1, …, r + 2}`
(`P̂² = 0` at `z = z r`), the channel invariants `P²` are nonzero, and the poles are pairwise distinct. -/
def IsPoleFamily {m : ℕ} (l lt : Fin (m + 4) → Fin 2 → ℂ) (z : ℕ → ℂ) : Prop :=
  (∀ r ≤ m, mdot (arcMom l lt r) (arcMom l lt r) ≠ 0) ∧
  (∀ r ≤ m, mdot (arcMom (bcfwSquare l 0 1 (z r)) (bcfwAngle lt 0 1 (z r)) r)
    (arcMom (bcfwSquare l 0 1 (z r)) (bcfwAngle lt 0 1 (z r)) r) = 0) ∧
  (∀ r ≤ m, ∀ s ≤ m, z r = z s → r = s)

/-- The diagram of the channel `{1, …, r + 2} | {r + 3, …, 0}`, `A_R(1̂, …, r+2, −P̂^{−hL}) A_L(0̂, P̂^{hL},
r+3, …, n−1) / P²`, at the shift `z` with spinors `lP`, `ltP` of `P̂` (`|−P̂] = |P̂]`, `|−P̂⟩ = −|P̂⟩`). -/
def chanTerm {m : ℕ}
    (A : ∀ n : ℕ, (Fin n → Bool) → (Fin n → Fin 2 → ℂ) → (Fin n → Fin 2 → ℂ) → ℂ)
    (h : Fin (m + 4) → Bool) (l lt : Fin (m + 4) → Fin 2 → ℂ) (z : ℂ) (lP ltP : Fin 2 → ℂ)
    (r ℓ : ℕ) (hL : Bool) : ℂ :=
  A (r + 3) (rightLines r h (!hL)) (rightLines r (bcfwSquare l 0 1 z) lP)
      (rightLines r (bcfwAngle lt 0 1 z) (-ltP)) *
    A (ℓ + 3) (leftLines r ℓ h hL) (leftLines r ℓ (bcfwSquare l 0 1 z) lP)
      (leftLines r ℓ (bcfwAngle lt 0 1 z) ltP) / mdot (arcMom l lt r) (arcMom l lt r)

/-- **A family of colour-ordered tree amplitudes with the three-point amplitudes, the vanishing amplitudes
and the full BCFW recursion** (Elvang-Huang (2.77)–(2.80), (3.7)); see the module documentation for the
conventions. `recursion` is the sum over all channels `r + ℓ = n − 4` and both internal helicities. -/
structure IsFullBCFWFamily
    (A : ∀ n : ℕ, (Fin n → Bool) → (Fin n → Fin 2 → ℂ) → (Fin n → Fin 2 → ℂ) → ℂ) : Prop where
  three_mhv : ∀ (c : Fin 3) (l lt : Fin 3 → Fin 2 → ℂ), Conserved l lt →
    angleBr (lt (c + 2)) (lt c) ≠ 0 → angleBr (lt c) (lt (c + 1)) ≠ 0 →
    A 3 (fun i => decide (i = c)) l lt =
      angleBr (lt (c + 1)) (lt (c + 2)) ^ 3 / (angleBr (lt (c + 2)) (lt c) * angleBr (lt c) (lt (c + 1)))
  three_anti : ∀ (c : Fin 3) (l lt : Fin 3 → Fin 2 → ℂ), Conserved l lt →
    squareBr (l (c + 2)) (l c) ≠ 0 → squareBr (l c) (l (c + 1)) ≠ 0 →
    A 3 (fun i => decide (i ≠ c)) l lt = antiMHV3 (l (c + 1)) (l (c + 2)) (l c)
  three_anti_degenerate : ∀ (c : Fin 3) (l lt : Fin 3 → Fin 2 → ℂ), Conserved l lt →
    (squareBr (l (c + 2)) (l c) = 0 ∨ squareBr (l c) (l (c + 1)) = 0) →
    A 3 (fun i => decide (i ≠ c)) l lt = 0
  three_allplus : ∀ l lt : Fin 3 → Fin 2 → ℂ, Conserved l lt → A 3 (fun _ => true) l lt = 0
  vanishing : ∀ (n : ℕ), 4 ≤ n → ∀ (h : Fin n → Bool) (l lt : Fin n → Fin 2 → ℂ), Conserved l lt →
    (∀ a b, h a = false → h b = false → a = b) → A n h l lt = 0
  recursion : ∀ (m : ℕ) (h : Fin (m + 4) → Bool) (l lt : Fin (m + 4) → Fin 2 → ℂ), Conserved l lt →
    ¬ (h 0 = true ∧ h 1 = false) → ∀ z : ℕ → ℂ, IsPoleFamily l lt z →
    ∀ lP ltP : ℕ → Fin 2 → ℂ,
      (∀ r ≤ m, nullMom (lP r) (ltP r) = arcMom (bcfwSquare l 0 1 (z r)) (bcfwAngle lt 0 1 (z r)) r) →
      A (m + 4) h l lt = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, ∑ hL : Bool,
        chanTerm A h l lt (z p.1) (lP p.1) (ltP p.1) p.1 p.2 hL

/-! ## Spinor sums and momentum conservation of the two sides -/

/-- The momentum bispinor is linear in the momentum. -/
def momBispinorL : (Fin 4 → ℂ) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun := momBispinor
  map_add' p q := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [momBispinor] <;> ring
  map_smul' c p := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [momBispinor] <;> ring

/-- The bispinor of a sum of momenta is the sum of the bispinors. -/
lemma momBispinor_sum {ι : Type*} (s : Finset ι) (f : ι → Fin 4 → ℂ) :
    momBispinor (∑ x ∈ s, f x) = ∑ x ∈ s, momBispinor (f x) :=
  map_sum momBispinorL f s

/-- If `P̂ = −λ λ̃` is the sum of the null momenta of an interval, then `λ_a λ̃_b = Σ_k λ_{k,a} λ̃_{k,b}`. -/
lemma spin_of_nullMom_eq_arcMom {m : ℕ} {l lt : Fin (m + 4) → Fin 2 → ℂ} {r : ℕ}
    {lP ltP : Fin 2 → ℂ} (h : nullMom lP ltP = arcMom l lt r) (a b : Fin 2) :
    lP a * ltP b =
      ∑ x ∈ Finset.range (r + 2), l (lineMod m (x + 1)) a * lt (lineMod m (x + 1)) b := by
  have e : momBispinor (nullMom lP ltP) = momBispinor (arcMom l lt r) := by rw [h]
  rw [arcMom, momBispinor_sum] at e
  simp only [momBispinor_nullMom] at e
  have e2 := congrFun (congrFun e a) b
  simpa [vecMulVec_apply, Matrix.sum_apply, Finset.sum_neg_distrib] using e2

/-- **The sum over all lines splits** into line `0`, the interval `1, …, r + 2` and the remaining lines. -/
lemma sum_split {M : Type*} [AddCommMonoid M] {m r ℓ : ℕ} (hrl : r + ℓ = m) (G : Fin (m + 4) → M) :
    ∑ x, G x = G 0 + ∑ a ∈ Finset.range (r + 2), G (lineMod m (a + 1)) +
      ∑ k : Fin (ℓ + 1), G (lineMod m (r + 3 + k)) := by
  have h2 : r + 2 + (ℓ + 1) + 1 = m + 4 := by omega
  have h1 : ∑ x, G x = ∑ i ∈ Finset.range (r + 2 + (ℓ + 1) + 1), G (lineMod m i) := by
    rw [h2, Finset.sum_range]
    exact Finset.sum_congr rfl fun x _ => by rw [lineMod_coe]
  have h3 : ∑ x ∈ Finset.range (ℓ + 1), G (lineMod m (r + 2 + x + 1)) =
      ∑ k : Fin (ℓ + 1), G (lineMod m (r + 3 + k)) := by
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun k _ => by rw [show r + 2 + (k : ℕ) + 1 = r + 3 + k by omega]
  have h0 : lineMod m 0 = 0 := Fin.ext (by simp [lineMod])
  rw [h1, Finset.sum_range_succ', Finset.sum_range_add, h0, h3]
  abel

/-- Momentum conservation, `Σ λ_i λ̃_i = 0`, says the null momenta sum to zero. -/
lemma sum_nullMom_eq_zero {n : ℕ} {l lt : Fin n → Fin 2 → ℂ} (h : Conserved l lt) :
    ∑ x, nullMom (l x) (lt x) = 0 := by
  apply momEquiv.injective
  show momBispinor _ = momBispinor 0
  rw [momBispinor_sum]
  ext a b
  have h0 : momBispinor (0 : Fin 4 → ℂ) a b = 0 := by
    fin_cases a <;> fin_cases b <;> simp [momBispinor]
  rw [h0]
  simp only [momBispinor_nullMom, Matrix.sum_apply, Matrix.neg_apply, vecMulVec_apply,
    Finset.sum_neg_distrib, h a b, neg_zero]

/-- The right amplitude conserves momentum, given the spinors of the internal line. -/
lemma conserved_rightLines {m r : ℕ} {l lt : Fin (m + 4) → Fin 2 → ℂ} {lP ltP : Fin 2 → ℂ}
    (hP : ∀ a b, lP a * ltP b =
      ∑ x ∈ Finset.range (r + 2), l (lineMod m (x + 1)) a * lt (lineMod m (x + 1)) b) :
    Conserved (rightLines r l lP) (rightLines r lt (-ltP)) := by
  intro a b
  rw [Fin.sum_univ_castSucc]
  have e1 : ∀ x : Fin (r + 2), rightLines r l lP (Fin.castSucc x) a *
      rightLines r lt (-ltP) (Fin.castSucc x) b =
      l (lineMod m ((x : ℕ) + 1)) a * lt (lineMod m ((x : ℕ) + 1)) b := by
    intro x; simp [rightLines]
  have e2 : rightLines r l lP (Fin.last (r + 2)) a * rightLines r lt (-ltP) (Fin.last (r + 2)) b =
      -(lP a * ltP b) := by
    simp [rightLines, Fin.val_last]
  rw [Finset.sum_congr rfl fun x _ => e1 x, e2, Fin.sum_univ_eq_sum_range
    (fun x => l (lineMod m (x + 1)) a * lt (lineMod m (x + 1)) b) (r + 2), ← hP a b]
  ring

/-- The left amplitude conserves momentum, given momentum conservation of all lines and the spinors of
the internal line. -/
lemma conserved_leftLines {m r ℓ : ℕ} (hrl : r + ℓ = m) {l lt : Fin (m + 4) → Fin 2 → ℂ}
    (hc : Conserved l lt) {lP ltP : Fin 2 → ℂ}
    (hP : ∀ a b, lP a * ltP b =
      ∑ x ∈ Finset.range (r + 2), l (lineMod m (x + 1)) a * lt (lineMod m (x + 1)) b) :
    Conserved (leftLines r ℓ l lP) (leftLines r ℓ lt ltP) := by
  intro a b
  have hs := sum_split hrl (fun x => l x a * lt x b)
  rw [hc a b] at hs
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [leftLines, Fin.cons_zero, Fin.cons_succ]
  rw [← hP a b] at hs
  linear_combination -hs


/-! ## The other channels vanish -/

/-- The helicity configuration with negative helicity at the gluons `0` and `j` (`true` is `+`). -/
def mhvHel {k : ℕ} (j : Fin (k + 1)) : Fin (k + 1) → Bool := fun a => decide (a ≠ 0 ∧ a ≠ j)

/-- For `ℓ = 0` the pole condition forces the square brackets of the last line and the shifted line `0` to
vanish: `[n−1, 0̂] = 0`. -/
lemma square_wrong_branch {m : ℕ} {l lt : Fin (m + 4) → Fin 2 → ℂ} (hc : Conserved l lt)
    (hg : GenericAngles lt) {z : ℂ}
    (hpole : mdot (arcMom (bcfwSquare l 0 1 z) (bcfwAngle lt 0 1 z) m)
      (arcMom (bcfwSquare l 0 1 z) (bcfwAngle lt 0 1 z) m) = 0) :
    squareBr (l (lineMod m (m + 3))) (l 0 + z • l 1) = 0 := by
  have hc' := conserved_bcfw hc (i := 0) (j := 1) zero_ne_one z
  have hsum := sum_nullMom_eq_zero hc'
  have hs := sum_split (m := m) (r := m) (ℓ := 0) (by omega)
    (fun x => nullMom (bcfwSquare l 0 1 z x) (bcfwAngle lt 0 1 z x))
  rw [hsum] at hs
  have hx0 : lineMod m (m + 3) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    rw [lineMod_val (by omega)] at this
    simp at this
  have hx1 : lineMod m (m + 3) ≠ 1 := by
    intro h
    have := congrArg Fin.val h
    rw [lineMod_val (by omega)] at this
    simp at this
  have hS : arcMom (bcfwSquare l 0 1 z) (bcfwAngle lt 0 1 z) m =
      -(nullMom (bcfwSquare l 0 1 z 0) (bcfwAngle lt 0 1 z 0) +
        nullMom (bcfwSquare l 0 1 z (lineMod m (m + 3))) (bcfwAngle lt 0 1 z (lineMod m (m + 3)))) := by
    refine eq_neg_of_add_eq_zero_left ?_
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero] at hs
    unfold arcMom
    have e : ∀ a b c : Fin 4 → ℂ, b + (a + c) = a + b + c := fun a b c => by abel
    rw [e]
    exact hs.symm
  have h0 : bcfwAngle lt 0 1 z 0 = lt 0 := Function.update_of_ne zero_ne_one _ _
  have hx : bcfwAngle lt 0 1 z (lineMod m (m + 3)) = lt (lineMod m (m + 3)) :=
    Function.update_of_ne hx1 _ _
  have hlx : bcfwSquare l 0 1 z (lineMod m (m + 3)) = l (lineMod m (m + 3)) :=
    Function.update_of_ne hx0 _ _
  have hl0 : bcfwSquare l 0 1 z 0 = l 0 + z • l 1 := Function.update_self _ _ _
  have hnn : ∀ p : Fin 4 → ℂ, mdot (-p) (-p) = mdot p p := fun p => by
    simp only [mdot, Pi.neg_apply]; ring
  rw [hS, hnn] at hpole
  have hm := mandelstam_nullMom (bcfwSquare l 0 1 z 0) (bcfwAngle lt 0 1 z 0)
    (bcfwSquare l 0 1 z (lineMod m (m + 3))) (bcfwAngle lt 0 1 z (lineMod m (m + 3)))
  rw [mandelstam, hpole, neg_zero, h0, hx, hlx, hl0] at hm
  have hang : angleBr (lt 0) (lt (lineMod m (m + 3))) ≠ 0 := hg _ _ (Ne.symm hx0)
  exact (mul_eq_zero.1 hm.symm).resolve_left hang

/-- The right helicities have at most one negative one: the line `j − 1` if it lies on the right, and the
internal line if it has negative helicity. -/
lemma rightLines_mhv_atMostOne {m r ℓ : ℕ} (hrl : r + ℓ = m) (j : Fin (m + 4)) (hL : Bool)
    (hcond : r + 2 < (j : ℕ) ∨ hL = false) :
    ∀ a b, rightLines r (mhvHel j) (!hL) a = false → rightLines r (mhvHel j) (!hL) b = false →
      a = b := by
  have key : ∀ c : Fin (r + 3), rightLines r (mhvHel j) (!hL) c = false →
      ((c : ℕ) < r + 2 ∧ (c : ℕ) + 1 = j) ∨ ((c : ℕ) = r + 2 ∧ hL = true) := by
    intro c hc
    by_cases h : (c : ℕ) < r + 2
    · left
      refine ⟨h, ?_⟩
      simp only [rightLines, mhvHel, h, ↓reduceIte, decide_eq_false_iff_not, not_and_or, not_not] at hc
      have hv : (lineMod m ((c : ℕ) + 1) : ℕ) = c + 1 := lineMod_val (by omega)
      rcases hc with h0 | hj
      · have := congrArg Fin.val h0; rw [hv] at this; simp at this
      · have := congrArg Fin.val hj; rw [hv] at this; exact this
    · right
      have : (c : ℕ) = r + 2 := by have := c.isLt; omega
      refine ⟨this, ?_⟩
      simp only [rightLines, mhvHel, h, ite_false] at hc
      simpa using hc
  intro a b ha hb
  apply Fin.ext
  rcases key a ha with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;> rcases key b hb with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
  · omega
  · rcases hcond with h | h
    · omega
    · rw [h] at hb2; exact absurd hb2 (by simp)
  · rcases hcond with h | h
    · omega
    · rw [h] at ha2; exact absurd ha2 (by simp)
  · omega

/-- With `j ≥ 3` and a positive right internal line, the three-point right amplitude is all-plus. -/
lemma rightLines_mhv_allPlus {m : ℕ} (j : Fin (m + 4)) (hj : 3 ≤ (j : ℕ)) :
    rightLines 0 (mhvHel j) (!false) = fun _ => true := by
  funext a
  have ha : (a : ℕ) < 2 ∨ (a : ℕ) = 2 := by have := a.isLt; omega
  rcases ha with ha | ha
  · simp only [rightLines, mhvHel, ha, ↓reduceIte, decide_eq_true_eq]
    have hv : (lineMod m ((a : ℕ) + 1) : ℕ) = a + 1 := lineMod_val (by omega)
    constructor
    · intro h; have := congrArg Fin.val h; rw [hv] at this; simp at this
    · intro h; have := congrArg Fin.val h; rw [hv] at this; omega
  · simp [rightLines, ha]

/-- The left helicities have at most one negative one (the shifted line `0`) when the internal line is
positive and `j` lies on the right. -/
lemma leftLines_mhv_atMostOne {m r ℓ : ℕ} (hrl : r + ℓ = m) (j : Fin (m + 4)) (hj : (j : ℕ) ≤ r + 2) :
    ∀ a b, leftLines r ℓ (mhvHel j) true a = false → leftLines r ℓ (mhvHel j) true b = false →
      a = b := by
  have key : ∀ c : Fin (ℓ + 3), leftLines r ℓ (mhvHel j) true c = false → c = 0 := by
    intro c hc
    cases c using Fin.cases with
    | zero => rfl
    | succ c' =>
      cases c' using Fin.cases with
      | zero => simp [leftLines] at hc
      | succ k =>
        exfalso
        simp only [leftLines, Fin.cons_succ, mhvHel, decide_eq_false_iff_not, not_and_or,
          not_not] at hc
        have hv : (lineMod m (r + 3 + (k : ℕ)) : ℕ) = r + 3 + k :=
          lineMod_val (by have := k.isLt; omega)
        rcases hc with h0 | hjk
        · have := congrArg Fin.val h0; rw [hv] at this; simp at this
        · have := congrArg Fin.val hjk; rw [hv] at this; omega
  intro a b ha hb
  rw [key a ha, key b hb]

/-- The three-point left helicity configuration `(−, +, +)`. -/
lemma leftLines_mhv_three {m r : ℕ} (hrl : r + 0 = m) (j : Fin (m + 4)) (hj : (j : ℕ) ≤ r + 2) :
    leftLines r 0 (mhvHel j) true = fun i => decide (i ≠ 0) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [leftLines, mhvHel]
  | succ i' =>
    cases i' using Fin.cases with
    | zero => simp [leftLines]
    | succ k =>
      have hk : k = 0 := Subsingleton.elim _ _
      subst hk
      simp only [leftLines, Fin.cons_succ, mhvHel]
      have hv : (lineMod m (r + 3 + ((0 : Fin 1) : ℕ)) : ℕ) = r + 3 := by
        rw [lineMod_val (by omega)]; simp
      simp only [Fin.succ_ne_zero, ne_eq, not_false_eq_true, decide_true, decide_eq_true_eq]
      constructor
      · intro h; have := congrArg Fin.val h; rw [hv] at this; simp at this
      · intro h; have := congrArg Fin.val h; rw [hv] at this; omega

/-- **Every channel diagram except the kept one vanishes** for the amplitude with negative-helicity gluons `0`
and `j` (`j ≠ 0`): the kept diagram is the `{1, 2} | {3, …, 0}` channel with internal helicity `+` on the left
exactly if `j ≥ 3`. -/
lemma chanTerm_dead {A : ∀ n : ℕ, (Fin n → Bool) → (Fin n → Fin 2 → ℂ) → (Fin n → Fin 2 → ℂ) → ℂ}
    (hA : IsFullBCFWFamily A) {m : ℕ} (j : Fin (m + 4)) {l lt : Fin (m + 4) → Fin 2 → ℂ}
    (hc : Conserved l lt) (hg : GenericAngles lt) {z : ℂ} {lP ltP : Fin 2 → ℂ} {r ℓ : ℕ}
    (hrl : r + ℓ = m)
    (hpole : mdot (arcMom (bcfwSquare l 0 1 z) (bcfwAngle lt 0 1 z) r)
      (arcMom (bcfwSquare l 0 1 z) (bcfwAngle lt 0 1 z) r) = 0)
    (hP : nullMom lP ltP = arcMom (bcfwSquare l 0 1 z) (bcfwAngle lt 0 1 z) r) (hL : Bool)
    (hnk : ¬ (r = 0 ∧ hL = decide (3 ≤ (j : ℕ)))) :
    chanTerm A (mhvHel j) l lt z lP ltP r ℓ hL = 0 := by
  have hc' := conserved_bcfw hc (i := 0) (j := 1) zero_ne_one z
  have hP' := spin_of_nullMom_eq_arcMom hP
  have hcR := conserved_rightLines hP'
  have hcL := conserved_leftLines hrl hc' hP'
  by_cases hLd : (j : ℕ) ≤ r + 2 ∧ hL = true
  · obtain ⟨hj, hLt⟩ := hLd
    subst hLt
    have hLz : A (ℓ + 3) (leftLines r ℓ (mhvHel j) true) (leftLines r ℓ (bcfwSquare l 0 1 z) lP)
        (leftLines r ℓ (bcfwAngle lt 0 1 z) ltP) = 0 := by
      rcases Nat.eq_zero_or_pos ℓ with h0 | h0
      · subst h0
        have hrm : m = r := by omega
        subst hrm
        have hsq := square_wrong_branch hc hg hpole
        rw [leftLines_mhv_three hrl j hj]
        have e2 : leftLines m 0 (bcfwSquare l 0 1 z) lP 2 = l (lineMod m (m + 3)) := by
          have hx0 : lineMod m (m + 3) ≠ 0 := by
            intro h
            have := congrArg Fin.val h
            rw [lineMod_val (by omega)] at this
            simp at this
          show leftLines m 0 (bcfwSquare l 0 1 z) lP (Fin.succ (Fin.succ 0)) = _
          simp only [leftLines, Fin.cons_succ, Fin.val_zero, Nat.add_zero, bcfwSquare]
          exact Function.update_of_ne hx0 _ _
        have e0 : leftLines m 0 (bcfwSquare l 0 1 z) lP 0 = l 0 + z • l 1 := by
          simp [leftLines, bcfwSquare]
        refine hA.three_anti_degenerate 0 _ _ (by simpa using hcL) (Or.inl ?_)
        show squareBr (leftLines m 0 (bcfwSquare l 0 1 z) lP 2)
          (leftLines m 0 (bcfwSquare l 0 1 z) lP 0) = 0
        rw [e2, e0]
        exact hsq
      · exact hA.vanishing (ℓ + 3) (by omega) _ _ _ hcL (leftLines_mhv_atMostOne hrl j hj)
    simp [chanTerm, hLz]
  · have hcond : r + 2 < (j : ℕ) ∨ hL = false := by
      by_contra hcon
      push Not at hcon
      exact hLd ⟨by omega, by simpa using hcon.2⟩
    have hRz : A (r + 3) (rightLines r (mhvHel j) (!hL)) (rightLines r (bcfwSquare l 0 1 z) lP)
        (rightLines r (bcfwAngle lt 0 1 z) (-ltP)) = 0 := by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · subst h0
        have hLf : hL = false ∧ 3 ≤ (j : ℕ) := by
          rcases Bool.eq_false_or_eq_true hL with h | h
          · exfalso
            subst h
            apply hLd
            refine ⟨?_, rfl⟩
            by_contra hj3
            exact hnk ⟨rfl, by simp; omega⟩
          · refine ⟨h, ?_⟩
            subst h
            by_contra hj3
            exact hnk ⟨rfl, by simp; omega⟩
        obtain ⟨hLf, hj3⟩ := hLf
        subst hLf
        rw [rightLines_mhv_allPlus j hj3]
        exact hA.three_allplus _ _ hcR
      · exact hA.vanishing (r + 3) (by omega) _ _ _ hcR (rightLines_mhv_atMostOne hrl j hL hcond)
    simp [chanTerm, hRz]

/-! ## The kept channel and the induction -/

/-- Line `1`. -/
lemma lineMod_one (m : ℕ) : lineMod m 1 = 1 := Fin.ext (by simp [lineMod, Nat.mod_eq_of_lt])

/-- Line `2`. -/
lemma lineMod_two (m : ℕ) : lineMod m 2 = 2 := Fin.ext (by
  simp only [lineMod, Fin.val_two]; exact Nat.mod_eq_of_lt (by omega))

/-- Lines `3, 4, …`. -/
lemma lineMod_three_add {m : ℕ} (k : Fin (m + 1)) : lineMod m (3 + (k : ℕ)) = k.succ.succ.succ :=
  Fin.ext (by rw [lineMod_val (by have := k.isLt; omega)]; simp; omega)

/-- The squares of the `(n−1)`-point kinematics `(1̂, P̂, 4, …, n)` of the `[1, 2⟩` shift (gluons `0, 1, 2` here
merged), for `⟨P̂| = ⟨3|`: `(|1̂], |P̂], |4], …)` with `|P̂] = c|2] + |3]`, `c = ⟨12⟩/⟨13⟩`. -/
def reduceSq {m : ℕ} (l lt : Fin (m + 4) → Fin 2 → ℂ) : Fin (m + 3) → Fin 2 → ℂ :=
  Fin.cons (l 0 + (angleBr (lt 1) (lt 2) / angleBr (lt 0) (lt 2)) • l 1)
    (Fin.cons ((angleBr (lt 0) (lt 1) / angleBr (lt 0) (lt 2)) • l 1 + l 2)
      (fun k : Fin (m + 1) => l k.succ.succ.succ))

/-- The kinematic non-degeneracy needed at every level of the recursion: for the `[0, 1⟩` shift of the
`m + 3` lines (`m + 3 ≥ 4`) the channel invariants are nonzero and the channel poles exist and are distinct,
and the same holds for the merged kinematics `reduceSq` one level down. -/
def BCFWGood : ∀ m : ℕ, (Fin (m + 3) → Fin 2 → ℂ) → (Fin (m + 3) → Fin 2 → ℂ) → Prop
  | 0, _, _ => True
  | m + 1, l, lt => (∃ z, IsPoleFamily l lt z) ∧
      BCFWGood m (reduceSq l lt) (lt ∘ (1 : Fin (m + 4)).succAbove)

/-- The squares of the left amplitude of the first channel at its pole are those of `reduceSq`. -/
lemma leftLines_zero_sq {m : ℕ} (l lt : Fin (m + 4) → Fin 2 → ℂ) :
    leftLines 0 m (bcfwSquare l 0 1 (angleBr (lt 1) (lt 2) / angleBr (lt 0) (lt 2)))
      ((angleBr (lt 0) (lt 1) / angleBr (lt 0) (lt 2)) • l 1 + l 2) = reduceSq l lt := by
  funext a
  cases a using Fin.cases with
  | zero => simp [leftLines, reduceSq, bcfwSquare]
  | succ a' =>
    cases a' using Fin.cases with
    | zero => simp [leftLines, reduceSq]
    | succ k =>
      simp only [leftLines, reduceSq, Fin.cons_succ, zero_add]
      rw [lineMod_three_add, bcfwSquare, Function.update_of_ne]
      intro h
      have := congrArg Fin.val h
      simp at this

/-- The angles of the left amplitude of the first channel are those of the lines `0, 2, 3, …`. -/
lemma leftLines_zero_ang {m : ℕ} (lt : Fin (m + 4) → Fin 2 → ℂ) (z : ℂ) :
    leftLines 0 m (bcfwAngle lt 0 1 z) (lt 2) = lt ∘ (1 : Fin (m + 4)).succAbove := by
  rw [← cons_eq_comp_succAbove]
  funext a
  cases a using Fin.cases with
  | zero => simp [leftLines, bcfwAngle]
  | succ a' =>
    cases a' using Fin.cases with
    | zero => simp [leftLines]
    | succ k =>
      simp only [leftLines, Fin.cons_succ, zero_add]
      rw [lineMod_three_add, bcfwAngle, Function.update_of_ne]
      intro h
      have := congrArg Fin.val h
      simp at this

/-- Helicities of the left amplitude of the first channel, `j ∈ {1, 2}`: the internal line is negative. -/
lemma leftLines_zero_mhv_low {m : ℕ} (j : Fin (m + 4)) (hj1 : 1 ≤ (j : ℕ)) (hj2 : (j : ℕ) ≤ 2) :
    leftLines 0 m (mhvHel j) false = mhvHel (1 : Fin (m + 3)) := by
  funext a
  cases a using Fin.cases with
  | zero => simp [leftLines, mhvHel]
  | succ a' =>
    cases a' using Fin.cases with
    | zero => simp [leftLines, mhvHel]
    | succ k =>
      simp only [leftLines, Fin.cons_succ, zero_add, lineMod_three_add, mhvHel, decide_eq_decide]
      constructor
      · rintro ⟨_, h⟩
        refine ⟨Fin.succ_ne_zero _, fun e => ?_⟩
        have := congrArg Fin.val e
        simp at this
      · rintro ⟨_, h⟩
        refine ⟨Fin.succ_ne_zero _, fun e => h ?_⟩
        have := congrArg Fin.val e
        simp at this
        apply Fin.ext
        simp
        omega

/-- Helicities of the left amplitude of the first channel, `j ≥ 3`: the internal line is positive and the
negative gluon `j` becomes `j − 1`. -/
lemma leftLines_zero_mhv_high {m : ℕ} (j : Fin (m + 4)) (hj : 3 ≤ (j : ℕ)) :
    leftLines 0 m (mhvHel j) true = mhvHel (⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ : Fin (m + 3)) := by
  funext a
  cases a using Fin.cases with
  | zero => simp [leftLines, mhvHel]
  | succ a' =>
    cases a' using Fin.cases with
    | zero =>
      have hne : (1 : Fin (m + 3)) ≠ ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ := fun e => by
        have := congrArg Fin.val e
        simp at this
        omega
      simp [leftLines, mhvHel, hne]
    | succ k =>
      simp only [leftLines, Fin.cons_succ, zero_add, lineMod_three_add, mhvHel, decide_eq_decide]
      constructor
      · rintro ⟨_, h⟩
        refine ⟨Fin.succ_ne_zero _, fun e => h ?_⟩
        have := congrArg Fin.val e
        simp at this
        apply Fin.ext
        simp
        omega
      · rintro ⟨_, h⟩
        refine ⟨Fin.succ_ne_zero _, fun e => h ?_⟩
        have := congrArg Fin.val e
        simp at this
        apply Fin.ext
        simp
        omega

/-- The value of the line `1`. -/
lemma fin_val_one (m : ℕ) : ((1 : Fin (m + 4)) : ℕ) = 1 := by simp

/-- The value of the line `2`. -/
lemma fin_val_two (m : ℕ) : ((2 : Fin (m + 4)) : ℕ) = 2 := by simp

/-- The value of the line `3`. -/
lemma fin_val_three (m : ℕ) : ((3 : Fin (m + 4)) : ℕ) = 3 := by simp

/-- `1 ≠ 0` among the lines. -/
lemma fin_ne_one_zero (m : ℕ) : (1 : Fin (m + 4)) ≠ 0 := fun e => by
  have := congrArg Fin.val e; rw [fin_val_one] at this; simp at this

/-- `2 ≠ 0` among the lines. -/
lemma fin_ne_two_zero (m : ℕ) : (2 : Fin (m + 4)) ≠ 0 := fun e => by
  have := congrArg Fin.val e; rw [fin_val_two] at this; simp at this

/-- `2 ≠ 1` among the lines. -/
lemma fin_ne_two_one (m : ℕ) : (2 : Fin (m + 4)) ≠ 1 := fun e => by
  have := congrArg Fin.val e; rw [fin_val_two, fin_val_one] at this; simp at this

/-- Right helicities of the first channel for `j = 1`: `(−, +, +)`. -/
lemma rightLines_zero_one {m : ℕ} (j : Fin (m + 4)) (hj : j = 1) :
    rightLines 0 (mhvHel j) (!false) = fun i : Fin 3 => decide (i ≠ 0) := by
  subst hj
  funext i
  fin_cases i <;> simp [rightLines, mhvHel, lineMod_one, lineMod_two, fin_ne_two_zero, fin_ne_two_one]

/-- Right helicities of the first channel for `j = 2`: `(+, −, +)`. -/
lemma rightLines_zero_two {m : ℕ} (j : Fin (m + 4)) (hj : j = 2) :
    rightLines 0 (mhvHel j) (!false) = fun i : Fin 3 => decide (i ≠ 1) := by
  subst hj
  funext i
  fin_cases i <;> simp [rightLines, mhvHel, lineMod_one, lineMod_two, fin_ne_two_zero,
    (fin_ne_two_one m).symm]

/-- Right helicities of the first channel for `j ≥ 3`: `(+, +, −)`. -/
lemma rightLines_zero_high {m : ℕ} (j : Fin (m + 4)) (hj : 3 ≤ (j : ℕ)) :
    rightLines 0 (mhvHel j) (!true) = fun i : Fin 3 => decide (i ≠ 2) := by
  funext i
  have h1 : (1 : Fin (m + 4)) ≠ j := fun e => by
    have := congrArg Fin.val e; rw [fin_val_one] at this; omega
  have h2 : (2 : Fin (m + 4)) ≠ j := fun e => by
    have := congrArg Fin.val e; rw [fin_val_two] at this; omega
  fin_cases i <;> simp [rightLines, mhvHel, lineMod_one, lineMod_two, h1, h2, fin_ne_two_zero]

/-- The spinor matrix `|P̂]⟨3|`, `|P̂] = c|2] + |3]`, of the merged line is nonzero when `[23] ≠ 0` and
`⟨13⟩ ≠ 0`. -/
lemma vecMulVec_ne_zero_of_bracket {m : ℕ} {l lt : Fin (m + 4) → Fin 2 → ℂ} (c : ℂ)
    (h02 : angleBr (lt 0) (lt 2) ≠ 0) (hs12 : squareBr (l 1) (l 2) ≠ 0) :
    vecMulVec (c • l 1 + l 2) (lt 2) ≠ 0 := by
  intro h0
  have hlt2 : lt 2 ≠ 0 := fun e => h02 (by rw [e, angleBr_eq]; simp)
  obtain ⟨b, hb⟩ : ∃ b, lt 2 b ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hlt2 (funext hcon)
  have hl : c • l 1 + l 2 ≠ 0 := by
    intro e
    apply hs12
    have : l 2 = -(c • l 1) := eq_neg_of_add_eq_zero_right e
    rw [this, squareBr_eq]
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨a, ha⟩ : ∃ a, (c • l 1 + l 2) a ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hl (funext hcon)
  have e := congrFun (congrFun h0 a) b
  simp only [vecMulVec_apply, Matrix.zero_apply] at e
  exact (mul_ne_zero ha hb) e

/-- **The kept diagram** is the Parke-Taylor amplitude: with the induction hypothesis for the merged `(n−1)`-point
kinematics, the `{1, 2} | {3, …, 0}` channel diagram of the amplitude with negative gluons `0`, `j` is
`⟨0 j⟩⁴/(⟨01⟩ ⋯ ⟨n−1 0⟩)`. -/
lemma chanTerm_kept {A : ∀ n : ℕ, (Fin n → Bool) → (Fin n → Fin 2 → ℂ) → (Fin n → Fin 2 → ℂ) → ℂ}
    (hA : IsFullBCFWFamily A) {m : ℕ} (j : Fin (m + 4)) (hj : j ≠ 0)
    {l lt : Fin (m + 4) → Fin 2 → ℂ} (hg : GenericAngles lt) (hs12 : squareBr (l 1) (l 2) ≠ 0)
    (hP0 : mdot (arcMom l lt 0) (arcMom l lt 0) = angleBr (lt 1) (lt 2) * squareBr (l 1) (l 2))
    (hPk : nullMom ((angleBr (lt 0) (lt 1) / angleBr (lt 0) (lt 2)) • l 1 + l 2) (lt 2) =
      arcMom (bcfwSquare l 0 1 (angleBr (lt 1) (lt 2) / angleBr (lt 0) (lt 2)))
        (bcfwAngle lt 0 1 (angleBr (lt 1) (lt 2) / angleBr (lt 0) (lt 2))) 0)
    (ih : ∀ j' : Fin (m + 3), j' ≠ 0 →
      A (m + 3) (mhvHel j') (reduceSq l lt) (lt ∘ (1 : Fin (m + 4)).succAbove) =
        parkeTaylor ((lt ∘ (1 : Fin (m + 4)).succAbove) 0) ((lt ∘ (1 : Fin (m + 4)).succAbove) j')
          (lt ∘ (1 : Fin (m + 4)).succAbove)) :
    chanTerm A (mhvHel j) l lt (angleBr (lt 1) (lt 2) / angleBr (lt 0) (lt 2))
      ((angleBr (lt 0) (lt 1) / angleBr (lt 0) (lt 2)) • l 1 + l 2) (lt 2) 0 m
      (decide (3 ≤ (j : ℕ))) = parkeTaylor (lt 0) (lt j) lt := by
  have ne : ∀ a b : Fin (m + 4), (a : ℕ) ≠ b → a ≠ b := fun a b h e => h (congrArg Fin.val e)
  have h01 := hg 0 1 (ne _ _ (by rw [fin_val_one]; simp))
  have h02 := hg 0 2 (ne _ _ (by rw [fin_val_two]; simp))
  have h12 := hg 1 2 (ne _ _ (by rw [fin_val_one, fin_val_two]; simp))
  have h23 := hg 2 3 (ne _ _ (by rw [fin_val_two, fin_val_three]; simp))
  have hR := restProd_ne_zero hg
  have hjv : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext (by simpa using h))
  have hL0 : (lt ∘ (1 : Fin (m + 4)).succAbove) 0 = lt 0 := by
    simp [Fin.succAbove_of_castSucc_lt _ _ (show (Fin.castSucc 0 : Fin (m + 4)) < 1 from by
      rw [Fin.lt_def]; simp)]
  have hL1 : (lt ∘ (1 : Fin (m + 4)).succAbove) 1 = lt 2 := by
    simp only [Function.comp_apply]
    congr 1
  set c := angleBr (lt 0) (lt 1) / angleBr (lt 0) (lt 2) with hc
  set zs := angleBr (lt 1) (lt 2) / angleBr (lt 0) (lt 2) with hzs
  have hc0 : c ≠ 0 := div_ne_zero h01 h02
  have hP0ne : vecMulVec (c • l 1 + l 2) (lt 2) ≠ 0 := vecMulVec_ne_zero_of_bracket c h02 hs12
  have hPk' := spin_of_nullMom_eq_arcMom hPk
  have hcR := conserved_rightLines hPk'
  have hq : squareBr (l 2) (l 1) = -squareBr (l 1) (l 2) := squareBr_antisymm _ _
  have hq1 : squareBr (c • l 1 + l 2) (l 1) ≠ 0 := by
    have : squareBr (c • l 1 + l 2) (l 1) = squareBr (l 2) (l 1) := by
      simp only [squareBr_eq, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    rw [this, hq]; exact neg_ne_zero.2 hs12
  have hq2 : squareBr (l 2) (c • l 1 + l 2) ≠ 0 := by
    have : squareBr (l 2) (c • l 1 + l 2) = c * squareBr (l 2) (l 1) := by
      simp only [squareBr_eq, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    rw [this, hq]; exact mul_ne_zero hc0 (neg_ne_zero.2 hs12)
  have eR0 : rightLines 0 (bcfwSquare l 0 1 zs) (c • l 1 + l 2) 0 = l 1 := by
    simp [rightLines, lineMod_one, bcfwSquare]
  have eR1 : rightLines 0 (bcfwSquare l 0 1 zs) (c • l 1 + l 2) 1 = l 2 := by
    simp [rightLines, lineMod_two, bcfwSquare, Function.update_of_ne (fin_ne_two_zero m)]
  have eR2 : rightLines 0 (bcfwSquare l 0 1 zs) (c • l 1 + l 2) 2 = c • l 1 + l 2 := by
    simp [rightLines]
  unfold chanTerm
  rw [hP0, leftLines_zero_sq, leftLines_zero_ang]
  rcases (show (j : ℕ) = 1 ∨ (j : ℕ) = 2 ∨ 3 ≤ (j : ℕ) by omega) with h | h | h
  · -- `j = 1`
    have hj1 : j = 1 := Fin.ext (by rw [h, fin_val_one])
    have hd : decide (3 ≤ (j : ℕ)) = false := by simp; omega
    rw [hd, rightLines_zero_one j hj1, leftLines_zero_mhv_low j (by omega) (by omega)]
    have hAR : A 3 (fun i : Fin 3 => decide (i ≠ 0)) (rightLines 0 (bcfwSquare l 0 1 zs) (c • l 1 + l 2))
        (rightLines 0 (bcfwAngle lt 0 1 zs) (-lt 2)) = antiMHV3 (l 2) (c • l 1 + l 2) (l 1) := by
      rw [hA.three_anti 0 _ _ hcR (by
          show squareBr (rightLines 0 (bcfwSquare l 0 1 zs) (c • l 1 + l 2) 2)
            (rightLines 0 (bcfwSquare l 0 1 zs) (c • l 1 + l 2) 0) ≠ 0
          rw [eR2, eR0]; exact hq1) (by
          show squareBr (rightLines 0 (bcfwSquare l 0 1 zs) (c • l 1 + l 2) 0)
            (rightLines 0 (bcfwSquare l 0 1 zs) (c • l 1 + l 2) 1) ≠ 0
          rw [eR0, eR1]; exact hs12)]
      show antiMHV3 (rightLines 0 (bcfwSquare l 0 1 zs) (c • l 1 + l 2) 1)
        (rightLines 0 (bcfwSquare l 0 1 zs) (c • l 1 + l 2) 2)
        (rightLines 0 (bcfwSquare l 0 1 zs) (c • l 1 + l 2) 0) = _
      rw [eR0, eR1, eR2]
    rw [hAR, ih 1 one_ne_zero, hL0, hL1]
    have key := parkeTaylor_bcfw l lt h01 h02 h12 h23 hR hs12 (lP := c • l 1 + l 2) (ltP := lt 2) rfl hP0ne
    rw [cons_eq_comp_succAbove] at key
    subst hj1
    rw [key]
    ring
  · -- `j = 2`
    have hj2 : j = 2 := Fin.ext (by rw [h, fin_val_two])
    have hd : decide (3 ≤ (j : ℕ)) = false := by simp; omega
    rw [hd, rightLines_zero_two j hj2, leftLines_zero_mhv_low j (by omega) (by omega)]
    have hAR : A 3 (fun i : Fin 3 => decide (i ≠ 1)) (rightLines 0 (bcfwSquare l 0 1 zs) (c • l 1 + l 2))
        (rightLines 0 (bcfwAngle lt 0 1 zs) (-lt 2)) = antiMHV3 (c • l 1 + l 2) (l 1) (l 2) := by
      rw [hA.three_anti 1 _ _ hcR (by
          show squareBr (rightLines 0 (bcfwSquare l 0 1 zs) (c • l 1 + l 2) 0)
            (rightLines 0 (bcfwSquare l 0 1 zs) (c • l 1 + l 2) 1) ≠ 0
          rw [eR0, eR1]; exact hs12) (by
          show squareBr (rightLines 0 (bcfwSquare l 0 1 zs) (c • l 1 + l 2) 1)
            (rightLines 0 (bcfwSquare l 0 1 zs) (c • l 1 + l 2) 2) ≠ 0
          rw [eR1, eR2]; exact hq2)]
      show antiMHV3 (rightLines 0 (bcfwSquare l 0 1 zs) (c • l 1 + l 2) 2)
        (rightLines 0 (bcfwSquare l 0 1 zs) (c • l 1 + l 2) 0)
        (rightLines 0 (bcfwSquare l 0 1 zs) (c • l 1 + l 2) 1) = _
      rw [eR0, eR1, eR2]
    rw [hAR, ih 1 one_ne_zero, hL0, hL1, antiMHV3_two _ _ _ hs12 hc0]
    have key := parkeTaylor_bcfw_far l lt 2 h01 h02 h12 h23 hR hs12
    subst hj2
    rw [key]
    ring
  · -- `j ≥ 3`
    have hd : decide (3 ≤ (j : ℕ)) = true := by simpa using h
    rw [hd, rightLines_zero_high j h, leftLines_zero_mhv_high j h]
    have hAR : A 3 (fun i : Fin 3 => decide (i ≠ 2)) (rightLines 0 (bcfwSquare l 0 1 zs) (c • l 1 + l 2))
        (rightLines 0 (bcfwAngle lt 0 1 zs) (-lt 2)) = antiMHV3 (l 1) (l 2) (c • l 1 + l 2) := by
      rw [hA.three_anti 2 _ _ hcR (by
          show squareBr (rightLines 0 (bcfwSquare l 0 1 zs) (c • l 1 + l 2) 1)
            (rightLines 0 (bcfwSquare l 0 1 zs) (c • l 1 + l 2) 2) ≠ 0
          rw [eR1, eR2]; exact hq2) (by
          show squareBr (rightLines 0 (bcfwSquare l 0 1 zs) (c • l 1 + l 2) 2)
            (rightLines 0 (bcfwSquare l 0 1 zs) (c • l 1 + l 2) 0) ≠ 0
          rw [eR2, eR0]; exact hq1)]
      show antiMHV3 (rightLines 0 (bcfwSquare l 0 1 zs) (c • l 1 + l 2) 0)
        (rightLines 0 (bcfwSquare l 0 1 zs) (c • l 1 + l 2) 1)
        (rightLines 0 (bcfwSquare l 0 1 zs) (c • l 1 + l 2) 2) = _
      rw [eR0, eR1, eR2]
    have hj'0 : (⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ : Fin (m + 3)) ≠ 0 := fun e => by
      have := congrArg Fin.val e; simp at this; omega
    have hLj : (lt ∘ (1 : Fin (m + 4)).succAbove) ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ = lt j := by
      simp only [Function.comp_apply]
      congr 1
      exact Fin.ext (by rw [succAbove_one_of_pos (by simp; omega)]; simp; omega)
    rw [hAR, ih _ hj'0, hL0, hLj, antiMHV3_far _ _ _ hs12 hc0]
    have key := parkeTaylor_bcfw_far l lt j h01 h02 h12 h23 hR hs12
    rw [key]
    ring

/-- The shift by `z = 0` leaves the square spinors unchanged. -/
lemma bcfwSquare_zero {n : ℕ} (l : Fin n → Fin 2 → ℂ) (i j : Fin n) : bcfwSquare l i j 0 = l := by
  funext k
  by_cases hk : k = i
  · subst hk; simp [bcfwSquare]
  · exact Function.update_of_ne hk _ _

/-- The shift by `z = 0` leaves the angle spinors unchanged. -/
lemma bcfwAngle_zero {n : ℕ} (lt : Fin n → Fin 2 → ℂ) (i j : Fin n) : bcfwAngle lt i j 0 = lt := by
  funext k
  by_cases hk : k = j
  · subst hk; simp [bcfwAngle]
  · exact Function.update_of_ne hk _ _

/-- The momentum of the first channel `{1, 2}` at the shift `z`: `p̂_1 + p_2`. -/
lemma arcMom_zero_eq {m : ℕ} (l lt : Fin (m + 4) → Fin 2 → ℂ) (z : ℂ) :
    arcMom (bcfwSquare l 0 1 z) (bcfwAngle lt 0 1 z) 0 =
      nullMom (l 1) (bcfwAngle lt 0 1 z 1) + nullMom (l 2) (lt 2) := by
  have h1 : bcfwSquare l 0 1 z 1 = l 1 := Function.update_of_ne (fin_ne_one_zero m) _ _
  have h2 : bcfwSquare l 0 1 z 2 = l 2 := Function.update_of_ne (fin_ne_two_zero m) _ _
  have h3 : bcfwAngle lt 0 1 z 2 = lt 2 := Function.update_of_ne (fin_ne_two_one m) _ _
  simp [arcMom, Finset.sum_range_succ, lineMod_one, lineMod_two, h1, h2, h3]

/-- **The first channel invariant** is `P² = ⟨12⟩[12]`. -/
lemma arcMom_zero_sq {m : ℕ} (l lt : Fin (m + 4) → Fin 2 → ℂ) :
    mdot (arcMom l lt 0) (arcMom l lt 0) = angleBr (lt 1) (lt 2) * squareBr (l 1) (l 2) := by
  have e : arcMom l lt 0 = arcMom (bcfwSquare l 0 1 0) (bcfwAngle lt 0 1 0) 0 := by
    rw [bcfwSquare_zero, bcfwAngle_zero]
  rw [e, arcMom_zero_eq, ptShift_channel l lt 0]
  simp

/-- Linearity of the null momentum: `(c|a] + |b])⟨t| = |a]⟨c t| + |b]⟨t|`. -/
lemma nullMom_smul_add (a b t : Fin 2 → ℂ) (c : ℂ) :
    nullMom (c • a + b) t = nullMom a (c • t) + nullMom b t := by
  funext μ
  fin_cases μ <;> simp [nullMom, momOf, vecMulVec_apply] <;> ring

/-- **The inductive step**: the full recursion over all channels and both internal helicities, with the
vanishing of all but the `{1, 2} | {3, …, 0}` diagram, gives the Parke-Taylor amplitude of `m + 4` gluons from
that of `m + 3` gluons. -/
lemma bcfw_full_step {A : ∀ n : ℕ, (Fin n → Bool) → (Fin n → Fin 2 → ℂ) → (Fin n → Fin 2 → ℂ) → ℂ}
    (hA : IsFullBCFWFamily A) (m : ℕ)
    (ih : ∀ (j : Fin (m + 3)) (l lt : Fin (m + 3) → Fin 2 → ℂ), j ≠ 0 → GenericAngles lt →
      Conserved l lt → BCFWGood m l lt → A (m + 3) (mhvHel j) l lt = parkeTaylor (lt 0) (lt j) lt)
    (j : Fin (m + 4)) (hj : j ≠ 0) (l lt : Fin (m + 4) → Fin 2 → ℂ) (hg : GenericAngles lt)
    (hc : Conserved l lt) (hgood : BCFWGood (m + 1) l lt) :
    A (m + 4) (mhvHel j) l lt = parkeTaylor (lt 0) (lt j) lt := by
  obtain ⟨⟨z, hPne, hpole, hinj⟩, hrest⟩ := hgood
  have ne : ∀ a b : Fin (m + 4), (a : ℕ) ≠ b → a ≠ b := fun a b h e => h (congrArg Fin.val e)
  have h02 := hg 0 2 (ne _ _ (by rw [fin_val_two]; simp))
  have hP0 := arcMom_zero_sq l lt
  have hPn0 : angleBr (lt 1) (lt 2) * squareBr (l 1) (l 2) ≠ 0 := by
    rw [← hP0]; exact hPne 0 (Nat.zero_le _)
  have hs12 : squareBr (l 1) (l 2) ≠ 0 := right_ne_zero_of_mul hPn0
  -- the pole of the first channel
  have hz0 : z 0 = angleBr (lt 1) (lt 2) / angleBr (lt 0) (lt 2) := by
    have h := hpole 0 (Nat.zero_le _)
    rw [arcMom_zero_eq, ptShift_channel l lt (z 0)] at h
    have h' := (mul_eq_zero.1 h).resolve_right hs12
    exact eq_div_of_mul_eq h02 (by linear_combination -h')
  -- the spinors of `P̂` for the first channel
  have hPk : nullMom ((angleBr (lt 0) (lt 1) / angleBr (lt 0) (lt 2)) • l 1 + l 2) (lt 2) =
      arcMom (bcfwSquare l 0 1 (angleBr (lt 1) (lt 2) / angleBr (lt 0) (lt 2)))
        (bcfwAngle lt 0 1 (angleBr (lt 1) (lt 2) / angleBr (lt 0) (lt 2))) 0 := by
    rw [arcMom_zero_eq, ptShift_onshell lt h02, nullMom_smul_add]
  -- spinors for all channels
  have hex : ∀ r : ℕ, ∃ s : (Fin 2 → ℂ) × (Fin 2 → ℂ), r ≤ m →
      nullMom s.1 s.2 = arcMom (bcfwSquare l 0 1 (z r)) (bcfwAngle lt 0 1 (z r)) r := by
    intro r
    by_cases hr : r ≤ m
    · obtain ⟨a, b, h⟩ := (mdot_self_eq_zero_iff _).1 (hpole r hr)
      refine ⟨(a, b), fun _ => ?_⟩
      show nullMom a b = _
      rw [nullMom, ← h, momOf_momBispinor]
    · exact ⟨(0, 0), fun h => absurd h hr⟩
  choose s hs using hex
  let lP : ℕ → Fin 2 → ℂ := fun r =>
    if r = 0 then (angleBr (lt 0) (lt 1) / angleBr (lt 0) (lt 2)) • l 1 + l 2 else (s r).1
  let ltP : ℕ → Fin 2 → ℂ := fun r => if r = 0 then lt 2 else (s r).2
  have hPall : ∀ r ≤ m, nullMom (lP r) (ltP r) =
      arcMom (bcfwSquare l 0 1 (z r)) (bcfwAngle lt 0 1 (z r)) r := by
    intro r hr
    by_cases h0 : r = 0
    · subst h0
      simp only [lP, ltP, ite_true, hz0]
      exact hPk
    · simp only [lP, ltP, h0, ite_false]
      exact hs r hr
  have hcons : Conserved (reduceSq l lt) (lt ∘ (1 : Fin (m + 4)).succAbove) := by
    have hc' := conserved_bcfw hc (i := 0) (j := 1) zero_ne_one
      (angleBr (lt 1) (lt 2) / angleBr (lt 0) (lt 2))
    have := conserved_leftLines (r := 0) (ℓ := m) (by omega) hc' (spin_of_nullMom_eq_arcMom hPk)
    rwa [leftLines_zero_sq, leftLines_zero_ang] at this
  have ih' : ∀ j' : Fin (m + 3), j' ≠ 0 →
      A (m + 3) (mhvHel j') (reduceSq l lt) (lt ∘ (1 : Fin (m + 4)).succAbove) =
        parkeTaylor ((lt ∘ (1 : Fin (m + 4)).succAbove) 0) ((lt ∘ (1 : Fin (m + 4)).succAbove) j')
          (lt ∘ (1 : Fin (m + 4)).succAbove) := fun j' hj' =>
    ih j' _ _ hj' (hg.comp_succAbove 1) hcons hrest
  have hrec := hA.recursion m (mhvHel j) l lt hc (by simp [mhvHel]) z ⟨hPne, hpole, hinj⟩ lP ltP hPall
  rw [hrec, Finset.sum_eq_single (0, m)]
  · rw [Finset.sum_eq_single (decide (3 ≤ (j : ℕ)))]
    · have e1 : lP 0 = (angleBr (lt 0) (lt 1) / angleBr (lt 0) (lt 2)) • l 1 + l 2 := by simp [lP]
      have e2 : ltP 0 = lt 2 := by simp [ltP]
      show chanTerm A (mhvHel j) l lt (z 0) (lP 0) (ltP 0) 0 m (decide (3 ≤ (j : ℕ))) = _
      rw [hz0, e1, e2]
      exact chanTerm_kept hA j hj hg hs12 hP0 hPk ih'
    · intro hL _ hne
      exact chanTerm_dead hA j hc hg (r := 0) (ℓ := m) (by omega) (hpole 0 (Nat.zero_le _))
        (hPall 0 (Nat.zero_le _)) hL (fun h => hne h.2)
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro p hp hne
    have hp' : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    refine Finset.sum_eq_zero fun hL _ => ?_
    refine chanTerm_dead hA j hc hg hp' (hpole p.1 (by omega)) (hPall p.1 (by omega)) hL ?_
    rintro ⟨h0, -⟩
    exact hne (Prod.ext h0 (by omega))
  · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp)) h

/-- **The Parke-Taylor formula from the full BCFW recursion** (Elvang-Huang (3.7), (2.79)–(2.80)): a family of
colour-ordered tree amplitudes with the three-point amplitudes (2.77)–(2.78), the vanishing of the amplitudes
with at most one negative helicity, and the full `[0, 1⟩` recursion over all channels and both internal
helicities (`IsFullBCFWFamily`), has the Parke-Taylor amplitude `⟨0 j⟩⁴/(⟨01⟩ ⋯ ⟨n−1 0⟩)` for the
negative-helicity gluons `0` and `j`, on momentum-conserving kinematics with nonvanishing angle brackets and
nondegenerate BCFW poles (`BCFWGood`). -/
theorem eq_parkeTaylor_of_bcfw_full
    {A : ∀ n : ℕ, (Fin n → Bool) → (Fin n → Fin 2 → ℂ) → (Fin n → Fin 2 → ℂ) → ℂ}
    (hA : IsFullBCFWFamily A) :
    ∀ (m : ℕ) (j : Fin (m + 3)) (l lt : Fin (m + 3) → Fin 2 → ℂ), j ≠ 0 → GenericAngles lt →
      Conserved l lt → BCFWGood m l lt → A (m + 3) (mhvHel j) l lt = parkeTaylor (lt 0) (lt j) lt := by
  intro m
  induction m with
  | zero =>
    intro j l lt hj hg hc _
    have hjv : (j : ℕ) = 1 ∨ (j : ℕ) = 2 := by
      have := j.isLt
      have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext (by simpa using h))
      omega
    rcases hjv with h | h
    · have hj1 : j = 1 := Fin.ext (by simp [h])
      subst hj1
      have e : mhvHel (1 : Fin 3) = fun i => decide (i = 2) := by
        funext i; fin_cases i <;> simp [mhvHel]
      show A 3 (mhvHel (1 : Fin 3)) l lt = _
      rw [e, hA.three_mhv 2 l lt hc (hg _ _ (by decide)) (hg _ _ (by decide))]
      exact parkeTaylor_three lt hg
    · have hj2 : j = 2 := Fin.ext (by simp [h])
      subst hj2
      have e : mhvHel (2 : Fin 3) = fun i => decide (i = 1) := by
        funext i; fin_cases i <;> simp [mhvHel]
      show A 3 (mhvHel (2 : Fin 3)) l lt = _
      rw [e, hA.three_mhv 1 l lt hc (hg _ _ (by decide)) (hg _ _ (by decide))]
      exact parkeTaylor_three_two lt hg
  | succ m ih => exact fun j l lt hj hg hc hgood => bcfw_full_step hA m ih j hj l lt hg hc hgood

/-- **The Parke-Taylor formula from the full BCFW recursion, for any positions `i ≠ j` of the two negative-helicity
gluons** (Elvang-Huang (2.80)): relabelling cyclically so that `i` comes first (colour-ordered amplitudes are cyclic,
Elvang-Huang p. 25, property 1), the amplitude of a full BCFW family is `⟨ij⟩⁴/(⟨12⟩ ⋯ ⟨n1⟩)`. -/
theorem eq_parkeTaylor_of_bcfw_full'
    {A : ∀ n : ℕ, (Fin n → Bool) → (Fin n → Fin 2 → ℂ) → (Fin n → Fin 2 → ℂ) → ℂ}
    (hA : IsFullBCFWFamily A) (m : ℕ) (i j : Fin (m + 3)) (l lt : Fin (m + 3) → Fin 2 → ℂ) (hij : i ≠ j)
    (hg : GenericAngles lt) (hc : Conserved l lt)
    (hb : BCFWGood m (fun k => l (k + i)) (fun k => lt (k + i))) :
    A (m + 3) (mhvHel (j - i)) (fun k => l (k + i)) (fun k => lt (k + i)) = parkeTaylor (lt i) (lt j) lt := by
  have hg' : GenericAngles (fun k => lt (k + i)) := fun a b hab => hg _ _ fun e => hab (add_right_cancel e)
  have hc' : Conserved (fun k => l (k + i)) (fun k => lt (k + i)) := fun a b =>
    (Equiv.sum_comp (Equiv.addRight i) (fun k => l k a * lt k b)).trans (hc a b)
  rw [eq_parkeTaylor_of_bcfw_full hA m (j - i) _ _ (sub_ne_zero.2 (Ne.symm hij)) hg' hc' hb, parkeTaylor,
    parkeTaylor, cycDen_add_right, zero_add, sub_add_cancel]

end Lightlike.SpinorHelicity
