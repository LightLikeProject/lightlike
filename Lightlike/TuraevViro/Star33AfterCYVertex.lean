import Lightlike.TuraevViro.CraneYetterVertexZero
import Lightlike.TuraevViro.CraneYetterNet15jZeroColour
import Lightlike.TuraevViro.ModelMap
import Lightlike.TuraevViro.QSixJGenericKL

/-!
# The Crane–Yetter vertex as the reversed 15j network, for every colouring within the level

On main the closed form `cyVertexLoc r J I` is the 15j network of the reversed colouring at `q = e^{-iπ/r}` when the ten
triads of the reversed colouring are admissible within the level (`closedVal_net15j_rev_root'`). The reversal
`m ↦ 4 - m` permutes the ten triads of the 4-simplex, so this holds when the ten triads of the colouring itself are
admissible (`cyVertexLoc_eq_closedVal_rev`). Otherwise the vertex is `0` (`cyVertexLoc_eq_zero_of_not_qAdm`), so
for every colouring within the level the vertex is the reversed network if the colouring is admissible and `0`
otherwise (`cyVertexLoc_eq_ite`), and its conjugate is the network with all crossings inverted
(`conj_cyVertexLoc_eq_ite`).

**Convention.** Crane–Kauffman–Yetter take `q = e^{iπ/r}` and `A` its principal square root, `A = e^{iπ/(2r)}`; the
crossing parameter `a = e^{-iπ/(2r)}` of `cyVertexLoc_eq_ite` is their `A⁻¹`. So `cyVertexLoc` is the mirror image of
their Fig. 23 (on the reversed colouring), and Fig. 23 at their own `A` is the conjugate (`conj_cyVertexLoc_eq_ite`).
Their per-simplex rule (p. 20) gives orientation `o = 1` the Fig. 23 network at `A` and the mirror otherwise;
`cyVertexAt` gives `o = 1` the closed form, that is the network at `A⁻¹` on the reversed colouring. So the library's
vertex of an `o`-simplex is theirs of a `(-o)`-simplex on the reversed colouring. Reversing the colouring of every
simplex is the same complex with the global vertex order reversed: on a 4-simplex that is `(04)(13)`, an even
permutation, so `o` is unchanged, the face weights are untouched and the tetrahedron weight keeps its pairs. By their
Theorem 3.2 (independence of the ordered triangulation), `craneYetter K o` is their state sum for `-o`: the conventions
differ by orientation reversal ↔ `A ↦ A⁻¹` (`q ↦ q⁻¹`). With this choice `craneYetter` reproduces their closed formula
`κ^{σ}` for the oriented `ℂP²`. (Numerically the closed form is itself unchanged by the reversal `m ↦ 4 - m`, for every
nonzero colouring at `r = 3, …, 6`.)
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {r : ℕ}

instance (r : ℕ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) : Decidable (Net15jQAdm r J I) := by
  unfold Net15jQAdm; infer_instance

lemma map_rev_124 : ({1, 2, 4} : Finset (Fin 5)).map Fin.revPerm.toEmbedding = {0, 2, 3} := by decide
lemma map_rev_014 : ({0, 1, 4} : Finset (Fin 5)).map Fin.revPerm.toEmbedding = {0, 3, 4} := by decide
lemma map_rev_234 : ({2, 3, 4} : Finset (Fin 5)).map Fin.revPerm.toEmbedding = {0, 1, 2} := by decide
lemma map_rev_024 : ({0, 2, 4} : Finset (Fin 5)).map Fin.revPerm.toEmbedding = {0, 2, 4} := by decide
lemma map_rev_012 : ({0, 1, 2} : Finset (Fin 5)).map Fin.revPerm.toEmbedding = {2, 3, 4} := by decide
lemma map_rev_123 : ({1, 2, 3} : Finset (Fin 5)).map Fin.revPerm.toEmbedding = {1, 2, 3} := by decide
lemma map_rev_134 : ({1, 3, 4} : Finset (Fin 5)).map Fin.revPerm.toEmbedding = {0, 1, 3} := by decide
lemma map_rev_034 : ({0, 3, 4} : Finset (Fin 5)).map Fin.revPerm.toEmbedding = {0, 1, 4} := by decide
lemma map_rev_023 : ({0, 2, 3} : Finset (Fin 5)).map Fin.revPerm.toEmbedding = {1, 2, 4} := by decide
lemma map_rev_013 : ({0, 1, 3} : Finset (Fin 5)).map Fin.revPerm.toEmbedding = {1, 3, 4} := by decide

/-- **The reversal permutes the ten triads**: the reversed colouring is admissible within the level iff the colouring
is. -/
theorem net15jQAdm_rev {J : Finset (Fin 5) → ℕ} {I : Fin 5 → ℕ} (h : Net15jQAdm r J I) :
    Net15jQAdm r (revJ J) (revI I) := by
  obtain ⟨q3b, q0b, q1b, q3t, q0t, q1t, q2b, q2t, q4b, q4t⟩ := h
  simp only [Net15jQAdm, revJ, revI, map_rev_124, map_rev_014, map_rev_234, map_rev_024, map_rev_012, map_rev_123,
    map_rev_134, map_rev_034, map_rev_023, map_rev_013]
  have r0 : Fin.rev (0 : Fin 5) = 4 := rfl
  have r1 : Fin.rev (1 : Fin 5) = 3 := rfl
  have r2 : Fin.rev (2 : Fin 5) = 2 := rfl
  have r3 : Fin.rev (3 : Fin 5) = 1 := rfl
  have r4 : Fin.rev (4 : Fin 5) = 0 := rfl
  rw [r0, r1, r2, r3, r4]
  unfold qAdm Lightlike.Pentagon.Tri at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

lemma net15jAdmissible_of_qAdm {J : Finset (Fin 5) → ℕ} {I : Fin 5 → ℕ} (h : Net15jQAdm r J I) :
    Net15jAdmissible J I := by
  obtain ⟨q3b, q0b, q1b, q3t, q0t, q1t, q2b, q2t, q4b, q4t⟩ := h
  unfold qAdm Lightlike.Pentagon.Tri at *
  unfold Net15jAdmissible IsTriad
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **The Crane–Yetter vertex of an admissible colouring is the reversed 15j network** at `q = e^{-iπ/r}`. -/
theorem cyVertexLoc_eq_closedVal_rev (hr : 2 ≤ r) {J : Finset (Fin 5) → ℕ} {I : Fin 5 → ℕ}
    (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2) (h : Net15jQAdm r J I) :
    cyVertexLoc r J I =
      closedVal (net15j (aHalf (-(Real.pi / r))) (revJ J) (revI I) : Module.End ℂ (ModelSpace ℂ)) := by
  obtain ⟨q3b, q0b, q1b, q3t, q0t, q1t, q2b, q2t, q4b, q4t⟩ := net15jQAdm_rev h
  exact (closedVal_net15j_rev_root' hr J I (net15jAdmissible_of_qAdm h) (fun s => hJ _) (fun m => hI _)
    q3b q0b q1b q3t q0t q1t q2b q2t q4b q4t).symm

/-- **The Crane–Yetter vertex for every colouring within the level**: the reversed 15j network if the colouring is
admissible, `0` otherwise. -/
theorem cyVertexLoc_eq_ite (hr : 2 ≤ r) {J : Finset (Fin 5) → ℕ} {I : Fin 5 → ℕ}
    (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2) :
    cyVertexLoc r J I = if Net15jQAdm r J I then
      closedVal (net15j (aHalf (-(Real.pi / r))) (revJ J) (revI I) : Module.End ℂ (ModelSpace ℂ)) else 0 := by
  split_ifs with h
  · exact cyVertexLoc_eq_closedVal_rev hr hJ hI h
  · exact cyVertexLoc_eq_zero_of_not_qAdm h

lemma normSq_aHalf (θ : ℝ) : Complex.normSq ((aHalf θ : ℂˣ) : ℂ) = 1 := by
  rw [aHalf, coe_qE, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]

/-- **The conjugate Crane–Yetter vertex** is the reversed network with all crossings inverted, `0` off the admissible
colourings. -/
theorem conj_cyVertexLoc_eq_ite (hr : 2 ≤ r) {J : Finset (Fin 5) → ℕ} {I : Fin 5 → ℕ}
    (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2) :
    (starRingEnd ℂ) (cyVertexLoc r J I) = if Net15jQAdm r J I then
      closedVal (net15j (aHalf (-(Real.pi / r)))⁻¹ (revJ J) (revI I) : Module.End ℂ (ModelSpace ℂ)) else 0 := by
  rw [cyVertexLoc_eq_ite hr hJ hI]
  split_ifs
  · exact conj_closedVal_net15j (normSq_aHalf _) _ _
  · exact map_zero _

end Lightlike.TV
