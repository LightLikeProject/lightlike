import Lightlike.TuraevViro.CraneYetterNet15jCont
import Lightlike.TuraevViro.FusionRootLimit
import Lightlike.TuraevViro.HopfLinkRoot
import Lightlike.TuraevViro.Star33Opening

/-!
# The twist chain of the 15j network at the root of unity

The five moves `net15j_eq_twist`, `net15j₁_eq_twist`, `net15j₂_eq_net15j₃`, `net15j₃_eq_twist`, `net15j₄_eq_twist`
compose to `net15j = τ • net15j₅` (`net15j_eq_twist_net15j₅`), with the twist phase
`τ = λ(123, 134; I 0) · λ(013, 034; I 2) · λ(023, 034; I 1)⁻¹ · λ(012, 023; I 4)` (`net15jTwist`, `λ = twistEig`).
The moves need the quantum integers generic up to the sums of the crossed pairs, more than the level allows at a root of
unity. The identity passes to a root angle `θ₀` by continuity: both networks have continuous entries in `θ` at the
crossing parameter `a = aHalf θ` (`entryCont_net15j`, `entryCont_net15j₅`), the phase is continuous and nonzero, and
the generic angles fill a punctured neighbourhood of `θ₀` (`closedVal_net15j_root_twist`).
-/

open Filter Topology Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

/-- **The twist phase of the 15j network**: the product of the twist eigenvalues of the moves from `net15j` to
`net15j₅`, `λ(123, 134; I 0) · λ(013, 034; I 2) · λ(023, 034; I 1)⁻¹ · λ(012, 023; I 4)`. -/
noncomputable def net15jTwist (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) : k :=
  twistEig a (J {1, 2, 3}) (J {1, 3, 4}) ((J {1, 2, 3} + J {1, 3, 4} - I 0) / 2) *
    twistEig a (J {0, 1, 3}) (J {0, 3, 4}) ((J {0, 1, 3} + J {0, 3, 4} - I 2) / 2) *
    (twistEig a (J {0, 2, 3}) (J {0, 3, 4}) ((J {0, 3, 4} + J {0, 2, 3} - I 1) / 2))⁻¹ *
    twistEig a (J {0, 1, 2}) (J {0, 2, 3}) ((J {0, 1, 2} + J {0, 2, 3} - I 4) / 2)

/-- **The twist chain**: for generic `q = a²`, the 15j network is its twist phase times `net15j₅`. -/
theorem net15j_eq_twist_net15j₅ (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (h1t : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1))
    (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (h4t : IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4))
    {N : ℕ} (hd : ∀ j, j < N → chebD (loopVal (a ^ 2)) j ≠ 0) (hN : ∀ s, 2 * J s + 2 ≤ N) :
    (net15j a J I : Module.End k (ModelSpace k)) = net15jTwist a J I • net15j₅ a J I := by
  have e0 := hN {1, 2, 3}; have e1 := hN {1, 3, 4}; have e2 := hN {0, 1, 3}; have e3 := hN {0, 3, 4}
  have e4 := hN {0, 2, 3}; have e5 := hN {0, 1, 2}
  obtain ⟨t1, t2, t3, t4⟩ := h0t
  rw [net15j_eq_twist a J I (by omega) (by omega) hd (by omega),
    net15j₁_eq_twist a J I h2b h2t h4b hd (by omega), net15j₂_eq_net15j₃ a J I h2t h4t,
    net15j₃_eq_twist a J I h2b h2t h4b h4t h1t hd (by omega), net15j₄_eq_twist a J I h2b h4b h4t h1t hd (by omega)]
  simp only [smul_smul, net15jTwist, mul_assoc]

variable (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) {N : ℕ} (θ₀ : ℝ)

/-- The windows of the 15j network, on plain colours with the arms `g` of the ten vertices given. -/
theorem entryCont_net15j_word {A B C D E F G H i j I0 I1 I2 I3 I4 g5 g6 g7 g8 g13 g14 g15 g16 g17 g18 : ℕ}
    (e5 : 2 * g5 + I4 = A + G) (l5 : g5 ≤ A) (m5 : g5 ≤ G) (e6 : 2 * g6 + I2 = B + D) (l6 : g6 ≤ B) (m6 : g6 ≤ D)
    (e7 : 2 * g7 + I4 = B + E) (l7 : g7 ≤ B) (m7 : g7 ≤ E) (e8 : 2 * g8 + I2 = C + F) (l8 : g8 ≤ C) (m8 : g8 ≤ F)
    (e13 : 2 * g13 + I1 = D + G) (l13 : g13 ≤ D) (m13 : g13 ≤ G)
    (e14 : 2 * g14 + I0 = E + F) (l14 : g14 ≤ E) (m14 : g14 ≤ F)
    (e15 : 2 * g15 + I3 = H + A) (l15 : g15 ≤ H) (m15 : g15 ≤ A)
    (e16 : 2 * g16 + I1 = j + H) (l16 : g16 ≤ j) (m16 : g16 ≤ H)
    (e17 : 2 * g17 + I0 = i + j) (l17 : g17 ≤ i) (m17 : g17 ≤ j)
    (e18 : 2 * g18 + I3 = i + C) (l18 : g18 ≤ i) (m18 : g18 ≤ C)
    (hd : ∀ t, t < N → chebD (loopVal (qE θ₀)) t ≠ 0)
    (hA : A ≤ N) (hB : B ≤ N) (hC : C ≤ N) (hD : D ≤ N) (hE : E ≤ N) (hF : F ≤ N) (hG : G ≤ N) (hH : H ≤ N)
    (hi : i ≤ N) (hj : j ≤ N) (hI0 : I0 ≤ N) (hI1 : I1 ≤ N) (hI2 : I2 ≤ N) (hI3 : I3 ≤ N) (hI4 : I4 ≤ N) :
    EntryCont 0 0 (fun θ => (nestCap (qE θ) 0 A * nestCap (qE θ) (2 * A) G * nestCap (qE θ) A B *
      nestCap (qE θ) (A + B) D * sh (A + 2 * B + 2 * D) (Vop (qE θ) A G g5) * sh A (Vop (qE θ) B D g6) *
      sh (A + I2 + D + B) (Wop (qE θ) B E g7) * sh A (Wop (qE θ) C F g8) * nestCup (qE θ) (A + C + F + D) B *
      bandCross (aHalf θ) (A + C + F) E D * bandCross (aHalf θ) (A + C) E F * nestCap (qE θ) 0 H *
      sh (2 * H + A + C + E + F) (Vop (qE θ) D G g13) * sh (2 * H + A + C) (Vop (qE θ) E F g14) *
      sh H (Vop (qE θ) H A g15) * sh (H + I3 + C + I0) (Wop (qE θ) j H g16) *
      sh (H + I3 + C) (Wop (qE θ) i j g17) * sh H (Wop (qE θ) i C g18) * nestCup (qE θ) (H + i) C *
      nestCup (qE θ) (H + 2 * i) j * nestCup (qE θ) H i * nestCup (qE θ) 0 H : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  have f22 := (entryCont_nestCup (c := 0) (l := 0) le_rfl θ₀ H).cast_counts (n' := 0) (m' := 2 * H) rfl (by omega)
  have f21 := entryCont_nestCup (c := 2 * H) (l := H) (by omega) θ₀ i
  have f20 := entryCont_nestCup (c := 2 * H + 2 * i) (l := H + 2 * i) (by omega) θ₀ j
  have f19 := entryCont_nestCup (c := 2 * H + 2 * i + 2 * j) (l := H + i) (by omega) θ₀ C
  have f18 := (entryCont_sh_Wop (p := H) (x := i) (y := C) (f := g18) (m := 2 * H + i + 2 * j + C + I3)
    θ₀ l18 m18 (by omega) hi hC (by omega) hd).cast_counts
    (n' := 2 * H + 2 * i + 2 * j + 2 * C) (m' := 2 * H + i + 2 * j + C + I3) (by omega) rfl
  have f17 := (entryCont_sh_Wop (p := H + I3 + C) (x := i) (y := j) (f := g17)
    (m := 2 * H + j + C + I3 + I0) θ₀ l17 m17 (by omega) hi hj (by omega) hd).cast_counts
    (n' := 2 * H + i + 2 * j + C + I3) (m' := 2 * H + j + C + I3 + I0) (by omega) rfl
  have f16 := (entryCont_sh_Wop (p := H + I3 + C + I0) (x := j) (y := H) (f := g16)
    (m := H + C + I3 + I0 + I1) θ₀ l16 m16 (by omega) hj hH (by omega) hd).cast_counts
    (n' := 2 * H + j + C + I3 + I0) (m' := H + C + I3 + I0 + I1) (by omega) rfl
  have f15 := (entryCont_sh_Vop (p := H) (x := H) (y := A) (f := g15) (m := H + C + I3 + I0 + I1)
    θ₀ l15 m15 (by omega) hH hA (by omega) hd).cast_counts
    (n' := H + C + I3 + I0 + I1) (m' := 2 * H + A + C + I0 + I1) rfl (by omega)
  have f14 := (entryCont_sh_Vop (p := 2 * H + A + C) (x := E) (y := F) (f := g14)
    (m := 2 * H + A + C + I0 + I1) θ₀ l14 m14 (by omega) hE hF (by omega) hd).cast_counts
    (n' := 2 * H + A + C + I0 + I1) (m' := 2 * H + A + C + E + F + I1) rfl (by omega)
  have f13 := (entryCont_sh_Vop (p := 2 * H + A + C + E + F) (x := D) (y := G) (f := g13)
    (m := 2 * H + A + C + E + F + I1) θ₀ l13 m13 (by omega) hD hG (by omega) hd).cast_counts
    (n' := 2 * H + A + C + E + F + I1) (m' := 2 * H + A + C + E + F + D + G) rfl (by omega)
  have f12 := (entryCont_nestCap' (l := 0) (m := A + C + E + F + D + G) (by omega) θ₀ H).cast_counts
    (n' := 2 * H + A + C + E + F + D + G) (m' := A + C + E + F + D + G) (by omega) rfl
  have f11 := entryCont_bundleX (N := A + C + E + F + D + G) θ₀ (A + C) E F (by omega)
  have f10 := entryCont_bundleX (N := A + C + E + F + D + G) θ₀ (A + C + F) E D (by omega)
  have f9 := entryCont_nestCup (c := A + C + E + F + D + G) (l := A + C + F + D) (by omega) θ₀ B
  have f8 := (entryCont_sh_Wop (p := A) (x := C) (y := F) (f := g8) (m := A + I2 + E + D + G + 2 * B)
    θ₀ l8 m8 (by omega) hC hF (by omega) hd).cast_counts
    (n' := A + C + E + F + D + G + 2 * B) (m' := A + I2 + E + D + G + 2 * B) (by omega) rfl
  have f7 := (entryCont_sh_Wop (p := A + I2 + D + B) (x := B) (y := E) (f := g7)
    (m := A + I2 + D + G + B + I4) θ₀ l7 m7 (by omega) hB hE (by omega) hd).cast_counts
    (n' := A + I2 + E + D + G + 2 * B) (m' := A + I2 + D + G + B + I4) (by omega) rfl
  have f6 := (entryCont_sh_Vop (p := A) (x := B) (y := D) (f := g6) (m := A + I2 + D + G + B + I4)
    θ₀ l6 m6 (by omega) hB hD (by omega) hd).cast_counts
    (n' := A + I2 + D + G + B + I4) (m' := A + 2 * D + G + 2 * B + I4) rfl (by omega)
  have f5 := (entryCont_sh_Vop (p := A + 2 * B + 2 * D) (x := A) (y := G) (f := g5)
    (m := A + 2 * D + G + 2 * B + I4) θ₀ l5 m5 (by omega) hA hG (by omega) hd).cast_counts
    (n' := A + 2 * D + G + 2 * B + I4) (m' := 2 * A + 2 * D + 2 * G + 2 * B) rfl (by omega)
  have f4 := (entryCont_nestCap' (l := A + B) (m := 2 * A + 2 * G + 2 * B) (by omega) θ₀ D).cast_counts
    (n' := 2 * A + 2 * D + 2 * G + 2 * B) (m' := 2 * A + 2 * G + 2 * B) (by omega) rfl
  have f3 := (entryCont_nestCap' (l := A) (m := 2 * A + 2 * G) (by omega) θ₀ B).cast_counts
    (n' := 2 * A + 2 * G + 2 * B) (m' := 2 * A + 2 * G) (by omega) rfl
  have f2 := (entryCont_nestCap' (l := 2 * A) (m := 2 * A) le_rfl θ₀ G).cast_counts
    (n' := 2 * A + 2 * G) (m' := 2 * A) (by omega) rfl
  have f1 := (entryCont_nestCap' (l := 0) (m := 0) le_rfl θ₀ A).cast_counts (n' := 2 * A) (m' := 0) (by omega) rfl
  exact ((((((((((((((((((((f1.mul f2).mul f3).mul f4).mul f5).mul f6).mul f7).mul f8).mul f9).mul f10).mul
    f11).mul f12).mul f13).mul f14).mul f15).mul f16).mul f17).mul f18).mul f19).mul f20).mul f21).mul f22

/-- **The 15j network has continuous entries** in the angle, at `a = aHalf θ`, on the empty window. -/
theorem entryCont_net15j (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0)
    (hJ : ∀ s, J s ≤ N) (hI : ∀ m, I m ≤ N)
    (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (h1t : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1))
    (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (h4t : IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4)) :
    EntryCont 0 0 (fun θ => (net15j (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  obtain ⟨e5, l5, m5⟩ := h4t.arms; obtain ⟨e6, l6, m6⟩ := h2t.arms; obtain ⟨e7, l7, m7⟩ := h4b.arms
  obtain ⟨e8, l8, m8⟩ := h2b.arms; obtain ⟨e13, l13, m13⟩ := (IsTriad.arms (x := J {0, 3, 4}) (y := J {0, 2, 3})
    (c := I 1) h1t)
  obtain ⟨e14, l14, m14⟩ := h0t.arms; obtain ⟨e15, l15, m15⟩ := h3t.arms; obtain ⟨e16, l16, m16⟩ := h1b.arms
  obtain ⟨e17, l17, m17⟩ := h0b.arms; obtain ⟨e18, l18, m18⟩ := h3b.arms
  refine (entryCont_net15j_word (θ₀ := θ₀) e5 l5 m5 e6 l6 m6 e7 l7 m7 e8 l8 m8 e13 l13 m13 e14 l14 m14 e15 l15 m15
    e16 l16 m16 e17 l17 m17 e18 l18 m18 hd (hJ _) (hJ _) (hJ _) (hJ _) (hJ _) (hJ _) (hJ _) (hJ _) (hJ _) (hJ _)
    (hI _) (hI _) (hI _) (hI _) (hI _)).congr fun θ => ?_
  simp only [net15j, aHalf_sq]

/-- **`net15j₅` has continuous entries** in the angle, at `a = aHalf θ`, on the empty window. -/
theorem entryCont_net15j₅ (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0)
    (hJ : ∀ s, J s ≤ N) (hI : ∀ m, I m ≤ N)
    (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (h1t : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1))
    (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (h4t : IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4)) :
    EntryCont 0 0 (fun θ => (net15j₅ (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  have hT := entryCont_net15j₅Top J I θ₀ 0 hd hJ hI h1t h2t h4t
  have hB := entryCont_net15j₅Bot J I θ₀ 0 hd hJ hI h3b h0b h1b h3t h0t h2b h4b
  exact ((hT.mul hB).cast_counts rfl rfl).congr fun θ => (net15j₅_eq_top_mul_bot (aHalf θ) J I).symm

/-- The twist eigenvalue is continuous in the angle at `a = aHalf θ`. -/
theorem continuous_twistEig_aHalf (m b i : ℕ) : Continuous (fun θ : ℝ => twistEig (aHalf θ) m b i) := by
  unfold twistEig
  exact ((continuous_coe_aHalf_inv.pow _).neg.pow _).mul
    (((continuous_coe_aHalf.pow _).mul (continuous_coe_aHalf_inv.pow _)).pow _)

/-- The twist phase is continuous in the angle at `a = aHalf θ`. -/
theorem continuous_net15jTwist_aHalf : Continuous (fun θ : ℝ => net15jTwist (aHalf θ) J I) := by
  unfold net15jTwist
  refine (((continuous_twistEig_aHalf _ _ _).mul (continuous_twistEig_aHalf _ _ _)).mul
    ((continuous_twistEig_aHalf _ _ _).inv₀ fun θ => twistEig_ne_zero _ _ _ _)).mul (continuous_twistEig_aHalf _ _ _)

/-- **The twist chain at a root of unity**: at a root angle `θ₀` and `a = aHalf θ₀`, the closed value of the 15j
network is its twist phase times the closed value of `net15j₅`, for every colouring within the level. -/
theorem closedVal_net15j_root_twist {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r)
    (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
    (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (h1t : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1))
    (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (h4t : IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4)) :
    closedVal (net15j (aHalf θ₀) J I : Module.End ℂ (ModelSpace ℂ)) =
      net15jTwist (aHalf θ₀) J I * closedVal (net15j₅ (aHalf θ₀) J I : Module.End ℂ (ModelSpace ℂ)) := by
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hJ' : ∀ s, J s ≤ r - 1 := fun s => (hJ s).trans (by omega)
  have hI' : ∀ m, I m ≤ r - 1 := fun m => (hI m).trans (by omega)
  have hL := (entryCont_net15j J I θ₀ hd hJ' hI' h3b h0b h1b h3t h0t h1t h2b h2t h4b h4t).continuousAt_closedVal
  have hR := ((continuous_net15jTwist_aHalf J I).continuousAt (x := θ₀)).mul
    (entryCont_net15j₅ J I θ₀ hd hJ' hI' h3b h0b h1b h3t h0t h1t h2b h2t h4b h4t).continuousAt_closedVal
  have hgen : ∀ᶠ θ in 𝓝[≠] θ₀, closedVal (net15j (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ)) =
      net15jTwist (aHalf θ) J I * closedVal (net15j₅ (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ)) := by
    filter_upwards [eventually_generic θ₀ (2 * (r - 2) + 2)] with θ hG
    rw [net15j_eq_twist_net15j₅ (aHalf θ) J I h0t h1t h2b h2t h4b h4t (N := 2 * (r - 2) + 2)
      (fun j hj => by rw [aHalf_sq]; exact hG.1 j (by omega)) (fun s => by have := hJ s; omega), closedVal_smul]
  exact tendsto_nhds_unique (hL.tendsto.mono_left nhdsWithin_le_nhds)
    ((hR.tendsto.mono_left nhdsWithin_le_nhds).congr' (hgen.mono fun _ h => h.symm))

end Lightlike.TV
