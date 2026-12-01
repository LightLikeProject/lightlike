import Lightlike.TuraevViro.OutOfLevelCut
import Lightlike.TuraevViro.CraneYetterNet15jRoot
import Lightlike.TuraevViro.CraneYetterNet15jPeelFifth
import Lightlike.TuraevViro.CraneYetterArcWord
import Lightlike.TuraevViro.Star33GlueRoot

/-!
# The channels of the 15j network out of the level of a rung vanish at the root of unity

The opened 15j network is the closure `Open₅` after the five rungs, `Open = Open₅ R₄ R₃ R₂ R₁ R₀`
(`net15j₅Open_peel₀` … `net15j₅Open₄_peel₄`). Between the rungs `R_t` and `R_{t+1}` the network crosses the two
rails `(a_{t+1}, b_{t+1})`, `a = (012, I3, 014, I2, 034, I1)`, `b = (I1, 234, I0, 123, I4, 012)`. At
`q = e^{±iπ/r}`, if the channel `x` of `(012, I1)` is within the level but `(a_{t+1}, b_{t+1}, x)` is not for some
`t < 4`, the summand of `x` in `closedVal_net15j₅_root` vanishes (`closedVal_net15j₅_root_term_eq_zero`).

The peel identities ask for nonzero quantum integers beyond the level, so they are taken to the root through the
continuity of the two closed values (`closedVal_net15j₅Open_root_eq_peeled`); then the cut between `R_t` and
`R_{t+1}` is closed off by `closedVal_word_cut_out_of_level_root`.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- The rung `sh p (W(y, z; g)) · V(p, y; f)` is a word from `(p + y - 2f) + z` to `p + (y + z - 2g)` strands. -/
theorem isTLWord_rungA (q : kˣ) {p y z g f : ℕ} (hfp : f ≤ p) (hfy : f ≤ y) (hgy : g ≤ y) (hgz : g ≤ z) :
    IsTLWord q (p + y - 2 * f + z) (p + (y + z - 2 * g)) (sh p (Wop q y z g) * Vop q p y f) := by
  have hV := isTLWord_sh_Vop q (p := 0) (x := p) (y := y) (f := f) (m := p + y - 2 * f + z) hfp hfy (by omega)
  rw [sh_zero_left] at hV
  have hW := isTLWord_sh_Wop q (p := p) (x := y) (y := z) (f := g) (m := p + (y + z - 2 * g)) hgy hgz (by omega)
  exact (hW.cast_counts (by omega) rfl).mul hV

/-- The rung `W(u, v; g) · sh u (V(v, z; f))` is a word from `u + (v + z - 2f)` to `(u + v - 2g) + z` strands. -/
theorem isTLWord_rungB (q : kˣ) {u v z g f : ℕ} (hgu : g ≤ u) (hgv : g ≤ v) (hfv : f ≤ v) (hfz : f ≤ z) :
    IsTLWord q (u + (v + z - 2 * f)) (u + v - 2 * g + z) (Wop q u v g * sh u (Vop q v z f)) := by
  have hV := isTLWord_sh_Vop q (p := u) (x := v) (y := z) (f := f) (m := u + (v + z - 2 * f)) hfv hfz (by omega)
  have hW := isTLWord_sh_Wop q (p := 0) (x := u) (y := v) (f := g) (m := u + v - 2 * g + z) hgu hgv (by omega)
  rw [sh_zero_left] at hW
  exact (hW.cast_counts (by omega) rfl).mul hV

end Lightlike.TemperleyLieb

namespace Lightlike.TV

/-- The rung of shape `sh p W · V` has continuous entries on every window. -/
theorem entryCont_rungA {N p y z g f : ℕ} (θ₀ : ℝ) (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0)
    (hfp : f ≤ p) (hfy : f ≤ y) (hgy : g ≤ y) (hgz : g ≤ z) (hp : p ≤ N) (hy : y ≤ N) (hz : z ≤ N)
    (he : p + y - 2 * f ≤ N) (he' : y + z - 2 * g ≤ N) (w : ℕ) :
    EntryCont (p + y - 2 * f + z + w) (p + (y + z - 2 * g) + w)
      (fun θ => (sh p (Wop (qE θ) y z g) * Vop (qE θ) p y f : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  have hV := entryCont_sh_Vop (p := 0) (x := p) (y := y) (f := f) (m := p + y - 2 * f + z + w) θ₀ hfp hfy
    (by omega) hp hy he hd
  have hW := entryCont_sh_Wop (p := p) (x := y) (y := z) (f := g) (m := p + (y + z - 2 * g) + w) θ₀ hgy hgz
    (by omega) hy hz he' hd
  refine ((hW.cast_counts (by omega) rfl).mul hV).congr fun θ => ?_
  rw [sh_zero_left]

/-- The rung of shape `W · sh u V` has continuous entries on every window. -/
theorem entryCont_rungB {N u v z g f : ℕ} (θ₀ : ℝ) (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0)
    (hgu : g ≤ u) (hgv : g ≤ v) (hfv : f ≤ v) (hfz : f ≤ z) (hu : u ≤ N) (hv : v ≤ N) (hz : z ≤ N)
    (he : v + z - 2 * f ≤ N) (he' : u + v - 2 * g ≤ N) (w : ℕ) :
    EntryCont (u + (v + z - 2 * f) + w) (u + v - 2 * g + z + w)
      (fun θ => (Wop (qE θ) u v g * sh u (Vop (qE θ) v z f) : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  have hV := entryCont_sh_Vop (p := u) (x := v) (y := z) (f := f) (m := u + (v + z - 2 * f) + w) θ₀ hfv hfz
    (by omega) hv hz he hd
  have hW := entryCont_sh_Wop (p := 0) (x := u) (y := v) (f := g) (m := u + v - 2 * g + z + w) θ₀ hgu hgv
    (by omega) hu hv he' hd
  refine ((hW.cast_counts (by omega) rfl).mul hV).congr fun θ => ?_
  rw [sh_zero_left]

section rungs

variable {k : Type*} [Field k] (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

theorem isTLWord_net15jRung₀ (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) :
    IsTLWord (a ^ 2) (J {0, 1, 2} + I 1) (I 3 + J {2, 3, 4}) (net15jRung₀ a J I : Module.End k (ModelSpace k)) := by
  obtain ⟨t1, t2, t3, t4⟩ := h3t; obtain ⟨u1, u2, u3, u4⟩ := h1b
  exact (isTLWord_rungA (a ^ 2) (by omega) (by omega) (by omega) (by omega)).cast_counts (by omega) (by omega)

theorem isTLWord_net15jRung₁ (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3))
    (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0)) :
    IsTLWord (a ^ 2) (I 3 + J {2, 3, 4}) (J {0, 1, 4} + I 0) (net15jRung₁ a J I : Module.End k (ModelSpace k)) := by
  obtain ⟨t1, t2, t3, t4⟩ := h3b; obtain ⟨u1, u2, u3, u4⟩ := h0b
  exact (isTLWord_rungA (a ^ 2) (by omega) (by omega) (by omega) (by omega)).cast_counts (by omega) (by omega)

theorem isTLWord_net15jRung₂ (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0))
    (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) :
    IsTLWord (a ^ 2) (J {0, 1, 4} + I 0) (I 2 + J {1, 2, 3}) (net15jRung₂ a J I : Module.End k (ModelSpace k)) := by
  obtain ⟨t1, t2, t3, t4⟩ := h0t; obtain ⟨u1, u2, u3, u4⟩ := h2b
  exact (isTLWord_rungB (a ^ 2) (by omega) (by omega) (by omega) (by omega)).cast_counts (by omega) (by omega)

theorem isTLWord_net15jRung₃ (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) :
    IsTLWord (a ^ 2) (I 2 + J {1, 2, 3}) (J {0, 3, 4} + I 4) (net15jRung₃ a J I : Module.End k (ModelSpace k)) := by
  obtain ⟨t1, t2, t3, t4⟩ := h2t; obtain ⟨u1, u2, u3, u4⟩ := h4b
  exact (isTLWord_rungA (a ^ 2) (by omega) (by omega) (by omega) (by omega)).cast_counts (by omega) (by omega)

theorem isTLWord_net15jRung₄ (h4t : IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4))
    (h1t : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1)) :
    IsTLWord (a ^ 2) (J {0, 3, 4} + I 4) (I 1 + J {0, 1, 2}) (net15jRung₄ a J I : Module.End k (ModelSpace k)) := by
  obtain ⟨t1, t2, t3, t4⟩ := h4t; obtain ⟨u1, u2, u3, u4⟩ := h1t
  exact (isTLWord_rungB (a ^ 2) (by omega) (by omega) (by omega) (by omega)).cast_counts (by omega) (by omega)

/-- The closure after the five rungs is a word from `I 1 + 012` to `012 + I 1` strands. -/
theorem isTLWord_net15j₅Open₅ :
    IsTLWord (a ^ 2) (I 1 + J {0, 1, 2}) (J {0, 1, 2} + I 1) (net15j₅Open₅ a J I : Module.End k (ModelSpace k)) := by
  set A := J {0, 1, 2}; set B := I 1
  have c1 := isTLWord_nestCup (k := k) (a ^ 2) (l := B + A) (m := B + A) le_rfl (A + B)
  have c2 := isTLWord_nestCup (k := k) (a ^ 2) (l := 0) (m := B + A + 2 * (A + B)) (by omega) A
  have x := isTLWord_bundleX (k := k) a (s := A + B) (m' := A) (n' := B) (m := 4 * A + 3 * B) (by omega)
  have p1 := isTLWord_nestCap (k := k) (a ^ 2) (l := A) (m := 4 * A + B) (by omega) B
  have p2 := isTLWord_nestCap (k := k) (a ^ 2) (l := 0) (m := 2 * A + B) (by omega) A
  have inner := ((p2.mul (p1.cast_counts (m' := 2 * A + B + 2 * A) rfl (by omega))).mul
    (x.cast_counts (n' := 4 * A + B + 2 * B) (m' := 4 * A + B + 2 * B) (by omega) (by omega))).sh A
  have p3 := isTLWord_nestCap (k := k) (a ^ 2) (l := 0) (m := A + B) (by omega) A
  unfold net15j₅Open₅ bandCross
  exact ((p3.mul (inner.cast_counts (n' := B + A + 2 * (A + B) + 2 * A) (m' := A + B + 2 * A) (by omega)
    (by omega))).mul c2).mul c1

/-- The opened 15j network after its five peels: the closure and the five rungs. -/
noncomputable def net15j₅Peeled : Module.End k (ModelSpace k) :=
  net15j₅Open₅ a J I * net15jRung₄ a J I * net15jRung₃ a J I * net15jRung₂ a J I * net15jRung₁ a J I *
    net15jRung₀ a J I

/-- **The five peels**: `Open = Open₅ R₄ R₃ R₂ R₁ R₀` where the quantum integers below `N` are nonzero. -/
theorem net15j₅Open_eq_peeled
    (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
    (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (h1t : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1))
    (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (h4t : IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4))
    {N : ℕ} (hd : ∀ t, t < N → chebD (loopVal (a ^ 2)) t ≠ 0) (hN1 : J {0, 2, 4} + I 3 ≤ N)
    (hN2 : J {2, 3, 4} + J {0, 2, 4} ≤ N) (hN3 : J {1, 2, 4} + J {0, 1, 4} ≤ N) (hN4 : J {0, 2, 3} + I 1 ≤ N) :
    (net15j₅Open a J I : Module.End k (ModelSpace k)) = net15j₅Peeled a J I := by
  rw [net15j₅Open_peel₀ a J I h3b h0b h1b h3t h0t h2b h4b hd hN1 hN2,
    net15j₅Open₁_peel₁ a J I h3b h0b h0t h2b h4b hd hN3, net15j₅Open₂_peel₂ a J I h0t h2b h4b,
    net15j₅Open₃_peel₃ a J I h4b h2t, net15j₅Open₄_peel₄ a J I h1t h4t hd hN4]
  rfl

end rungs

section cont

variable (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) (θ₀ : ℝ) {N : ℕ}

theorem entryCont_net15jRung₀ (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) (hJ : ∀ s, J s ≤ N)
    (hI : ∀ m, I m ≤ N) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
    (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (w : ℕ) :
    EntryCont (J {0, 1, 2} + I 1 + w) (I 3 + J {2, 3, 4} + w)
      (fun θ => (net15jRung₀ (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  obtain ⟨t1, t2, t3, t4⟩ := h3t; obtain ⟨u1, u2, u3, u4⟩ := h1b
  have := hJ {0, 2, 4}; have := hJ {0, 1, 2}; have := hJ {2, 3, 4}; have := hI 1; have := hI 3
  refine ((entryCont_rungA θ₀ hd (p := I 3) (y := J {0, 2, 4}) (z := I 1)
    (f := (I 3 + J {0, 2, 4} - J {0, 1, 2}) / 2) (g := (J {0, 2, 4} + I 1 - J {2, 3, 4}) / 2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w).cast_counts
    (by omega) (by omega)).congr fun θ => ?_
  simp only [net15jRung₀, aHalf_sq]

theorem entryCont_net15jRung₁ (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) (hJ : ∀ s, J s ≤ N)
    (hI : ∀ m, I m ≤ N) (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3))
    (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0)) (w : ℕ) :
    EntryCont (I 3 + J {2, 3, 4} + w) (J {0, 1, 4} + I 0 + w)
      (fun θ => (net15jRung₁ (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  obtain ⟨t1, t2, t3, t4⟩ := h3b; obtain ⟨u1, u2, u3, u4⟩ := h0b
  have := hJ {0, 1, 4}; have := hJ {1, 2, 4}; have := hJ {2, 3, 4}; have := hI 0; have := hI 3
  refine ((entryCont_rungA θ₀ hd (p := J {0, 1, 4}) (y := J {1, 2, 4}) (z := J {2, 3, 4})
    (f := (J {1, 2, 4} + J {0, 1, 4} - I 3) / 2) (g := (J {1, 2, 4} + J {2, 3, 4} - I 0) / 2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w).cast_counts
    (by omega) (by omega)).congr fun θ => ?_
  simp only [net15jRung₁, aHalf_sq]

theorem entryCont_net15jRung₂ (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) (hJ : ∀ s, J s ≤ N)
    (hI : ∀ m, I m ≤ N) (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0))
    (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (w : ℕ) :
    EntryCont (J {0, 1, 4} + I 0 + w) (I 2 + J {1, 2, 3} + w)
      (fun θ => (net15jRung₂ (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  obtain ⟨t1, t2, t3, t4⟩ := h0t; obtain ⟨u1, u2, u3, u4⟩ := h2b
  have := hJ {0, 1, 4}; have := hJ {1, 3, 4}; have := hJ {1, 2, 3}; have := hI 0; have := hI 2
  refine ((entryCont_rungB θ₀ hd (u := J {0, 1, 4}) (v := J {1, 3, 4}) (z := J {1, 2, 3})
    (g := (J {0, 1, 4} + J {1, 3, 4} - I 2) / 2) (f := (J {1, 2, 3} + J {1, 3, 4} - I 0) / 2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w).cast_counts
    (by omega) (by omega)).congr fun θ => ?_
  simp only [net15jRung₂, aHalf_sq]

theorem entryCont_net15jRung₃ (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) (hJ : ∀ s, J s ≤ N)
    (hI : ∀ m, I m ≤ N) (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
    (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (w : ℕ) :
    EntryCont (I 2 + J {1, 2, 3} + w) (J {0, 3, 4} + I 4 + w)
      (fun θ => (net15jRung₃ (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  obtain ⟨t1, t2, t3, t4⟩ := h2t; obtain ⟨u1, u2, u3, u4⟩ := h4b
  have := hJ {0, 1, 3}; have := hJ {0, 3, 4}; have := hJ {1, 2, 3}; have := hI 2; have := hI 4
  refine ((entryCont_rungA θ₀ hd (p := J {0, 3, 4}) (y := J {0, 1, 3}) (z := J {1, 2, 3})
    (f := (J {0, 1, 3} + J {0, 3, 4} - I 2) / 2) (g := (J {0, 1, 3} + J {1, 2, 3} - I 4) / 2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w).cast_counts
    (by omega) (by omega)).congr fun θ => ?_
  simp only [net15jRung₃, aHalf_sq]

theorem entryCont_net15jRung₄ (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) (hJ : ∀ s, J s ≤ N)
    (hI : ∀ m, I m ≤ N) (h4t : IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4))
    (h1t : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1)) (w : ℕ) :
    EntryCont (J {0, 3, 4} + I 4 + w) (I 1 + J {0, 1, 2} + w)
      (fun θ => (net15jRung₄ (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  obtain ⟨t1, t2, t3, t4⟩ := h4t; obtain ⟨u1, u2, u3, u4⟩ := h1t
  have := hJ {0, 3, 4}; have := hJ {0, 2, 3}; have := hJ {0, 1, 2}; have := hI 1; have := hI 4
  refine ((entryCont_rungB θ₀ hd (u := J {0, 3, 4}) (v := J {0, 2, 3}) (z := J {0, 1, 2})
    (g := (J {0, 3, 4} + J {0, 2, 3} - I 1) / 2) (f := (J {0, 1, 2} + J {0, 2, 3} - I 4) / 2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w).cast_counts
    (by omega) (by omega)).congr fun θ => ?_
  simp only [net15jRung₄, aHalf_sq]

/-- The closure after the five rungs has continuous entries on every window. -/
theorem entryCont_net15j₅Open₅ (w : ℕ) :
    EntryCont (I 1 + J {0, 1, 2} + w) (J {0, 1, 2} + I 1 + w)
      (fun θ => (net15j₅Open₅ (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  set A := J {0, 1, 2}; set B := I 1
  have c1 := entryCont_nestCup (l := B + A) (c := B + A + w) (by omega) θ₀ (A + B)
  have c2 := entryCont_nestCup (l := 0) (c := B + A + w + 2 * (A + B)) (by omega) θ₀ A
  have x := entryCont_bundleX (N := 4 * A + 3 * B + w) θ₀ (A + B) A B (by omega)
  have p1 := entryCont_nestCap' (l := A) (m := 4 * A + B + w) (by omega) θ₀ B
  have p2 := entryCont_nestCap' (l := 0) (m := 2 * A + B + w) (by omega) θ₀ A
  have inner := ((p2.mul (p1.cast_counts (m' := 2 * A + B + w + 2 * A) rfl (by omega))).mul
    (x.cast_counts (n' := 4 * A + B + w + 2 * B) (m' := 4 * A + B + w + 2 * B) (by omega) (by omega))).sh A
  have p3 := entryCont_nestCap' (l := 0) (m := A + B + w) (by omega) θ₀ A
  refine (((p3.mul (inner.cast_counts (n' := B + A + w + 2 * (A + B) + 2 * A) (m' := A + B + w + 2 * A)
    (by omega) (by omega))).mul c2).mul c1).congr fun θ => ?_
  simp only [net15j₅Open₅, bandCross, aHalf_sq]; rfl

end cont

section arith

/-- The third colour of a triad from the other two and their arm. -/
lemma triad_sub_left {x y z : ℕ} (h : IsTriad x y z) : y + z - 2 * ((y + z - x) / 2) = x := by
  obtain ⟨h1, h2, h3, h4⟩ := h; omega

lemma triad_sub_right {x y z : ℕ} (h : IsTriad x y z) : x + y - 2 * ((x + y - z) / 2) = z := by
  obtain ⟨h1, h2, h3, h4⟩ := h; omega

lemma triad_half_le_left {x y z : ℕ} (h : IsTriad x y z) : (x + y - z) / 2 ≤ x := by
  obtain ⟨h1, h2, h3, h4⟩ := h; omega

lemma triad_half_le_right {x y z : ℕ} (h : IsTriad x y z) : (x + y - z) / 2 ≤ y := by
  obtain ⟨h1, h2, h3, h4⟩ := h; omega

/-- Out of the level forces both legs to be nonzero. -/
lemma one_le_of_out_of_level {r c d x : ℕ} (hc : c ≤ r - 2) (hd : d ≤ r - 2) (hx : x ≤ r - 2)
    (h : r - 2 < (c + d + x) / 2) : 1 ≤ c ∧ 1 ≤ d := by
  omega

end arith

section root

open Filter Topology

/-- Two families of closed diagrams with continuous entries that agree near `θ₀` (away from it) agree at `θ₀`. -/
theorem closedVal_eq_of_eventually_eq {F G : ℝ → Module.End ℂ (ModelSpace ℂ)} {θ₀ : ℝ} (hF : EntryCont 0 0 F θ₀)
    (hG : EntryCont 0 0 G θ₀) (h : ∀ᶠ θ in 𝓝[≠] θ₀, F θ = G θ) : closedVal (F θ₀) = closedVal (G θ₀) := by
  have h1 : Tendsto (fun θ => closedVal (F θ)) (𝓝[≠] θ₀) (𝓝 (closedVal (F θ₀))) :=
    hF.continuousAt_closedVal.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun θ => closedVal (F θ)) (𝓝[≠] θ₀) (𝓝 (closedVal (G θ₀))) :=
    (hG.continuousAt_closedVal.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (h.mono fun θ hθ => by simp only [hθ])
  exact tendsto_nhds_unique h1 h2

/-- The closure on `n` strands of `X V` with continuous entries on the doubled window. -/
theorem entryCont_closed_rainbow {n : ℕ} {X Y : ℝ → Module.End ℂ (ModelSpace ℂ)} {θ₀ : ℝ}
    (hX : EntryCont (n + n) (n + n) X θ₀) (hY : EntryCont (n + n) (n + n) Y θ₀) :
    EntryCont 0 0 (fun θ => nestCap (qE θ) 0 n * X θ * Y θ * nestCup (qE θ) 0 n) θ₀ := by
  have cap := entryCont_nestCap' (l := 0) (m := 0) le_rfl θ₀ n
  have cup := entryCont_nestCup (l := 0) (c := 0) le_rfl θ₀ n
  exact ((cap.mul (hX.cast_counts (n' := 0 + 2 * n) (m' := 0 + 2 * n) (by omega) (by omega))).mul
    (hY.cast_counts (n' := 0 + 2 * n) (m' := 0 + 2 * n) (by omega) (by omega))).mul cup

variable {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)
  (hJ : ∀ s, J s ≤ r - 2) (hI : ∀ m, I m ≤ r - 2)
  (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (h0b : IsTriad (J {1, 2, 4}) (J {2, 3, 4}) (I 0))
  (h1b : IsTriad (J {2, 3, 4}) (J {0, 2, 4}) (I 1)) (h3t : IsTriad (J {0, 2, 4}) (J {0, 1, 2}) (I 3))
  (h0t : IsTriad (J {1, 2, 3}) (J {1, 3, 4}) (I 0)) (h1t : IsTriad (J {0, 3, 4}) (J {0, 2, 3}) (I 1))
  (h2b : IsTriad (J {0, 1, 4}) (J {1, 3, 4}) (I 2)) (h2t : IsTriad (J {0, 1, 3}) (J {0, 3, 4}) (I 2))
  (h4b : IsTriad (J {0, 1, 3}) (J {1, 2, 3}) (I 4)) (h4t : IsTriad (J {0, 1, 2}) (J {0, 2, 3}) (I 4))
  {i : ℕ} (hia : i ≤ J {0, 1, 2}) (hib : i ≤ I 1) (hx : J {0, 1, 2} + I 1 - i ≤ r - 2)

include hθ₀ hr hJ hI h3b h0b h1b h3t h0t h1t h2b h2t h4b h4t hia hib hx

/-- **The five peels at the root of unity**, inside the summand of the channel `i` of `(012, I1)` within the level:
the peel identities hold near the root, and both closed values are continuous. -/
theorem closedVal_net15j₅Open_root_eq_peeled :
    closedVal (nestCap (qE θ₀) 0 (J {0, 1, 2} + I 1) * net15j₅Open (aHalf θ₀) J I *
      (Vop (qE θ₀) (J {0, 1, 2}) (I 1) i * Wop (qE θ₀) (J {0, 1, 2}) (I 1) i) *
        nestCup (qE θ₀) 0 (J {0, 1, 2} + I 1)) =
    closedVal (nestCap (qE θ₀) 0 (J {0, 1, 2} + I 1) * net15j₅Peeled (aHalf θ₀) J I *
      (Vop (qE θ₀) (J {0, 1, 2}) (I 1) i * Wop (qE θ₀) (J {0, 1, 2}) (I 1) i) *
        nestCup (qE θ₀) 0 (J {0, 1, 2} + I 1)) := by
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hJ' : ∀ s, J s ≤ r - 1 := fun s => (hJ s).trans (by omega)
  have hI' : ∀ m, I m ≤ r - 1 := fun m => (hI m).trans (by omega)
  have hVW := entryCont_Vop_mul_Wop θ₀ (N := r - 1) hia hib (hJ' _) (hI' _) (by omega) hd
    (J {0, 1, 2} + I 1)
  have hO := entryCont_net15j₅Open J I θ₀ (J {0, 1, 2} + I 1) hd hJ' hI' h3b h0b h1b h3t h0t h1t h2b h2t h4b h4t
  have hP : EntryCont (J {0, 1, 2} + I 1 + (J {0, 1, 2} + I 1)) (J {0, 1, 2} + I 1 + (J {0, 1, 2} + I 1))
      (fun θ => (net15j₅Peeled (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    (((((entryCont_net15j₅Open₅ J I θ₀ _).mul (entryCont_net15jRung₄ J I θ₀ hd hJ' hI' h4t h1t _)).mul
      (entryCont_net15jRung₃ J I θ₀ hd hJ' hI' h2t h4b _)).mul
        (entryCont_net15jRung₂ J I θ₀ hd hJ' hI' h0t h2b _)).mul
          (entryCont_net15jRung₁ J I θ₀ hd hJ' hI' h3b h0b _)).mul (entryCont_net15jRung₀ J I θ₀ hd hJ' hI' h3t h1b _)
  refine closedVal_eq_of_eventually_eq (entryCont_closed_rainbow hO hVW) (entryCont_closed_rainbow hP hVW) ?_
  filter_upwards [eventually_generic θ₀ (2 * r)] with θ hθ
  have := hJ {0, 2, 4}; have := hJ {2, 3, 4}; have := hJ {1, 2, 4}; have := hJ {0, 1, 4}; have := hJ {0, 2, 3}
  have := hI 1; have := hI 3
  rw [net15j₅Open_eq_peeled (aHalf θ) J I h3b h0b h1b h3t h0t h1t h2b h2t h4b h4t (N := 2 * r)
    (fun t ht => by rw [aHalf_sq]; exact hθ.1 t (by omega)) (by omega) (by omega) (by omega) (by omega)]

/-- The peeled network vanishes at the root when the cut between `R₀` and `R₁`, on `(I3, 234)` is out of the level for `x`. -/
theorem closedVal_net15j₅Peeled_cut₀
    (h : r - 2 < (I 3 + J {2, 3, 4} + (J {0, 1, 2} + I 1 - 2 * i)) / 2) :
    closedVal (nestCap (qE θ₀) 0 (J {0, 1, 2} + I 1) * net15j₅Peeled (aHalf θ₀) J I *
      (Vop (qE θ₀) (J {0, 1, 2}) (I 1) i * Wop (qE θ₀) (J {0, 1, 2}) (I 1) i) *
        nestCup (qE θ₀) 0 (J {0, 1, 2} + I 1)) = 0 := by
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hJ' : ∀ s, J s ≤ r - 1 := fun s => (hJ s).trans (by omega)
  have hI' : ∀ m, I m ≤ r - 1 := fun m => (hI m).trans (by omega)
  have hVW : ∀ w, EntryCont (J {0, 1, 2} + I 1 + w) (J {0, 1, 2} + I 1 + w)
      (fun θ => (Vop (qE θ) (J {0, 1, 2}) (I 1) i * Wop (qE θ) (J {0, 1, 2}) (I 1) i :
        Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    entryCont_Vop_mul_Wop θ₀ (N := r - 1) hia hib (hJ' _) (hI' _) (by omega) hd
  have O5 : ∀ θ, IsTLWord (qE θ) (I 1 + J {0, 1, 2}) (J {0, 1, 2} + I 1)
      (net15j₅Open₅ (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ)) := fun θ => by
    rw [← aHalf_sq]; exact isTLWord_net15j₅Open₅ (aHalf θ) J I
  have W0 : ∀ θ, IsTLWord (qE θ) (J {0, 1, 2} + I 1) (I 3 + J {2, 3, 4})
      (net15jRung₀ (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ)) := fun θ => by
    rw [← aHalf_sq]; exact isTLWord_net15jRung₀ (aHalf θ) J I h3t h1b
  have W1 : ∀ θ, IsTLWord (qE θ) (I 3 + J {2, 3, 4}) (J {0, 1, 4} + I 0)
      (net15jRung₁ (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ)) := fun θ => by
    rw [← aHalf_sq]; exact isTLWord_net15jRung₁ (aHalf θ) J I h3b h0b
  have W2 : ∀ θ, IsTLWord (qE θ) (J {0, 1, 4} + I 0) (I 2 + J {1, 2, 3})
      (net15jRung₂ (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ)) := fun θ => by
    rw [← aHalf_sq]; exact isTLWord_net15jRung₂ (aHalf θ) J I h0t h2b
  have W3 : ∀ θ, IsTLWord (qE θ) (I 2 + J {1, 2, 3}) (J {0, 3, 4} + I 4)
      (net15jRung₃ (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ)) := fun θ => by
    rw [← aHalf_sq]; exact isTLWord_net15jRung₃ (aHalf θ) J I h2t h4b
  have W4 : ∀ θ, IsTLWord (qE θ) (J {0, 3, 4} + I 4) (I 1 + J {0, 1, 2})
      (net15jRung₄ (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ)) := fun θ => by
    rw [← aHalf_sq]; exact isTLWord_net15jRung₄ (aHalf θ) J I h4t h1t
  have EO := entryCont_net15j₅Open₅ J I θ₀
  have E0 := entryCont_net15jRung₀ J I θ₀ hd hJ' hI' h3t h1b
  have E1 := entryCont_net15jRung₁ J I θ₀ hd hJ' hI' h3b h0b
  have E2 := entryCont_net15jRung₂ J I θ₀ hd hJ' hI' h0t h2b
  have E3 := entryCont_net15jRung₃ J I θ₀ hd hJ' hI' h2t h4b
  have E4 := entryCont_net15jRung₄ J I θ₀ hd hJ' hI' h4t h1t
  have hxx : J {0, 1, 2} + I 1 - 2 * i ≤ r - 2 := by clear h; omega
  obtain ⟨hc, hd1⟩ := one_le_of_out_of_level (hI 3) (hJ _) hxx h
  have hQ : Qab (qE θ₀) (I 3) (J {2, 3, 4}) * net15jRung₀ (aHalf θ₀) J I = net15jRung₀ (aHalf θ₀) J I := by
    have := Qab_mul_sh_Wop_mul_Vop (qE θ₀) (N := r - 1) hd (p := I 3) (y := J {0, 2, 4}) (z := I 1)
      (g := (J {0, 2, 4} + I 1 - J {2, 3, 4}) / 2) (f := (I 3 + J {0, 2, 4} - J {0, 1, 2}) / 2) (hI' 3)
      (by rw [triad_sub_left h1b]; exact hJ' _)
    rw [triad_sub_left h1b] at this
    simpa only [net15jRung₀, aHalf_sq] using this
  rw [show (nestCap (qE θ₀) 0 (J {0, 1, 2} + I 1) * net15j₅Peeled (aHalf θ₀) J I * (Vop (qE θ₀) (J {0, 1, 2}) (I 1) i * Wop (qE θ₀) (J {0, 1, 2}) (I 1) i) *
      nestCup (qE θ₀) 0 (J {0, 1, 2} + I 1) : Module.End ℂ (ModelSpace ℂ)) =
      nestCap (qE θ₀) 0 (J {0, 1, 2} + I 1) * (net15j₅Open₅ (aHalf θ₀) J I * net15jRung₄ (aHalf θ₀) J I * net15jRung₃ (aHalf θ₀) J I * net15jRung₂ (aHalf θ₀) J I * net15jRung₁ (aHalf θ₀) J I) * (net15jRung₀ (aHalf θ₀) J I) * (Vop (qE θ₀) (J {0, 1, 2}) (I 1) i * Wop (qE θ₀) (J {0, 1, 2}) (I 1) i) *
        nestCup (qE θ₀) 0 (J {0, 1, 2} + I 1) by unfold net15j₅Peeled; simp only [mul_assoc]]
  exact closedVal_word_cut_out_of_level_root hθ₀ hr (c := I 3) (d := J {2, 3, 4}) hc hd1 (hI 3)
    (hJ _) hia hib hx h
    (U := fun θ => net15j₅Open₅ (aHalf θ) J I * net15jRung₄ (aHalf θ) J I * net15jRung₃ (aHalf θ) J I *
      net15jRung₂ (aHalf θ) J I * net15jRung₁ (aHalf θ) J I)
    (L := fun θ => net15jRung₀ (aHalf θ) J I)
    (fun θ => (((((O5 θ).mul (W4 θ)).mul (W3 θ)).mul (W2 θ)).mul (W1 θ))) W0 hQ
    ((((E0 0).mul (hVW 0)).mul (((((EO 0).mul (E4 0)).mul (E3 0)).mul (E2 0)).mul (E1 0))).cast_counts
      (add_zero _) (add_zero _))
    ((((E0 _).mul (hVW _)).mul (((((EO _).mul (E4 _)).mul (E3 _)).mul (E2 _)).mul
      (E1 (I 3 + J {2, 3, 4})))).cast_counts (two_mul _).symm (two_mul _).symm)

/-- The peeled network vanishes at the root when the cut between `R₁` and `R₂`, on `(014, I0)` is out of the level for `x`. -/
theorem closedVal_net15j₅Peeled_cut₁
    (h : r - 2 < (J {0, 1, 4} + I 0 + (J {0, 1, 2} + I 1 - 2 * i)) / 2) :
    closedVal (nestCap (qE θ₀) 0 (J {0, 1, 2} + I 1) * net15j₅Peeled (aHalf θ₀) J I *
      (Vop (qE θ₀) (J {0, 1, 2}) (I 1) i * Wop (qE θ₀) (J {0, 1, 2}) (I 1) i) *
        nestCup (qE θ₀) 0 (J {0, 1, 2} + I 1)) = 0 := by
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hJ' : ∀ s, J s ≤ r - 1 := fun s => (hJ s).trans (by omega)
  have hI' : ∀ m, I m ≤ r - 1 := fun m => (hI m).trans (by omega)
  have hVW : ∀ w, EntryCont (J {0, 1, 2} + I 1 + w) (J {0, 1, 2} + I 1 + w)
      (fun θ => (Vop (qE θ) (J {0, 1, 2}) (I 1) i * Wop (qE θ) (J {0, 1, 2}) (I 1) i :
        Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    entryCont_Vop_mul_Wop θ₀ (N := r - 1) hia hib (hJ' _) (hI' _) (by omega) hd
  have O5 : ∀ θ, IsTLWord (qE θ) (I 1 + J {0, 1, 2}) (J {0, 1, 2} + I 1)
      (net15j₅Open₅ (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ)) := fun θ => by
    rw [← aHalf_sq]; exact isTLWord_net15j₅Open₅ (aHalf θ) J I
  have W0 : ∀ θ, IsTLWord (qE θ) (J {0, 1, 2} + I 1) (I 3 + J {2, 3, 4})
      (net15jRung₀ (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ)) := fun θ => by
    rw [← aHalf_sq]; exact isTLWord_net15jRung₀ (aHalf θ) J I h3t h1b
  have W1 : ∀ θ, IsTLWord (qE θ) (I 3 + J {2, 3, 4}) (J {0, 1, 4} + I 0)
      (net15jRung₁ (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ)) := fun θ => by
    rw [← aHalf_sq]; exact isTLWord_net15jRung₁ (aHalf θ) J I h3b h0b
  have W2 : ∀ θ, IsTLWord (qE θ) (J {0, 1, 4} + I 0) (I 2 + J {1, 2, 3})
      (net15jRung₂ (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ)) := fun θ => by
    rw [← aHalf_sq]; exact isTLWord_net15jRung₂ (aHalf θ) J I h0t h2b
  have W3 : ∀ θ, IsTLWord (qE θ) (I 2 + J {1, 2, 3}) (J {0, 3, 4} + I 4)
      (net15jRung₃ (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ)) := fun θ => by
    rw [← aHalf_sq]; exact isTLWord_net15jRung₃ (aHalf θ) J I h2t h4b
  have W4 : ∀ θ, IsTLWord (qE θ) (J {0, 3, 4} + I 4) (I 1 + J {0, 1, 2})
      (net15jRung₄ (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ)) := fun θ => by
    rw [← aHalf_sq]; exact isTLWord_net15jRung₄ (aHalf θ) J I h4t h1t
  have EO := entryCont_net15j₅Open₅ J I θ₀
  have E0 := entryCont_net15jRung₀ J I θ₀ hd hJ' hI' h3t h1b
  have E1 := entryCont_net15jRung₁ J I θ₀ hd hJ' hI' h3b h0b
  have E2 := entryCont_net15jRung₂ J I θ₀ hd hJ' hI' h0t h2b
  have E3 := entryCont_net15jRung₃ J I θ₀ hd hJ' hI' h2t h4b
  have E4 := entryCont_net15jRung₄ J I θ₀ hd hJ' hI' h4t h1t
  have hxx : J {0, 1, 2} + I 1 - 2 * i ≤ r - 2 := by clear h; omega
  obtain ⟨hc, hd1⟩ := one_le_of_out_of_level (hJ _) (hI 0) hxx h
  have hQ1 : Qab (qE θ₀) (J {0, 1, 4}) (I 0) * net15jRung₁ (aHalf θ₀) J I = net15jRung₁ (aHalf θ₀) J I := by
    have := Qab_mul_sh_Wop_mul_Vop (qE θ₀) (N := r - 1) hd (p := J {0, 1, 4}) (y := J {1, 2, 4})
      (z := J {2, 3, 4}) (g := (J {1, 2, 4} + J {2, 3, 4} - I 0) / 2)
      (f := (J {1, 2, 4} + J {0, 1, 4} - I 3) / 2) (hJ' _) (by rw [triad_sub_right h0b]; exact hI' 0)
    rw [triad_sub_right h0b] at this
    simpa only [net15jRung₁, aHalf_sq] using this
  have hQ : Qab (qE θ₀) (J {0, 1, 4}) (I 0) * (net15jRung₁ (aHalf θ₀) J I * net15jRung₀ (aHalf θ₀) J I) =
      net15jRung₁ (aHalf θ₀) J I * net15jRung₀ (aHalf θ₀) J I := by rw [← mul_assoc, hQ1]
  rw [show (nestCap (qE θ₀) 0 (J {0, 1, 2} + I 1) * net15j₅Peeled (aHalf θ₀) J I * (Vop (qE θ₀) (J {0, 1, 2}) (I 1) i * Wop (qE θ₀) (J {0, 1, 2}) (I 1) i) *
      nestCup (qE θ₀) 0 (J {0, 1, 2} + I 1) : Module.End ℂ (ModelSpace ℂ)) =
      nestCap (qE θ₀) 0 (J {0, 1, 2} + I 1) * (net15j₅Open₅ (aHalf θ₀) J I * net15jRung₄ (aHalf θ₀) J I * net15jRung₃ (aHalf θ₀) J I * net15jRung₂ (aHalf θ₀) J I) * (net15jRung₁ (aHalf θ₀) J I * net15jRung₀ (aHalf θ₀) J I) * (Vop (qE θ₀) (J {0, 1, 2}) (I 1) i * Wop (qE θ₀) (J {0, 1, 2}) (I 1) i) *
        nestCup (qE θ₀) 0 (J {0, 1, 2} + I 1) by unfold net15j₅Peeled; simp only [mul_assoc]]
  exact closedVal_word_cut_out_of_level_root hθ₀ hr (c := J {0, 1, 4}) (d := I 0) hc hd1
    (hJ _) (hI 0) hia hib hx h
    (U := fun θ => net15j₅Open₅ (aHalf θ) J I * net15jRung₄ (aHalf θ) J I * net15jRung₃ (aHalf θ) J I *
      net15jRung₂ (aHalf θ) J I)
    (L := fun θ => net15jRung₁ (aHalf θ) J I * net15jRung₀ (aHalf θ) J I)
    (fun θ => ((((O5 θ).mul (W4 θ)).mul (W3 θ)).mul (W2 θ))) (fun θ => (W1 θ).mul (W0 θ)) hQ
    (((((E1 0).mul (E0 0)).mul (hVW 0)).mul ((((EO 0).mul (E4 0)).mul (E3 0)).mul (E2 0))).cast_counts
      (add_zero _) (add_zero _))
    (((((E1 _).mul (E0 _)).mul (hVW _)).mul ((((EO _).mul (E4 _)).mul (E3 _)).mul
      (E2 (J {0, 1, 4} + I 0)))).cast_counts (two_mul _).symm (two_mul _).symm)

/-- The peeled network vanishes at the root when the cut between `R₂` and `R₃`, on `(I2, 123)` is out of the level for `x`. -/
theorem closedVal_net15j₅Peeled_cut₂
    (h : r - 2 < (I 2 + J {1, 2, 3} + (J {0, 1, 2} + I 1 - 2 * i)) / 2) :
    closedVal (nestCap (qE θ₀) 0 (J {0, 1, 2} + I 1) * net15j₅Peeled (aHalf θ₀) J I *
      (Vop (qE θ₀) (J {0, 1, 2}) (I 1) i * Wop (qE θ₀) (J {0, 1, 2}) (I 1) i) *
        nestCup (qE θ₀) 0 (J {0, 1, 2} + I 1)) = 0 := by
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hJ' : ∀ s, J s ≤ r - 1 := fun s => (hJ s).trans (by omega)
  have hI' : ∀ m, I m ≤ r - 1 := fun m => (hI m).trans (by omega)
  have hVW : ∀ w, EntryCont (J {0, 1, 2} + I 1 + w) (J {0, 1, 2} + I 1 + w)
      (fun θ => (Vop (qE θ) (J {0, 1, 2}) (I 1) i * Wop (qE θ) (J {0, 1, 2}) (I 1) i :
        Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    entryCont_Vop_mul_Wop θ₀ (N := r - 1) hia hib (hJ' _) (hI' _) (by omega) hd
  have O5 : ∀ θ, IsTLWord (qE θ) (I 1 + J {0, 1, 2}) (J {0, 1, 2} + I 1)
      (net15j₅Open₅ (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ)) := fun θ => by
    rw [← aHalf_sq]; exact isTLWord_net15j₅Open₅ (aHalf θ) J I
  have W0 : ∀ θ, IsTLWord (qE θ) (J {0, 1, 2} + I 1) (I 3 + J {2, 3, 4})
      (net15jRung₀ (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ)) := fun θ => by
    rw [← aHalf_sq]; exact isTLWord_net15jRung₀ (aHalf θ) J I h3t h1b
  have W1 : ∀ θ, IsTLWord (qE θ) (I 3 + J {2, 3, 4}) (J {0, 1, 4} + I 0)
      (net15jRung₁ (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ)) := fun θ => by
    rw [← aHalf_sq]; exact isTLWord_net15jRung₁ (aHalf θ) J I h3b h0b
  have W2 : ∀ θ, IsTLWord (qE θ) (J {0, 1, 4} + I 0) (I 2 + J {1, 2, 3})
      (net15jRung₂ (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ)) := fun θ => by
    rw [← aHalf_sq]; exact isTLWord_net15jRung₂ (aHalf θ) J I h0t h2b
  have W3 : ∀ θ, IsTLWord (qE θ) (I 2 + J {1, 2, 3}) (J {0, 3, 4} + I 4)
      (net15jRung₃ (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ)) := fun θ => by
    rw [← aHalf_sq]; exact isTLWord_net15jRung₃ (aHalf θ) J I h2t h4b
  have W4 : ∀ θ, IsTLWord (qE θ) (J {0, 3, 4} + I 4) (I 1 + J {0, 1, 2})
      (net15jRung₄ (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ)) := fun θ => by
    rw [← aHalf_sq]; exact isTLWord_net15jRung₄ (aHalf θ) J I h4t h1t
  have EO := entryCont_net15j₅Open₅ J I θ₀
  have E0 := entryCont_net15jRung₀ J I θ₀ hd hJ' hI' h3t h1b
  have E1 := entryCont_net15jRung₁ J I θ₀ hd hJ' hI' h3b h0b
  have E2 := entryCont_net15jRung₂ J I θ₀ hd hJ' hI' h0t h2b
  have E3 := entryCont_net15jRung₃ J I θ₀ hd hJ' hI' h2t h4b
  have E4 := entryCont_net15jRung₄ J I θ₀ hd hJ' hI' h4t h1t
  have hxx : J {0, 1, 2} + I 1 - 2 * i ≤ r - 2 := by clear h; omega
  obtain ⟨hc, hd1⟩ := one_le_of_out_of_level (hI 2) (hJ _) hxx h
  have hQ2 : Qab (qE θ₀) (I 2) (J {1, 2, 3}) * net15jRung₂ (aHalf θ₀) J I = net15jRung₂ (aHalf θ₀) J I := by
    have := Qab_mul_Wop_mul_sh_Vop (qE θ₀) (N := r - 1) hd (u := J {0, 1, 4}) (v := J {1, 3, 4})
      (z := J {1, 2, 3}) (g := (J {0, 1, 4} + J {1, 3, 4} - I 2) / 2)
      (f := (J {1, 2, 3} + J {1, 3, 4} - I 0) / 2) (triad_half_le_left h2b) (triad_half_le_right h2b)
      (by rw [triad_sub_right h2b]; exact hI' 2) (hJ' _)
    rw [triad_sub_right h2b] at this
    simpa only [net15jRung₂, aHalf_sq] using this
  have hQ : Qab (qE θ₀) (I 2) (J {1, 2, 3}) * (net15jRung₂ (aHalf θ₀) J I * net15jRung₁ (aHalf θ₀) J I *
      net15jRung₀ (aHalf θ₀) J I) =
      net15jRung₂ (aHalf θ₀) J I * net15jRung₁ (aHalf θ₀) J I * net15jRung₀ (aHalf θ₀) J I := by
    rw [← mul_assoc, ← mul_assoc, hQ2]
  rw [show (nestCap (qE θ₀) 0 (J {0, 1, 2} + I 1) * net15j₅Peeled (aHalf θ₀) J I * (Vop (qE θ₀) (J {0, 1, 2}) (I 1) i * Wop (qE θ₀) (J {0, 1, 2}) (I 1) i) *
      nestCup (qE θ₀) 0 (J {0, 1, 2} + I 1) : Module.End ℂ (ModelSpace ℂ)) =
      nestCap (qE θ₀) 0 (J {0, 1, 2} + I 1) * (net15j₅Open₅ (aHalf θ₀) J I * net15jRung₄ (aHalf θ₀) J I * net15jRung₃ (aHalf θ₀) J I) * (net15jRung₂ (aHalf θ₀) J I * net15jRung₁ (aHalf θ₀) J I * net15jRung₀ (aHalf θ₀) J I) * (Vop (qE θ₀) (J {0, 1, 2}) (I 1) i * Wop (qE θ₀) (J {0, 1, 2}) (I 1) i) *
        nestCup (qE θ₀) 0 (J {0, 1, 2} + I 1) by unfold net15j₅Peeled; simp only [mul_assoc]]
  exact closedVal_word_cut_out_of_level_root hθ₀ hr (c := I 2) (d := J {1, 2, 3}) hc hd1
    (hI 2) (hJ _) hia hib hx h
    (U := fun θ => net15j₅Open₅ (aHalf θ) J I * net15jRung₄ (aHalf θ) J I * net15jRung₃ (aHalf θ) J I)
    (L := fun θ => net15jRung₂ (aHalf θ) J I * net15jRung₁ (aHalf θ) J I * net15jRung₀ (aHalf θ) J I)
    (fun θ => (((O5 θ).mul (W4 θ)).mul (W3 θ))) (fun θ => ((W2 θ).mul (W1 θ)).mul (W0 θ)) hQ
    ((((((E2 0).mul (E1 0)).mul (E0 0)).mul (hVW 0)).mul (((EO 0).mul (E4 0)).mul (E3 0))).cast_counts
      (add_zero _) (add_zero _))
    ((((((E2 _).mul (E1 _)).mul (E0 _)).mul (hVW _)).mul (((EO _).mul (E4 _)).mul
      (E3 (I 2 + J {1, 2, 3})))).cast_counts (two_mul _).symm (two_mul _).symm)

/-- The peeled network vanishes at the root when the cut between `R₃` and `R₄`, on `(034, I4)` is out of the level for `x`. -/
theorem closedVal_net15j₅Peeled_cut₃
    (h : r - 2 < (J {0, 3, 4} + I 4 + (J {0, 1, 2} + I 1 - 2 * i)) / 2) :
    closedVal (nestCap (qE θ₀) 0 (J {0, 1, 2} + I 1) * net15j₅Peeled (aHalf θ₀) J I *
      (Vop (qE θ₀) (J {0, 1, 2}) (I 1) i * Wop (qE θ₀) (J {0, 1, 2}) (I 1) i) *
        nestCup (qE θ₀) 0 (J {0, 1, 2} + I 1)) = 0 := by
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hJ' : ∀ s, J s ≤ r - 1 := fun s => (hJ s).trans (by omega)
  have hI' : ∀ m, I m ≤ r - 1 := fun m => (hI m).trans (by omega)
  have hVW : ∀ w, EntryCont (J {0, 1, 2} + I 1 + w) (J {0, 1, 2} + I 1 + w)
      (fun θ => (Vop (qE θ) (J {0, 1, 2}) (I 1) i * Wop (qE θ) (J {0, 1, 2}) (I 1) i :
        Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    entryCont_Vop_mul_Wop θ₀ (N := r - 1) hia hib (hJ' _) (hI' _) (by omega) hd
  have O5 : ∀ θ, IsTLWord (qE θ) (I 1 + J {0, 1, 2}) (J {0, 1, 2} + I 1)
      (net15j₅Open₅ (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ)) := fun θ => by
    rw [← aHalf_sq]; exact isTLWord_net15j₅Open₅ (aHalf θ) J I
  have W0 : ∀ θ, IsTLWord (qE θ) (J {0, 1, 2} + I 1) (I 3 + J {2, 3, 4})
      (net15jRung₀ (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ)) := fun θ => by
    rw [← aHalf_sq]; exact isTLWord_net15jRung₀ (aHalf θ) J I h3t h1b
  have W1 : ∀ θ, IsTLWord (qE θ) (I 3 + J {2, 3, 4}) (J {0, 1, 4} + I 0)
      (net15jRung₁ (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ)) := fun θ => by
    rw [← aHalf_sq]; exact isTLWord_net15jRung₁ (aHalf θ) J I h3b h0b
  have W2 : ∀ θ, IsTLWord (qE θ) (J {0, 1, 4} + I 0) (I 2 + J {1, 2, 3})
      (net15jRung₂ (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ)) := fun θ => by
    rw [← aHalf_sq]; exact isTLWord_net15jRung₂ (aHalf θ) J I h0t h2b
  have W3 : ∀ θ, IsTLWord (qE θ) (I 2 + J {1, 2, 3}) (J {0, 3, 4} + I 4)
      (net15jRung₃ (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ)) := fun θ => by
    rw [← aHalf_sq]; exact isTLWord_net15jRung₃ (aHalf θ) J I h2t h4b
  have W4 : ∀ θ, IsTLWord (qE θ) (J {0, 3, 4} + I 4) (I 1 + J {0, 1, 2})
      (net15jRung₄ (aHalf θ) J I : Module.End ℂ (ModelSpace ℂ)) := fun θ => by
    rw [← aHalf_sq]; exact isTLWord_net15jRung₄ (aHalf θ) J I h4t h1t
  have EO := entryCont_net15j₅Open₅ J I θ₀
  have E0 := entryCont_net15jRung₀ J I θ₀ hd hJ' hI' h3t h1b
  have E1 := entryCont_net15jRung₁ J I θ₀ hd hJ' hI' h3b h0b
  have E2 := entryCont_net15jRung₂ J I θ₀ hd hJ' hI' h0t h2b
  have E3 := entryCont_net15jRung₃ J I θ₀ hd hJ' hI' h2t h4b
  have E4 := entryCont_net15jRung₄ J I θ₀ hd hJ' hI' h4t h1t
  have hxx : J {0, 1, 2} + I 1 - 2 * i ≤ r - 2 := by clear h; omega
  obtain ⟨hc, hd1⟩ := one_le_of_out_of_level (hJ _) (hI 4) hxx h
  have hQ3 : Qab (qE θ₀) (J {0, 3, 4}) (I 4) * net15jRung₃ (aHalf θ₀) J I = net15jRung₃ (aHalf θ₀) J I := by
    have := Qab_mul_sh_Wop_mul_Vop (qE θ₀) (N := r - 1) hd (p := J {0, 3, 4}) (y := J {0, 1, 3})
      (z := J {1, 2, 3}) (g := (J {0, 1, 3} + J {1, 2, 3} - I 4) / 2)
      (f := (J {0, 1, 3} + J {0, 3, 4} - I 2) / 2) (hJ' _) (by rw [triad_sub_right h4b]; exact hI' 4)
    rw [triad_sub_right h4b] at this
    simpa only [net15jRung₃, aHalf_sq] using this
  have hQ : Qab (qE θ₀) (J {0, 3, 4}) (I 4) * (net15jRung₃ (aHalf θ₀) J I * net15jRung₂ (aHalf θ₀) J I *
      net15jRung₁ (aHalf θ₀) J I * net15jRung₀ (aHalf θ₀) J I) =
      net15jRung₃ (aHalf θ₀) J I * net15jRung₂ (aHalf θ₀) J I * net15jRung₁ (aHalf θ₀) J I *
        net15jRung₀ (aHalf θ₀) J I := by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hQ3]
  rw [show (nestCap (qE θ₀) 0 (J {0, 1, 2} + I 1) * net15j₅Peeled (aHalf θ₀) J I * (Vop (qE θ₀) (J {0, 1, 2}) (I 1) i * Wop (qE θ₀) (J {0, 1, 2}) (I 1) i) *
      nestCup (qE θ₀) 0 (J {0, 1, 2} + I 1) : Module.End ℂ (ModelSpace ℂ)) =
      nestCap (qE θ₀) 0 (J {0, 1, 2} + I 1) * (net15j₅Open₅ (aHalf θ₀) J I * net15jRung₄ (aHalf θ₀) J I) * (net15jRung₃ (aHalf θ₀) J I * net15jRung₂ (aHalf θ₀) J I * net15jRung₁ (aHalf θ₀) J I * net15jRung₀ (aHalf θ₀) J I) * (Vop (qE θ₀) (J {0, 1, 2}) (I 1) i * Wop (qE θ₀) (J {0, 1, 2}) (I 1) i) *
        nestCup (qE θ₀) 0 (J {0, 1, 2} + I 1) by unfold net15j₅Peeled; simp only [mul_assoc]]
  exact closedVal_word_cut_out_of_level_root hθ₀ hr (c := J {0, 3, 4}) (d := I 4) hc hd1
    (hJ _) (hI 4) hia hib hx h
    (U := fun θ => net15j₅Open₅ (aHalf θ) J I * net15jRung₄ (aHalf θ) J I)
    (L := fun θ => net15jRung₃ (aHalf θ) J I * net15jRung₂ (aHalf θ) J I * net15jRung₁ (aHalf θ) J I *
      net15jRung₀ (aHalf θ) J I)
    (fun θ => ((O5 θ).mul (W4 θ))) (fun θ => (((W3 θ).mul (W2 θ)).mul (W1 θ)).mul (W0 θ)) hQ
    (((((((E3 0).mul (E2 0)).mul (E1 0)).mul (E0 0)).mul (hVW 0)).mul ((EO 0).mul (E4 0))).cast_counts
      (add_zero _) (add_zero _))
    (((((((E3 _).mul (E2 _)).mul (E1 _)).mul (E0 _)).mul (hVW _)).mul ((EO _).mul
      (E4 (J {0, 3, 4} + I 4)))).cast_counts (two_mul _).symm (two_mul _).symm)

/-- **A channel of the 15j network out of the level of a rung vanishes at the root of unity.** At
`q = e^{±iπ/r}`, the summand of the channel `x = 012 + I1 - 2i` (within the level for `(012, I1)`) in
`closedVal_net15j₅_root` is `0` when `(a_{t+1}, b_{t+1}, x)` is out of the level for one of the four inner rail pairs
`(I3, 234)`, `(014, I0)`, `(I2, 123)`, `(034, I4)`. -/
theorem closedVal_net15j₅_root_term_eq_zero
    (hout : r - 2 < (I 3 + J {2, 3, 4} + (J {0, 1, 2} + I 1 - 2 * i)) / 2 ∨
      r - 2 < (J {0, 1, 4} + I 0 + (J {0, 1, 2} + I 1 - 2 * i)) / 2 ∨
      r - 2 < (I 2 + J {1, 2, 3} + (J {0, 1, 2} + I 1 - 2 * i)) / 2 ∨
      r - 2 < (J {0, 3, 4} + I 4 + (J {0, 1, 2} + I 1 - 2 * i)) / 2) :
    closedVal (nestCap (qE θ₀) 0 (J {0, 1, 2} + I 1) * net15j₅Open (aHalf θ₀) J I *
      (Vop (qE θ₀) (J {0, 1, 2}) (I 1) i * Wop (qE θ₀) (J {0, 1, 2}) (I 1) i) *
        nestCup (qE θ₀) 0 (J {0, 1, 2} + I 1)) = 0 := by
  rw [closedVal_net15j₅Open_root_eq_peeled hθ₀ hr J I hJ hI h3b h0b h1b h3t h0t h1t h2b h2t h4b h4t hia hib hx]
  rcases hout with h | h | h | h
  · exact closedVal_net15j₅Peeled_cut₀ hθ₀ hr J I hJ hI h3b h0b h1b h3t h0t h1t h2b h2t h4b h4t hia hib hx h
  · exact closedVal_net15j₅Peeled_cut₁ hθ₀ hr J I hJ hI h3b h0b h1b h3t h0t h1t h2b h2t h4b h4t hia hib hx h
  · exact closedVal_net15j₅Peeled_cut₂ hθ₀ hr J I hJ hI h3b h0b h1b h3t h0t h1t h2b h2t h4b h4t hia hib hx h
  · exact closedVal_net15j₅Peeled_cut₃ hθ₀ hr J I hJ hI h3b h0b h1b h3t h0t h1t h2b h2t h4b h4t hia hib hx h

end root

end Lightlike.TV
