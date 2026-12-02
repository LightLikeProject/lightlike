import Lightlike.TuraevViro.Star33Twist0124
import Lightlike.TuraevViro.Star33Cut4Words
import Lightlike.TuraevViro.Star33Cut3Root
import Lightlike.TuraevViro.Star33Words

/-!
# The glued words of the 3-3 star around `σ = {0, 1, 2}`, with both slots cut

Before the move the host `01245` carries two inserted networks, `01235` at its tetrahedron `3̂ = 0125` and `01234` at
its tetrahedron `4̂ = 0124`. The host with both dumbbells cut out (`net15jCut34`) is assembled from the pieces of the
single cuts: the caps above the slot of `4̂` (`net15jCutTop4`), the middle part (`net15jCutMid4`), the cap of `024`, the
part below it (`net15jCutTop3Low`) and the cups below the slot of `3̂` (`net15jCutBot3`). The glued word
(`star33G2Before`) puts the band operator `midX3` of `01235` into the slot of `3̂` (same leg order) and that of `01234`
into the slot of `4̂` with both leg pairs crossed (`bundleX`), each between the projector pairs of its legs: in the slot of
`4̂` this is the operator of `closedVal_net15jCut4_glue_root_midX3`, in the slot of `3̂` the form of
`closedVal_net15jCut3_glue`.

After the move the host `01345` carries `12345` at `0̂ = 1345` and `02345` at `1̂ = 0345`. The host with both dumbbells
cut out (`net15jCut01`) is the caps and the part above the cap of `024` (`net15jCutTop3Up`), the top vertex of `3̂`, the
two slots side by side and the cups with the bottom vertex of `3̂` (`net15jCutBot0`). The glued word (`star33G2After`)
takes the two band operators as parameters: the leg pairs of `12345` at its `1̂` are both reversed against the slot of
`0̂`, so that operator is crossed on both sides; the slot of `1̂` has the leg order of `02345` at its `1̂`.

Both hosts and both glued words are words of the Temperley–Lieb model from no strands to no strands
(`isTLWord_net15jCut34`, `isTLWord_net15jCut01`, `isTLWord_star33G2Before`, `isTLWord_star33G2After`). With the
dumbbells `V_e W_e` in the two slots each host closes to the 15j network; this was checked numerically (to `10⁻¹⁴`, with
a wrong-channel control), not proved here: the slot of `3̂` in `net15jCut34` sits below the bottom vertices of `0̂` and
`1̂`, as in `net15jCut3`.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

section hosts

variable (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- **The 15j network with its dumbbells of `3̂` and `4̂` both cut out**: `X` in the slot of `3̂` (lower legs
`(124, 014)`, upper legs `(024, 012)`), `Y` in the slot of `4̂` (lower legs `(013, 123)`, upper legs `(012, 023)`). -/
noncomputable def net15jCut34 (X Y : Module.End k (ModelSpace k)) : Module.End k (ModelSpace k) :=
  net15jCutTop4 a J * sh (J {0, 1, 2} + 2 * J {0, 1, 3} + 2 * J {0, 3, 4}) Y * net15jCutMid4 a J I *
    nestCap (a ^ 2) 0 (J {0, 2, 4}) * sh (2 * J {0, 2, 4} + J {0, 1, 2}) (net15jCutTop3Low a J I) *
    sh (J {0, 2, 4}) X * net15jCutBot3 a J

/-- The top of the host cut at `0̂` and `1̂`: the caps, the part above the cap of `024`, the cap of `024` and the top
vertex of `3̂`. -/
noncomputable def net15jCutTop01 : Module.End k (ModelSpace k) :=
  nestCap (a ^ 2) 0 (J {0, 1, 2}) * sh (J {0, 1, 2}) (net15jCutTop3Up a J I) * nestCap (a ^ 2) 0 (J {0, 2, 4}) *
    sh (J {0, 2, 4}) (Vop (a ^ 2) (J {0, 2, 4}) (J {0, 1, 2}) ((J {0, 2, 4} + J {0, 1, 2} - I 3) / 2))

/-- **The 15j network with its dumbbells of `0̂` and `1̂` both cut out**: `X₀` in the slot of `0̂` (lower legs
`(124, 234)`, upper legs `(123, 134)`), `X₁` in the slot of `1̂` (lower legs `(234, 024)`, upper legs `(034, 023)`),
side by side. -/
noncomputable def net15jCut01 (X₀ X₁ : Module.End k (ModelSpace k)) : Module.End k (ModelSpace k) :=
  net15jCutTop01 a J I * sh (J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4}) X₁ *
    sh (J {0, 2, 4} + I 3 + J {0, 1, 4}) X₀ * net15jCutBot0 a J I

/-- The cups and the bottom vertex of `3̂` below the slot of `0̂` are a state on `024 + I3 + 014 + 124 + 2·234 + 024`
strands. -/
theorem isTLWord_net15jCutBot0_triad (h3b : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) :
    IsTLWord (a ^ 2) 0 (J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 4} + 2 * J {2, 3, 4} + J {0, 2, 4})
      (net15jCutBot0 a J I : Module.End k (ModelSpace k)) := by
  obtain ⟨_, _, _⟩ := h3b.arms
  set q := a ^ 2
  set h := J {0, 2, 4}; set i := J {1, 2, 4}; set c := J {0, 1, 4}; set j := J {2, 3, 4}; set I3 := I 3
  unfold net15jCutBot0
  simp only []
  have u1 : IsTLWord q 0 (2 * h) (nestCup q 0 h) := (isTLWord_nestCup q (m := 0) le_rfl h).cast_counts rfl (by omega)
  have u2 : IsTLWord q (2 * h) (2 * h + 2 * i) (nestCup q h i) := isTLWord_nestCup q (by omega) i
  have u3 : IsTLWord q (2 * h + 2 * i) (2 * h + 2 * i + 2 * j) (nestCup q (h + 2 * i) j) :=
    isTLWord_nestCup q (by omega) j
  have u4 : IsTLWord q (2 * h + 2 * i + 2 * j) (2 * h + 2 * i + 2 * j + 2 * c) (nestCup q (h + i) c) :=
    isTLWord_nestCup q (by omega) c
  have w3 : IsTLWord q (2 * h + 2 * i + 2 * j + 2 * c) (h + I3 + c + i + 2 * j + h)
      (sh h (Wop q i c ((i + c - I3) / 2))) :=
    (isTLWord_sh_Wop q (p := h) (x := i) (y := c) (f := (i + c - I3) / 2) (m := h + I3 + c + i + 2 * j + h)
      (by omega) (by omega) (by omega)).cast_counts (by omega) rfl
  exact (((w3.mul u4).mul u3).mul u2).mul u1

/-- The top of the host cut at `0̂` and `1̂` is a costate on `024 + I3 + 014 + 123 + 134 + 034 + 023` strands. -/
theorem isTLWord_net15jCutTop01 (hT : Net15jAdmissible J I) :
    IsTLWord (a ^ 2) (J {0, 2, 4} + I 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + J {0, 3, 4} + J {0, 2, 3}) 0
      (net15jCutTop01 a J I : Module.End k (ModelSpace k)) := by
  have hU := isTLWord_net15jCutTop3Up (k := k) a J I hT
  obtain ⟨_, _, _, _, _, _, t3, _, _, _⟩ := hT
  obtain ⟨_, _, _⟩ := t3.arms
  set q := a ^ 2
  set h := J {0, 2, 4}; set A := J {0, 1, 2}; set c := J {0, 1, 4}; set D := J {0, 3, 4}; set E := J {1, 2, 3}
  set F := J {1, 3, 4}; set G := J {0, 2, 3}; set I3 := I 3
  unfold net15jCutTop01
  have v3 : IsTLWord q (h + I3 + c + E + F + D + G) (h + h + A + c + E + F + D + G)
      (sh h (Vop q h A ((h + A - I3) / 2))) :=
    (isTLWord_sh_Vop q (p := h) (x := h) (y := A) (f := (h + A - I3) / 2) (m := h + I3 + c + E + F + D + G)
      (by omega) (by omega) (by omega)).cast_counts rfl (by omega)
  have c2 : IsTLWord q (h + h + A + c + E + F + D + G) (A + c + E + F + D + G) (nestCap q 0 h) :=
    (isTLWord_nestCap q (m := A + c + E + F + D + G) (by omega) h).cast_counts (by omega) rfl
  have u : IsTLWord q (A + c + E + F + D + G) (2 * A) (sh A (net15jCutTop3Up a J I)) :=
    (hU.sh A).cast_counts (by omega) (by omega)
  have c1 : IsTLWord q (2 * A) 0 (nestCap q 0 A) :=
    (isTLWord_nestCap q (m := 0) le_rfl A).cast_counts (by omega) rfl
  exact ((c1.mul u).mul c2).mul v3

/-- **The host cut at `3̂` and `4̂` is a closed word** for words `X`, `Y` in its slots. -/
theorem isTLWord_net15jCut34 (hT : Net15jAdmissible J I) {X Y : Module.End k (ModelSpace k)}
    (hX : IsTLWord (a ^ 2) (J {1, 2, 4} + J {0, 1, 4}) (J {0, 2, 4} + J {0, 1, 2}) X)
    (hY : IsTLWord (a ^ 2) (J {0, 1, 3} + J {1, 2, 3}) (J {0, 1, 2} + J {0, 2, 3}) Y) :
    IsTLWord (a ^ 2) 0 0 (net15jCut34 a J I X Y) := by
  have hB := isTLWord_net15jCutBot3 (k := k) a J
  have hL := isTLWord_net15jCutTop3Low (k := k) a J I hT
  have hT4 := isTLWord_net15jCutTop4 (k := k) a J
  obtain ⟨_, t2, _, t2', _, _, _, _, _, _⟩ := hT
  have hM := isTLWord_net15jCutMid4 (k := k) a J I t2' t2
  set q := a ^ 2
  set h := J {0, 2, 4}; set A := J {0, 1, 2}; set B := J {0, 1, 3}; set c := J {0, 1, 4}; set D := J {0, 3, 4}
  set E := J {1, 2, 3}; set F := J {1, 3, 4}; set G := J {0, 2, 3}; set i := J {1, 2, 4}; set j := J {2, 3, 4}
  have x : IsTLWord q (h + (i + c) + (i + c + 2 * j + h)) (h + (h + A) + (i + c + 2 * j + h)) (sh h X) :=
    ((hX.sh h).widen (i + c + 2 * j + h)).cast_counts (by omega) (by omega)
  have l : IsTLWord q (h + (h + A) + (i + c + 2 * j + h)) (h + h + (A + c + E + F + D + G))
      (sh (2 * h + A) (net15jCutTop3Low a J I)) :=
    (hL.sh (2 * h + A)).cast_counts (by omega) (by omega)
  have cp : IsTLWord q (h + h + (A + c + E + F + D + G)) (A + c + E + F + D + G) (nestCap q 0 h) :=
    (isTLWord_nestCap q (m := A + c + E + F + D + G) (by omega) h).cast_counts (by omega) rfl
  have m : IsTLWord q (A + c + E + F + D + G) (A + 2 * B + 2 * D + (B + E) + G) (net15jCutMid4 a J I) :=
    hM.cast_counts (by omega) rfl
  have y : IsTLWord q (A + 2 * B + 2 * D + (B + E) + G) (A + 2 * B + 2 * D + (A + G) + G)
      (sh (A + 2 * B + 2 * D) Y) :=
    ((hY.sh (A + 2 * B + 2 * D)).widen G).cast_counts (by omega) (by omega)
  exact (((((hT4.mul y).mul m).mul cp).mul l).mul x).mul hB

/-- **The host cut at `0̂` and `1̂` is a closed word** for words `X₀`, `X₁` in its slots. -/
theorem isTLWord_net15jCut01 (hT : Net15jAdmissible J I) {X₀ X₁ : Module.End k (ModelSpace k)}
    (h₀ : IsTLWord (a ^ 2) (J {1, 2, 4} + J {2, 3, 4}) (J {1, 2, 3} + J {1, 3, 4}) X₀)
    (h₁ : IsTLWord (a ^ 2) (J {2, 3, 4} + J {0, 2, 4}) (J {0, 3, 4} + J {0, 2, 3}) X₁) :
    IsTLWord (a ^ 2) 0 0 (net15jCut01 a J I X₀ X₁) := by
  have hTop := isTLWord_net15jCutTop01 (k := k) a J I hT
  obtain ⟨_, _, _, _, _, _, _, _, _, t3'⟩ := hT
  have hB := isTLWord_net15jCutBot0_triad (k := k) a J I t3'
  set q := a ^ 2
  set h := J {0, 2, 4}; set c := J {0, 1, 4}; set D := J {0, 3, 4}
  set E := J {1, 2, 3}; set F := J {1, 3, 4}; set G := J {0, 2, 3}; set i := J {1, 2, 4}; set j := J {2, 3, 4}
  set I3 := I 3
  have x0 : IsTLWord q (h + I3 + c + i + 2 * j + h) (h + I3 + c + E + F + j + h) (sh (h + I3 + c) X₀) :=
    ((h₀.sh (h + I3 + c)).widen (j + h)).cast_counts (by omega) (by omega)
  have x1 : IsTLWord q (h + I3 + c + E + F + j + h) (h + I3 + c + E + F + D + G) (sh (h + I3 + c + E + F) X₁) :=
    (h₁.sh (h + I3 + c + E + F)).cast_counts (by omega) (by omega)
  exact ((hTop.mul x1).mul x0).mul hB

end hosts

/-! ### The glued words -/

/-- The slot words of `01235` and `01234` in the host `01245` meet it in the shared faces: `01235` with the leg order
of the slot of `3̂`, `01234` with both leg pairs of the slot of `4̂` reversed. -/
lemma locCol_star33_shared (c : Finset (Fin 6) → ℕ) :
    locCol v01235 c {1, 2, 4} = locCol v01245 c {1, 2, 4} ∧ locCol v01235 c {0, 1, 4} = locCol v01245 c {0, 1, 4} ∧
    locCol v01235 c {0, 2, 4} = locCol v01245 c {0, 2, 4} ∧ locCol v01235 c {0, 1, 2} = locCol v01245 c {0, 1, 2} ∧
    locCol v01234 c {1, 2, 4} = locCol v01245 c {1, 2, 3} ∧ locCol v01234 c {0, 1, 4} = locCol v01245 c {0, 1, 3} ∧
    locCol v01234 c {0, 2, 4} = locCol v01245 c {0, 2, 3} ∧ locCol v01234 c {0, 1, 2} = locCol v01245 c {0, 1, 2} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [locCol] <;> congr 1

/-- **The glued word of the 3-3 star before the move, both slots cut** (`σ = 012`): the host `01245` with the band
operator `midX3` of `01235` in its slot of `3̂` and that of `01234`, legs crossed on both sides, in its slot of `4̂`, each
between the projector pairs of its legs. -/
noncomputable def star33G2Before (a : kˣ) (c : Finset (Fin 6) → ℕ) : Module.End k (ModelSpace k) :=
  net15jCut34 a (locCol v01245 c) (locTet v01245 c)
    (Qab (a ^ 2) (locCol v01245 c {0, 2, 4}) (locCol v01245 c {0, 1, 2}) *
      midX3 a (locCol v01235 c) (locTet v01235 c) *
      Qab (a ^ 2) (locCol v01245 c {1, 2, 4}) (locCol v01245 c {0, 1, 4}))
    (Qab (a ^ 2) (locCol v01245 c {0, 1, 2}) (locCol v01245 c {0, 2, 3}) *
      (bundleX (a : k) (eA a) 0 (locCol v01245 c {0, 2, 3}) (locCol v01245 c {0, 1, 2}) *
        midX3 a (locCol v01234 c) (locTet v01234 c) *
        bundleX (a : k) (eA a) 0 (locCol v01245 c {0, 1, 3}) (locCol v01245 c {1, 2, 3})) *
      Qab (a ^ 2) (locCol v01245 c {0, 1, 3}) (locCol v01245 c {1, 2, 3}))

/-- **The glued word of the 3-3 star after the move, both slots cut**, with band operators `X₀` of `12345` (at its `1̂`)
and `X₁` of `02345` (at its `1̂`): the host `01345` with `X₀` in its slot of `0̂`, legs crossed on both sides, and `X₁` in
its slot of `1̂`, each between the projector pairs of its legs. -/
noncomputable def star33G2After (a : kˣ) (c : Finset (Fin 6) → ℕ) (X₀ X₁ : Module.End k (ModelSpace k)) :
    Module.End k (ModelSpace k) :=
  net15jCut01 a (locCol v01345 c) (locTet v01345 c)
    (Qab (a ^ 2) (locCol v01345 c {1, 2, 3}) (locCol v01345 c {1, 3, 4}) *
      (bundleX (a : k) (eA a) 0 (locCol v01345 c {1, 3, 4}) (locCol v01345 c {1, 2, 3}) * X₀ *
        bundleX (a : k) (eA a) 0 (locCol v01345 c {1, 2, 4}) (locCol v01345 c {2, 3, 4})) *
      Qab (a ^ 2) (locCol v01345 c {1, 2, 4}) (locCol v01345 c {2, 3, 4}))
    (Qab (a ^ 2) (locCol v01345 c {0, 3, 4}) (locCol v01345 c {0, 2, 3}) * X₁ *
      Qab (a ^ 2) (locCol v01345 c {2, 3, 4}) (locCol v01345 c {0, 2, 4}))

/-- The projector pair of a band of `x + y` strands is a word on it. -/
lemma isTLWord_Qab (q : kˣ) (x y : ℕ) : IsTLWord q (x + y) (x + y) (Qab q x y : Module.End k (ModelSpace k)) :=
  (isTLWord_jwAt q (s := 0) (by omega)).mul (isTLWord_jwAt q (s := x) le_rfl)

/-- **The glued word before the move is a closed word** when the three 4-simplices are admissibly coloured. -/
theorem isTLWord_star33G2Before (a : kˣ) (c : Finset (Fin 6) → ℕ)
    (hA : Net15jAdmissible (locCol v01245 c) (locTet v01245 c))
    (hB : Net15jAdmissible (locCol v01235 c) (locTet v01235 c))
    (hC : Net15jAdmissible (locCol v01234 c) (locTet v01234 c)) :
    IsTLWord (a ^ 2) 0 0 (star33G2Before a c : Module.End k (ModelSpace k)) := by
  obtain ⟨b1, b2, b3, b4, c1, c2, c3, c4⟩ := locCol_star33_shared c
  have mB := isTLWord_midX3 (k := k) a _ _ hB
  have mC := isTLWord_midX3 (k := k) a _ _ hC
  rw [b1, b2, b3, b4] at mB
  rw [c1, c2, c3, c4] at mC
  set J := locCol v01245 c
  refine isTLWord_net15jCut34 a J _ hA ?_ ?_
  · exact ((isTLWord_Qab _ _ _).mul mB).mul (isTLWord_Qab _ _ _)
  · have x1 : IsTLWord (a ^ 2) (J {0, 1, 3} + J {1, 2, 3}) (J {0, 1, 3} + J {1, 2, 3})
        (bundleX (a : k) (eA a) 0 (J {0, 1, 3}) (J {1, 2, 3})) := isTLWord_bundleX a (by omega)
    have x2 : IsTLWord (a ^ 2) (J {0, 2, 3} + J {0, 1, 2}) (J {0, 2, 3} + J {0, 1, 2})
        (bundleX (a : k) (eA a) 0 (J {0, 2, 3}) (J {0, 1, 2})) := isTLWord_bundleX a (by omega)
    have mC' : IsTLWord (a ^ 2) (J {0, 1, 3} + J {1, 2, 3}) (J {0, 2, 3} + J {0, 1, 2})
        (midX3 a (locCol v01234 c) (locTet v01234 c)) := mC.cast_counts (by omega) rfl
    have hY := ((x2.mul mC').mul x1)
    exact ((isTLWord_Qab _ _ _).mul (hY.cast_counts rfl (by omega))).mul (isTLWord_Qab _ _ _)

/-- **The glued word after the move is a closed word** when the host is admissibly coloured and the band operators are
words between the legs of `12345` and `02345` at their `1̂` (written with the faces of `01345`). -/
theorem isTLWord_star33G2After (a : kˣ) (c : Finset (Fin 6) → ℕ)
    (hH : Net15jAdmissible (locCol v01345 c) (locTet v01345 c)) {X₀ X₁ : Module.End k (ModelSpace k)}
    (h₀ : IsTLWord (a ^ 2) (locCol v01345 c {2, 3, 4} + locCol v01345 c {1, 2, 4})
      (locCol v01345 c {1, 3, 4} + locCol v01345 c {1, 2, 3}) X₀)
    (h₁ : IsTLWord (a ^ 2) (locCol v01345 c {2, 3, 4} + locCol v01345 c {0, 2, 4})
      (locCol v01345 c {0, 3, 4} + locCol v01345 c {0, 2, 3}) X₁) :
    IsTLWord (a ^ 2) 0 0 (star33G2After a c X₀ X₁ : Module.End k (ModelSpace k)) := by
  set J := locCol v01345 c
  refine isTLWord_net15jCut01 a J _ hH ?_ ((isTLWord_Qab _ _ _).mul h₁ |>.mul (isTLWord_Qab _ _ _))
  have x1 : IsTLWord (a ^ 2) (J {1, 2, 4} + J {2, 3, 4}) (J {1, 2, 4} + J {2, 3, 4})
      (bundleX (a : k) (eA a) 0 (J {1, 2, 4}) (J {2, 3, 4})) := isTLWord_bundleX a (by omega)
  have x2 : IsTLWord (a ^ 2) (J {1, 3, 4} + J {1, 2, 3}) (J {1, 3, 4} + J {1, 2, 3})
      (bundleX (a : k) (eA a) 0 (J {1, 3, 4}) (J {1, 2, 3})) := isTLWord_bundleX a (by omega)
  have h₀' : IsTLWord (a ^ 2) (J {1, 2, 4} + J {2, 3, 4}) (J {1, 3, 4} + J {1, 2, 3}) X₀ :=
    h₀.cast_counts (by omega) rfl
  exact ((isTLWord_Qab _ _ _).mul (((x2.mul h₀').mul x1).cast_counts rfl (by omega))).mul (isTLWord_Qab _ _ _)

end Lightlike.TV
