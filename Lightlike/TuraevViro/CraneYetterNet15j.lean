import Lightlike.TemperleyLieb.Closed
import Lightlike.TemperleyLieb.CrossingCup
import Lightlike.TemperleyLieb.Shift
import Lightlike.TuraevViro.CraneYetter

/-!
# The 15j network of an ordered 4-simplex as an operator word

Fig. 23 of Crane, Kauffman and Yetter, *State-sum invariants of 4-manifolds, I* (arXiv:hep-th/9409167, p. 21), read
as one word of the model of the Temperley–Lieb algebra (`net15j`). Five vertical dumbbells, one per tetrahedron `m̂`
(the face of `01234` omitting `m`): a bottom vertex `Wop` fusing two face bands into the tetrahedron band `I m`, a top
vertex `Vop` splitting it again. Ten arcs (cups and caps of bands, `nestCup`, `nestCap`) join the two ends of every
face band; the arc of the face `123` crosses the arcs of `134` and `034` (`bandCross`, the bundle crossing built from
the model crossing `crossA a = a + a⁻¹ e` at `q = a²`). The face `τ_k` of a tetrahedron omits its `k`-th vertex; for `0̂, 2̂, 4̂` the legs are
bottom right `τ₀`, top right `τ₁`, bottom left `τ₂`, top left `τ₃`, for `1̂, 3̂` left and right are exchanged.

Reading bottom to top: cups of `024`, `124`, `234`, `014`; the bottom vertices of `3̂`, `0̂`, `1̂`; their top vertices;
the cap of `024`; the band `134`, then the band `034`, crossing the band `123`; the cup of `013`; the bottom vertices of
`2̂`, `4̂`; their top vertices; the caps of `034`, `013`, `023`, `012`.

Numerically (a literal transcription of the model, admissible colourings at `r = 3, …, 6`) the closed value of this
word at `a = (qHalf r)⁻¹ = e^{-iπ/(2r)}` is `cyVertexLoc r J I` to machine precision (at `a = qHalf r` it is the complex
conjugate, the mirror image); the proof of that equality is separate work. Here: the word, and its value `1` on the zero colouring (`closedVal_net15j_zero`), which matches
`cyVertexLoc_zero`.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

/-- The bundle crossing of the model at `q = a²`: the block of `n` strands at `s + m` crosses the block of `m` strands
at `s`, every elementary crossing being `crossA a = a + a⁻¹ e`. -/
noncomputable def bandCross (a : kˣ) (s m n : ℕ) : Module.End k (ModelSpace k) :=
  bundleX (a : k) (eA a) s m n

/-- **The 15j network of an ordered 4-simplex** (Fig. 23 of Crane–Kauffman–Yetter) as an operator word of the model at
`q = a²`: `J F` is the colour of the face `F ⊂ {0, …, 4}` (three vertices), `I m` that of the tetrahedron omitting `m`.
Its closed value `closedVal (net15j a J I)` is the vertex amplitude. -/
noncomputable def net15j (a : kˣ) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) : Module.End k (ModelSpace k) :=
  let q := a ^ 2
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f023 := j 0 2 3; let f024 := j 0 2 4
  let f034 := j 0 3 4; let f123 := j 1 2 3; let f124 := j 1 2 4; let f134 := j 1 3 4; let f234 := j 2 3 4
  -- the arms of a vertex: `Wop q x y i` fuses `x, y` into `x + y - 2i`
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  -- caps, from the last to the first
  nestCap q 0 f012 * nestCap q (2 * f012) f023 * nestCap q f012 f013 * nestCap q (f012 + f013) f034 *
  -- the top vertices of `4̂` and `2̂`
  sh (f012 + 2 * f013 + 2 * f034) (Vop q f012 f023 (arms f012 f023 (I 4))) *
  sh f012 (Vop q f013 f034 (arms f013 f034 (I 2))) *
  -- the bottom vertices of `4̂` and `2̂`
  sh (f012 + I 2 + f034 + f013) (Wop q f013 f123 (arms f013 f123 (I 4))) *
  sh f012 (Wop q f014 f134 (arms f014 f134 (I 2))) *
  -- the cup of `013`
  nestCup q (f012 + f014 + f134 + f034) f013 *
  -- the bands `034` and `134` cross the band `123`
  bandCross a (f012 + f014 + f134) f123 f034 *
  bandCross a (f012 + f014) f123 f134 *
  -- the cap of `024`
  nestCap q 0 f024 *
  -- the top vertices of `1̂`, `0̂`, `3̂`
  sh (2 * f024 + f012 + f014 + f123 + f134) (Vop q f034 f023 (arms f034 f023 (I 1))) *
  sh (2 * f024 + f012 + f014) (Vop q f123 f134 (arms f123 f134 (I 0))) *
  sh f024 (Vop q f024 f012 (arms f024 f012 (I 3))) *
  -- the bottom vertices of `1̂`, `0̂`, `3̂`
  sh (f024 + I 3 + f014 + I 0) (Wop q f234 f024 (arms f234 f024 (I 1))) *
  sh (f024 + I 3 + f014) (Wop q f124 f234 (arms f124 f234 (I 0))) *
  sh f024 (Wop q f124 f014 (arms f124 f014 (I 3))) *
  -- the cups of `014`, `234`, `124`, `024`
  nestCup q (f024 + f124) f014 * nestCup q (f024 + 2 * f124) f234 * nestCup q f024 f124 * nestCup q 0 f024

lemma bandCross_zero (a : kˣ) (s m : ℕ) : (bandCross a s m 0 : Module.End k (ModelSpace k)) = 1 := rfl

lemma Vop_zero (q : kˣ) : (Vop q 0 0 0 : Module.End k (ModelSpace k)) = 1 := by
  simp [Vop, Qab, nestCup, jwAt, jw]

lemma Wop_zero (q : kˣ) : (Wop q 0 0 0 : Module.End k (ModelSpace k)) = 1 := by
  simp [Wop, Qab, nestCap, jwAt, jw]

/-- **The zero colouring**: the network is the identity word, of closed value `1` (as `cyVertexLoc_zero`). -/
theorem net15j_zero (a : kˣ) : (net15j a (fun _ => 0) (fun _ => 0) : Module.End k (ModelSpace k)) = 1 := by
  simp [net15j, nestCap, nestCup, bandCross_zero, Vop_zero, Wop_zero, sh_one]

/-- **The closed value of the zero colouring is `1`**, matching `cyVertexLoc_zero`. -/
theorem closedVal_net15j_zero (a : kˣ) : closedVal (net15j (k := k) a (fun _ => 0) (fun _ => 0)) = 1 := by
  rw [net15j_zero, closedVal_one]

end Lightlike.TV
