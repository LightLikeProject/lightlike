import Lightlike.TuraevViro.Star33Cut34InvFlipColours
import Lightlike.TuraevViro.Star33Words
import Lightlike.TuraevViro.CraneYetterPrefactorTwist

/-!
# The glued host `01345` after the 3-3 move around `012`, in reversed colourings

The Crane–Yetter vertex of a 4-simplex is the 15j network of its reversed colouring at `q = e^{-iπ/r}`
(`closedVal_net15j_rev_root'`). After the move around `σ = {0, 1, 2}` the host `01345` carries `02345` at its
tetrahedron `0345` and `12345` at `1345`. In the reversed colouring of `01345` (vertex `m` of the network is vertex
`4 - m` of the simplex) these tetrahedra are its `3̂` and `4̂`, and in the reversed colourings of the guests both are
their `3̂`. The leg pairs of `02345` agree with the slot of `3̂` and its orientation status is opposite to the host's,
so it enters with inverted crossings; both leg pairs of `12345` are reversed against the slot of `4̂`, so it enters
flipped. The leg equalities hold by the labels (`star33RevJ_legs`), so the host cut at `3̂` and `4̂` with an inverted
and a flipped guest, over the tetrahedron colours (`closedVal_net15jCut34_glue2_invflip_colours`), applies at
`θ₀ = -π/r` (`closedVal_star33After_rev`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

/-- The reversed face colouring of a 4-simplex of the star. -/
def star33RevJ (v : Fin 5 → Fin 6) (c : Finset (Fin 6) → ℕ) : Finset (Fin 5) → ℕ := revJ (locCol v c)

/-- The reversed tetrahedron colouring of a 4-simplex of the star. -/
def star33RevI (v : Fin 5 → Fin 6) (c : Finset (Fin 6) → ℕ) : Fin 5 → ℕ := revI (locTet v c)

/-- **The shared legs of the after side in reversed colourings**: `02345` meets the slot of `3̂` of `01345` with its
legs in the same order, `12345` meets the slot of `4̂` with both leg pairs reversed. -/
theorem star33RevJ_legs (c : Finset (Fin 6) → ℕ) :
    star33RevJ v02345 c {1, 2, 4} = star33RevJ v01345 c {1, 2, 4} ∧
    star33RevJ v02345 c {0, 1, 4} = star33RevJ v01345 c {0, 1, 4} ∧
    star33RevJ v02345 c {0, 2, 4} = star33RevJ v01345 c {0, 2, 4} ∧
    star33RevJ v02345 c {0, 1, 2} = star33RevJ v01345 c {0, 1, 2} ∧
    star33RevJ v12345 c {0, 1, 4} = star33RevJ v01345 c {0, 1, 3} ∧
    star33RevJ v12345 c {1, 2, 4} = star33RevJ v01345 c {1, 2, 3} ∧
    star33RevJ v12345 c {0, 1, 2} = star33RevJ v01345 c {0, 1, 2} ∧
    star33RevJ v12345 c {0, 2, 4} = star33RevJ v01345 c {0, 2, 3} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [star33RevJ, revJ, locCol] <;> congr 1

variable {r : ℕ}

/-- **The glued host `01345` after the move, in reversed colourings, over the tetrahedron colours**: at
`q = e^{-iπ/r}`, the reversed `01345` cut at `3̂` and `4̂` with the reversed `02345` (inverted crossings) and the
reversed `12345` (flipped) in its slots is the sum over the colours `e` of `0345` and `e'` of `1345`, admissible with
their faces, of the two tetrahedron weights, the guests with those colours and the host with `I 3 = e`, `I 4 = e'`. -/
theorem closedVal_star33After_rev (hr : 2 ≤ r) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2)
    (hTA : Net15jAdmissible (star33RevJ v01345 c) (star33RevI v01345 c))
    (hTB : Net15jAdmissible (star33RevJ v02345 c) (star33RevI v02345 c))
    (hTC : Net15jAdmissible (star33RevJ v12345 c) (star33RevI v12345 c))
    (h124 : 1 ≤ star33RevJ v01345 c {1, 2, 4}) (h014 : 1 ≤ star33RevJ v01345 c {0, 1, 4})
    (h024 : 1 ≤ star33RevJ v01345 c {0, 2, 4}) (h012 : 1 ≤ star33RevJ v01345 c {0, 1, 2})
    (h013 : 1 ≤ star33RevJ v01345 c {0, 1, 3}) (h123 : 1 ≤ star33RevJ v01345 c {1, 2, 3})
    (h023 : 1 ≤ star33RevJ v01345 c {0, 2, 3}) :
    closedVal (net15jCut34 (aHalf (-(Real.pi / r))) (star33RevJ v01345 c) (star33RevI v01345 c)
        (Qab (qE (-(Real.pi / r))) (star33RevJ v01345 c {0, 2, 4}) (star33RevJ v01345 c {0, 1, 2}) *
          midX3Q (aHalf (-(Real.pi / r))) ((aHalf (-(Real.pi / r)) : ℂ))⁻¹ (star33RevJ v02345 c)
            (star33RevI v02345 c) *
          Qab (qE (-(Real.pi / r))) (star33RevJ v01345 c {1, 2, 4}) (star33RevJ v01345 c {0, 1, 4}))
        (Qab (qE (-(Real.pi / r))) (star33RevJ v01345 c {0, 1, 2}) (star33RevJ v01345 c {0, 2, 3}) *
          (reflectOp ℂ (star33RevJ v01345 c {0, 1, 2} + star33RevJ v01345 c {0, 2, 3}) *
            midX3 (aHalf (-(Real.pi / r))) (star33RevJ v12345 c) (star33RevI v12345 c) *
            reflectOp ℂ (star33RevJ v01345 c {0, 1, 3} + star33RevJ v01345 c {1, 2, 3})) *
          Qab (qE (-(Real.pi / r))) (star33RevJ v01345 c {0, 1, 3}) (star33RevJ v01345 c {1, 2, 3}))) =
      ∑ e ∈ Finset.range (r - 1),
        if qAdm r (star33RevJ v01345 c {1, 2, 4}) (star33RevJ v01345 c {0, 1, 4}) e ∧
            qAdm r (star33RevJ v01345 c {0, 2, 4}) (star33RevJ v01345 c {0, 1, 2}) e then
          deltaKL (qE (-(Real.pi / r))) e /
              (thetaKL (qE (-(Real.pi / r))) (star33RevJ v01345 c {0, 2, 4}) (star33RevJ v01345 c {0, 1, 2}) e *
                thetaKL (qE (-(Real.pi / r))) (star33RevJ v01345 c {1, 2, 4}) (star33RevJ v01345 c {0, 1, 4}) e) *
            closedVal (net15j (aHalf (-(Real.pi / r)))⁻¹ (star33RevJ v02345 c)
              (Function.update (star33RevI v02345 c) 3 e) : Module.End ℂ (ModelSpace ℂ)) *
          ∑ e' ∈ Finset.range (r - 1),
            if qAdm r (star33RevJ v01345 c {0, 1, 3}) (star33RevJ v01345 c {1, 2, 3}) e' ∧
                qAdm r (star33RevJ v01345 c {0, 1, 2}) (star33RevJ v01345 c {0, 2, 3}) e' then
              deltaKL (qE (-(Real.pi / r))) e' /
                  (thetaKL (qE (-(Real.pi / r))) (star33RevJ v01345 c {0, 1, 2}) (star33RevJ v01345 c {0, 2, 3}) e' *
                    thetaKL (qE (-(Real.pi / r))) (star33RevJ v01345 c {0, 1, 3}) (star33RevJ v01345 c {1, 2, 3})
                      e') *
                closedVal (net15j (aHalf (-(Real.pi / r))) (star33RevJ v12345 c)
                  (Function.update (star33RevI v12345 c) 3 e') : Module.End ℂ (ModelSpace ℂ)) *
                closedVal (net15j (aHalf (-(Real.pi / r))) (star33RevJ v01345 c)
                  (Function.update (Function.update (star33RevI v01345 c) 4 e') 3 e) : Module.End ℂ (ModelSpace ℂ))
            else 0
        else 0 := by
  obtain ⟨b₁, b₂, b₃, b₄, c₁, c₂, c₃, c₄⟩ := star33RevJ_legs c
  exact closedVal_net15jCut34_glue2_invflip_colours (Or.inr rfl) hr _ _ (fun _ => hc _) (fun _ => hc _) hTA
    h124 h014 h024 h012 h013 h123 h023 _ _ (fun _ => hc _) (fun _ => hc _) hTB b₁ b₂ b₃ b₄
    _ _ (fun _ => hc _) (fun _ => hc _) hTC c₁ c₂ c₃ c₄

end Lightlike.TV
