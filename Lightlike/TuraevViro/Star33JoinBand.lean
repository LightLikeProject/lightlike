import Lightlike.TuraevViro.Star33BeforeGateVanish
import Lightlike.TemperleyLieb.BandReflect
import Lightlike.Diagram.BlockPass
import Lightlike.TemperleyLieb.RainbowCross
import Lightlike.Diagram.BandRelabel

/-!
# The joined word of the 3-3 star before the move as a band word

The gated closed value `star33JoinBefore r c` (`Star33BeforeJoinSum.lean`) is the closed value of the operator word
`star33DumbTW r c * sh s (Qab x y) * star33DumbBW r c`. This file writes that word as a band word
`star33JBWord : BWord (Finset (Fin 6))` whose bands are labelled by the faces of the star (`BandWord.lean`), and proves
that it evaluates to the operator word at the colouring `c` itself (`star33JoinWord_eq_eval`), and at the mirror
colouring `star33Mirror c` to the band word with every label `F` replaced by `F.image Fin.rev`
(`star33JoinWord_mirror_eq_eval`). Both use the band word only through `BWord.eval`; the drawing is the one of the
Lean word, generator by generator:

* the state of the guest `01235` (`cut1RState0W`, inverse crossings) and the costate of the guest `01234`
  (`cut1RState0W`, direct crossings) are one generic band word `star33StateWord` (`eval_star33StateWord`);
* the mirrored state of the guest `01234` inside the costate is the same word seen from behind
  (`BWord.reflectOp_eval`, `BandReflect.lean`);
* the rainbow cap over four bands and the projector pairs `Qab` are band caps and band projectors.

The generic pieces take any label maps; the word of the star instantiates them with the labels
`revJ (locCol v c) F = c (star33Lab v F)` of the three 4-simplices.
-/

open Finset Lightlike.TemperleyLieb

namespace Lightlike.TV

section generic

variable {k : Type*} [Field k] {L : Type*} [Inhabited L]

omit [Inhabited L] in
lemma eA_eq_modelE (a : kˣ) : (eA a : ℕ → Module.End k (ModelSpace k)) = modelE (a ^ 2) := rfl

/-- The state `cut1RState0W` as a band word: faces labelled by `f`, tetrahedra by `t`, crossings of sense `d`. It
ends on the bands `f 024, f 124, f 123, f 134, f 034, f 023`. -/
def star33StateWord (f : Finset (Fin 5) → L) (t : Fin 5 → L) (d : Bool) : BWord L :=
  [.cap 2, .V 1 (f {1, 2, 4}) (f {0, 1, 4}), .W 1 (t 3), .cup 0 (f {0, 2, 4}), .X 2 d, .X 3 d, .cap 4,
    .V 1 (f {0, 1, 4}) (f {1, 3, 4}), .V 4 (f {0, 1, 3}) (f {1, 2, 3}), .W 1 (t 2), .W 5 (t 4), .cup 2 (f {0, 3, 4}),
    .cup 1 (f {0, 1, 3}), .cup 2 (f {0, 2, 3}), .cup 0 (f {0, 1, 2})]

lemma bands_star33StateWord (f : Finset (Fin 5) → L) (t : Fin 5 → L) (d : Bool) :
    BWord.bands (star33StateWord f t d) =
      some [f {0, 2, 4}, f {1, 2, 4}, f {1, 2, 3}, f {1, 3, 4}, f {0, 3, 4}, f {0, 2, 3}] := by
  simp [star33StateWord, BWord.bands, BGenB.bands]

/-- **The state of a guest as a band word**: `star33StateWord` evaluates to `cut1RState0W` at `q = a²`, crossing
coefficient `a` (direct) or `a⁻¹` (inverse). -/
theorem eval_star33StateWord (a : kˣ) (ν : L → ℕ) (f : Finset (Fin 5) → L) (t : Fin 5 → L) (d : Bool) :
    BWord.eval a ν (star33StateWord f t d) =
      cut1RState0W (fun F => ν (f F)) (fun m => ν (t m)) (a ^ 2) (if d then (a : k) else (a : k)⁻¹) := by
  simp only [star33StateWord, cut1RState0W, cut1RStateBotW]
  simp [BWord.eval, BWord.bands, BGenB.bands, BGenB.op, strandsBelow, eA_eq_modelE, mul_assoc]
  simp only [two_mul, add_assoc]
  ac_rfl

/-- The costate `cut01DumbTW` as a band word on the six bands `star33TWIn`: the host labelled by `fH`, `tH`, its
guest by `fC`, `tC`; the mirrored guest state is `star33StateWord fC tC true` seen from behind, translated by three
bands. All crossings direct. -/
def star33TWWord (fH : Finset (Fin 5) → L) (tH : Fin 5 → L) (fC : Finset (Fin 5) → L) (tC : Fin 5 → L) : BWord L :=
  [.cap 0, .cap 2, .cap 1, .cap 2, .V 5 (fH {0, 1, 2}) (fH {0, 2, 3}), .V 1 (fH {0, 1, 3}) (fH {0, 3, 4}), .W 4 (tH 4),
    .W 1 (tH 2), .cup 4 (fH {0, 1, 3}), .X 3 true, .X 2 true, .cap 0, .V 1 (fH {0, 2, 4}) (fH {0, 1, 2}), .jw 5, .jw 6,
    .jw 3, .jw 4, .cap 5, .cap 6, .cap 7, .cap 8, .cap 7, .V 8 (fC {0, 1, 4}) (fC {1, 2, 4}), .W 8 (tC 3),
    .cup 9 (fC {0, 2, 4}), .X 5 true, .X 4 true, .cap 5, .V 8 (fC {1, 3, 4}) (fC {0, 1, 4}),
    .V 4 (fC {1, 2, 3}) (fC {0, 1, 3}), .W 7 (tC 2), .W 4 (tC 4), .cup 7 (fC {0, 3, 4}), .cup 6 (fC {0, 1, 3}),
    .cup 3 (fC {0, 2, 3}), .cup 3 (fC {0, 1, 2}), .jw 3, .W 1 (tH 3), .cup 2 (fH {0, 1, 4}), .cup 1 (fH {1, 2, 4}),
    .jw 0, .jw 1]

/-- The bands the costate `star33TWWord` closes. -/
def star33TWIn (fH : Finset (Fin 5) → L) (fC : Finset (Fin 5) → L) : List L :=
  [fH {0, 2, 4}, fC {1, 2, 4}, fC {1, 2, 3}, fC {1, 3, 4}, fH {0, 3, 4}, fH {0, 2, 3}]

lemma bandsFrom_star33TWWord (fH : Finset (Fin 5) → L) (tH : Fin 5 → L) (fC : Finset (Fin 5) → L)
    (tC : Fin 5 → L) : BWord.bandsFrom (star33TWIn fH fC) (star33TWWord fH tH fC tC) = some [] := by
  simp [star33TWWord, star33TWIn, BWord.bandsFrom, BGenB.bands]

/-- **The costate of the dumbbell as a band word**: on the bands `star33TWIn`, `star33TWWord` evaluates to
`cut01DumbTW` at `q = a²`, crossing coefficient `a`, when the guest's legs `024, 023, 034` have the widths of the host's
`124, 123, 134` and the guest state fits (for its mirror image, `BWord.reflectOp_eval`). -/
theorem evalFrom_star33TWWord (a : kˣ) (ν : L → ℕ) (fH : Finset (Fin 5) → L) (tH : Fin 5 → L)
    (fC : Finset (Fin 5) → L) (tC : Fin 5 → L) (e₁ : ν (fC {0, 2, 4}) = ν (fH {1, 2, 4}))
    (e₃ : ν (fC {0, 2, 3}) = ν (fH {1, 2, 3})) (e₄ : ν (fC {0, 3, 4}) = ν (fH {1, 3, 4}))
    (hfit : BWord.Fits a ν (star33StateWord fC tC true)) :
    BWord.evalFrom a ν (star33TWIn fH fC) (star33TWWord fH tH fC tC) =
      cut01DumbTW a (a ^ 2) (a : k) (fun F => ν (fH F)) (fun m => ν (tH m)) (fun F => ν (fC F))
        (fun m => ν (tC m)) := by
  have hR := (BWord.reflectOp_eval (k := k) a ν (star33StateWord fC tC true) _
    (bands_star33StateWord fC tC true) hfit).2
  rw [eval_star33StateWord] at hR
  simp only [ite_true] at hR
  have hN : ν (fH {1, 2, 4}) + ν (fC {1, 2, 4}) + ν (fC {1, 2, 3}) + ν (fC {1, 3, 4}) +
      (ν (fH {1, 3, 4}) + ν (fH {1, 2, 3})) =
      ([fC {0, 2, 4}, fC {1, 2, 4}, fC {1, 2, 3}, fC {1, 3, 4}, fC {0, 3, 4}, fC {0, 2, 3}].map ν).sum := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e₁, e₃, e₄]; ring
  unfold cut01DumbTW
  rw [hN, hR, nestCap_add, nestCap_add, nestCap_add]
  simp only [net15jCutTop01, net15jCutTop3Up, host0E, bandCross, Qab]
  simp [star33TWWord, star33TWIn, star33StateWord, BWord.behind, BWord.evalFrom, BWord.bandsFrom, BWord.eval,
    BWord.bands, BGenB.behind, BGenB.bands, BGenB.op, strandsBelow, mul_assoc, sh_mul, sh_sh,
    sh_nestCup, sh_nestCap, sh_jwAt, sh_bundleX_add, e₁, e₃, e₄]
  simp only [eA_eq_modelE]
  repeat' (first | with_reducible rfl | omega | refine congrArg₂ HMul.hMul ?_ ?_ | congr 1)

end generic

section star

/-- The label of the face `F` of a 4-simplex `v` in the reversed labels: `revJ (locCol v c) F = c (star33Lab v F)`. -/
def star33Lab (v : Fin 5 → Fin 6) (F : Finset (Fin 5)) : Finset (Fin 6) := (F.map Fin.revPerm.toEmbedding).image v

/-- The label of the tetrahedron `m` of a 4-simplex `v` in the reversed labels:
`revI (locTet v c) m = c (star33TetLab v m)`. -/
def star33TetLab (v : Fin 5 → Fin 6) (m : Fin 5) : Finset (Fin 6) := (Finset.univ.erase (Fin.rev m)).image v

lemma star33Lab_apply (v : Fin 5 → Fin 6) (c : Finset (Fin 6) → ℕ) (F : Finset (Fin 5)) :
    c (star33Lab v F) = revJ (locCol v c) F := rfl

lemma star33TetLab_apply (v : Fin 5 → Fin 6) (c : Finset (Fin 6) → ℕ) (m : Fin 5) :
    c (star33TetLab v m) = revI (locTet v c) m := rfl

/-- **The joined word of the 3-3 star before the move as a band word**, bands labelled by faces of `Fin 6`: the costate
of the host `01245` with its mirrored guest `01234` (`star33TWWord`), the projector pair on the bands `123`, `013`, and
the state of the guest `01235` with inverse crossings (`star33StateWord`). -/
def star33JBWord : BWord (Finset (Fin 6)) :=
  star33TWWord (star33Lab v01245) (star33TetLab v01245) (star33Lab v01234) (star33TetLab v01234) ++
    ([.jw 2, .jw 3] ++ star33StateWord (star33Lab v01235) (star33TetLab v01235) false)

lemma bands_star33JBWord_tail :
    BWord.bands ([.jw 2, .jw 3] ++ star33StateWord (star33Lab v01235) (star33TetLab v01235) false) =
      some (star33TWIn (star33Lab v01245) (star33Lab v01234)) := by
  simp only [List.cons_append, List.nil_append, BWord.bands, bands_star33StateWord]
  simp only [Option.bind_some, BGenB.bands]
  decide

/-- The closed band word `star33JBWord` leaves no band. -/
lemma bands_star33JBWord : BWord.bands star33JBWord = some [] := by
  rw [star33JBWord, BWord.bands_eq_bandsFrom, BWord.bandsFrom_append, ← BWord.bands_eq_bandsFrom,
    bands_star33JBWord_tail, Option.bind_some, bandsFrom_star33TWWord]

/-- The guest state `01234` of the costate fits every colouring within the level with its boundary triads. -/
lemma fits_star33StateWord_01234 {r : ℕ} (hr : 2 ≤ r) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2)
    (hB : star33BeforeBdry r c) :
    BWord.Fits (aHalf (-(Real.pi / r))) c (star33StateWord (star33Lab v01234) (star33TetLab v01234) true) := by
  refine BWord.fits_of_qAdm (Or.inr rfl) hr _ (aHalf_sq _) c _ (by decide) ?_ hc
  obtain ⟨-, -, h1, h2, h3, h4, h5, h6⟩ := hB
  simp [star33StateWord, BWord.triads, BWord.bands, BGenB.bands, BGenB.triads, star33Lab_apply,
    star33TetLab_apply]
  exact ⟨(qAdm_comm12 ..).1 h4, (qAdm_comm12 ..).1 h2, (qAdm_comm12 ..).1 h6, (qAdm_comm12 ..).1 h3,
    (qAdm_comm12 ..).1 h5, (qAdm_comm12 ..).1 h1⟩

/-- **The joined word of the 3-3 star before the move is the band word `star33JBWord`** at the colouring `c` itself,
`q = e^{-iπ/r}`, for every colouring within the level with its boundary triads (which make the mirrored guest state
fit, `BWord.reflectOp_eval`). -/
theorem star33JoinWord_eq_eval {r : ℕ} (hr : 2 ≤ r) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2)
    (hB : star33BeforeBdry r c) :
    star33DumbTW r c *
        sh (revJ (locCol v01245 c) {0, 2, 4} + c {0, 2, 3}) (Qab (qE (-(Real.pi / r))) (c {1, 2, 3}) (c {0, 1, 3})) *
        star33DumbBW r c =
      BWord.eval (aHalf (-(Real.pi / r))) c star33JBWord := by
  have e₁ : c (star33Lab v01234 {0, 2, 4}) = c (star33Lab v01245 {1, 2, 4}) := congrArg c (by decide)
  have e₃ : c (star33Lab v01234 {0, 2, 3}) = c (star33Lab v01245 {1, 2, 3}) := congrArg c (by decide)
  have e₄ : c (star33Lab v01234 {0, 3, 4}) = c (star33Lab v01245 {1, 3, 4}) := congrArg c (by decide)
  have hT := evalFrom_star33TWWord (aHalf (-(Real.pi / r))) c (star33Lab v01245) (star33TetLab v01245)
    (star33Lab v01234) (star33TetLab v01234) e₁ e₃ e₄ (fits_star33StateWord_01234 hr c hc hB)
  rw [star33JBWord, BWord.eval_append _ _ _ bands_star33JBWord_tail, hT, BWord.eval_append _ _ _
    (bands_star33StateWord _ _ _), eval_star33StateWord]
  have h023 : c (star33Lab v01235 {1, 2, 4}) = c {0, 2, 3} := congrArg c (by decide)
  have h123 : c (star33Lab v01235 {1, 2, 3}) = c {1, 2, 3} := congrArg c (by decide)
  have h013 : c (star33Lab v01235 {1, 3, 4}) = c {0, 1, 3} := congrArg c (by decide)
  have h025 : c (star33Lab v01235 {0, 2, 4}) = c (star33Lab v01245 {0, 2, 4}) := congrArg c (by decide)
  simp only [star33DumbTW, star33DumbBW, ← aHalf_sq, Qab, sh_mul, sh_jwAt, BWord.evalFrom, BWord.bandsFrom,
    BGenB.bands, BGenB.op, strandsBelow, Option.bind_some, Option.map_some, Option.getD_some, mul_assoc]
  simp only [← star33Lab_apply]
  simp [h023, h123, h013, h025, add_comm]
  refine congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) ?_ rfl))
  congr 1
  omega

/-- The joined word drawn for the mirror colouring: `star33JBWord` with every label `F` replaced by its mirror
`F.image Fin.rev`. -/
def star33JBWordMirror : BWord (Finset (Fin 6)) := star33JBWord.relabel fun F => F.image Fin.rev

/-- **The joined word at the mirror colouring is the relabelled band word**: at `star33Mirror c`, the operator word of
`star33JoinBefore` is `star33JBWordMirror` evaluated at `c`, for every colouring within the level with its boundary
triads. -/
theorem star33JoinWord_mirror_eq_eval {r : ℕ} (hr : 2 ≤ r) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2)
    (hB : star33BeforeBdry r c) :
    star33DumbTW r (star33Mirror c) *
        sh (revJ (locCol v01245 (star33Mirror c)) {0, 2, 4} + star33Mirror c {0, 2, 3})
          (Qab (qE (-(Real.pi / r))) (star33Mirror c {1, 2, 3}) (star33Mirror c {0, 1, 3})) *
        star33DumbBW r (star33Mirror c) =
      BWord.eval (aHalf (-(Real.pi / r))) c star33JBWordMirror := by
  rw [star33JoinWord_eq_eval hr _ (star33Mirror_le hc) ((star33BeforeBdry_mirror r c).2 hB), star33JBWordMirror,
    BWord.eval_relabel _ _ (by decide)]
  rfl

/-- The mirrored word leaves no band. -/
lemma bands_star33JBWordMirror : BWord.bands star33JBWordMirror = some [] := by
  rw [star33JBWordMirror, BWord.bands_relabel, bands_star33JBWord]
  rfl

end star

end Lightlike.TV
