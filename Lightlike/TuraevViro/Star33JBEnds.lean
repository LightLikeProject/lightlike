import Mathlib
import Lightlike.TemperleyLieb.BandRunCert
import Lightlike.TuraevViro.Star33JBCert

/-!
# The ends of the certified chains of the 3-3 star have the same closed value

The two ends `jbWordEnd`, `jbWordEnd'` of the certified chains of the joined band word and its mirror are two drawings
of one band network: their boxes correspond (the generator `j'` of `jbWordEnd'` is the box `jbEndNm j'` of
`jbWordEnd`) and their wirings at one strand per band agree, which the kernel checks (`jbWordEnd_bandRunCert`). By the
soundness of the band-run certificate (`closedVal_eval_eq_of_bandRunCert`) they have the same closed value at every
colouring within the level with the boundary triads (`star33JBEnds`), where the widths are admissible by the triads of
the certificates (`certHyp_jb`). This discharges the hypothesis of `star33JoinBefore_mirror_of_ends`:
`star33JoinBefore r (star33Mirror c) = star33JoinBefore r c` (`star33JoinBefore_mirror`).
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

/-- For each box of `jbWordEnd`, in the order of application, the generator of `jbWordEnd'` holding the same box
(`1000 + j` for the bends `j`, which have no box). -/
def jbEndBoxMap : List ℕ :=
  [1000, 1001, 1002, 1003, 45, 27, 40, 59, 1008, 1009, 22, 17, 1012, 1013, 1014, 8, 1016, 1017, 1018, 1019, 56, 77,
    69, 83, 1024, 80, 1026, 11, 5, 1029, 1030, 1031, 1032, 1033, 74, 63, 1036, 67, 1038, 13, 1040, 53, 34, 1043, 1044,
    31, 37, 1047, 1048, 1049]

/-- The names of the generators of `jbWordEnd'`: a box is named by the box of `jbWordEnd` it holds, a bend gets a
fresh name. -/
def jbEndNm (j : ℕ) : ℕ := if j ∈ jbEndBoxMap then jbEndBoxMap.idxOf j else 1000 + j

/-- **The band-run certificate of the two ends**, checked by the kernel. -/
theorem jbWordEnd_bandRunCert : bandRunCert jbWordEnd jbWordEnd' jbEndNm = true := by
  set_option maxRecDepth 100000 in decide +kernel

/-- Every triad of a word is a triad of the certificates, possibly with its two legs swapped. -/
private lemma triads_mem {w : BWord ℕ}
    (h : (BWord.triads w).all (fun t => decide (t ∈ jbCertT) || decide ((t.2.1, t.1, t.2.2) ∈ jbCertT)) = true)
    {t : ℕ × ℕ × ℕ} (ht : t ∈ BWord.triads w) : t ∈ jbCertT ∨ (t.2.1, t.1, t.2.2) ∈ jbCertT := by
  have := List.all_eq_true.1 h t ht
  simpa using this

/-- Admissible widths of a word whose caps match and whose triads are those of the certificates up to the order of
the legs, at widths satisfying the certificate hypothesis. -/
private lemma widthAdm_of_certHyp {k : Type*} [Field k] {a : kˣ} {ν : ℕ → ℕ} (hH : CertHyp a ν jbCertT jbCertLs)
    {w : BWord ℕ} (hc : BWord.capsMatch w = true)
    (h : (BWord.triads w).all (fun t => decide (t ∈ jbCertT) || decide ((t.2.1, t.1, t.2.2) ∈ jbCertT)) = true) :
    BWord.WidthAdm ν w :=
  BWord.widthAdm_of_triads ν w hc fun t ht =>
    (triads_mem h ht).elim (hH.tri t) fun h' => BandTriangle.swap12 (hH.tri _ h')

/-- **The two ends of the certified chains have the same closed value** at every colouring within the level with
the boundary triads. -/
theorem star33JBEnds (r : ℕ) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2) (hr : 2 ≤ r)
    (hB : star33BeforeBdry r c) :
    closedVal (BWord.eval (aHalf (-(Real.pi / r))) (c ∘ jbDecode) jbWordEnd) =
      closedVal (BWord.eval (aHalf (-(Real.pi / r))) (c ∘ jbDecode) jbWordEnd') :=
  have hH := certHyp_jb hr c hc hB
  closedVal_eval_eq_of_bandRunCert _ _ jbWordEnd_bandRunCert
    (widthAdm_of_certHyp hH (by decide +kernel) (by decide +kernel))
    (widthAdm_of_certHyp hH (by decide +kernel) (by decide +kernel))

/-- **The mirror symmetry of the joined word before the 3-3 move**: `star33JoinBefore r (star33Mirror c) =
star33JoinBefore r c` for every colouring within the level. -/
theorem star33JoinBefore_mirror (r : ℕ) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2) :
    star33JoinBefore r (star33Mirror c) = star33JoinBefore r c :=
  star33JoinBefore_mirror_of_ends r c hc fun hr hB => star33JBEnds r c hc hr hB

end Lightlike.TV
