import Mathlib
import Lightlike.Diagram.BandCertJb1
import Lightlike.Diagram.BandCertJb2
import Lightlike.Diagram.BandRelabel
import Lightlike.TuraevViro.Star33JoinMirrorMap

/-!
# The joined band word of the 3-3 star and its mirror, through the certified chains

The joined band word `star33JBWord` (bands labelled by faces of `Fin 6`) is the certified drawing `jbWord` with its
natural-number labels read as faces (`jbDecode`), and its mirror relabelling `star33JBWordMirror` is `jbWord'` read
the same way (`star33JBWord_eq`, `star33JBWordMirror_eq`, by computation). The certificate hypothesis `CertHyp` holds
at every colouring within the level with the boundary triads (`certHyp_jb`): the triads of the certificates are the
eighteen boundary triads up to order (`BandTriangle.of_qAdm`), and every projector has at most `r - 2` strands
(`jwOk_root`). So the identity `Star33JBWordsAgree` needed for the mirror symmetry of the joined word reduces to the two
ends of the chains having the same closed value (`star33JBWordsAgree_of_ends`), and with it
`star33JoinBefore r (star33Mirror c) = star33JoinBefore r c` (`star33JoinBefore_mirror_of_ends`).
-/

open Finset Lightlike.TemperleyLieb

namespace Lightlike.TV

/-- The faces of `Fin 6` named by the band labels of the certified drawings (`0`: the empty face, unused). -/
def jbDecode : ℕ → Finset (Fin 6)
  | 1 => {0, 1, 3}
  | 2 => {0, 1, 4}
  | 3 => {0, 1, 5}
  | 4 => {0, 2, 3}
  | 5 => {0, 2, 4}
  | 6 => {0, 2, 5}
  | 7 => {0, 3, 4}
  | 8 => {0, 3, 5}
  | 9 => {0, 4, 5}
  | 10 => {1, 2, 3}
  | 11 => {1, 2, 4}
  | 12 => {1, 2, 5}
  | 13 => {1, 3, 4}
  | 14 => {1, 3, 5}
  | 15 => {1, 4, 5}
  | 16 => {2, 3, 4}
  | 17 => {2, 3, 5}
  | 18 => {2, 4, 5}
  | 19 => {0, 1, 3, 4}
  | 20 => {0, 1, 3, 5}
  | 21 => {0, 1, 4, 5}
  | 22 => {0, 2, 3, 4}
  | 23 => {0, 2, 3, 5}
  | 24 => {0, 2, 4, 5}
  | 25 => {1, 2, 3, 4}
  | 26 => {1, 2, 3, 5}
  | 27 => {1, 2, 4, 5}
  | _ => ∅

/-- Two generators with the same constructor, the same indices and equal labels, as a boolean; the labels are compared
by `decide`, so equal faces given by different lists of vertices compare equal. -/
def genSameB {L : Type*} [DecidableEq L] : BGenB L → BGenB L → Bool
  | .cup i a, .cup j b => i == j && decide (a = b)
  | .cap i, .cap j => i == j
  | .jw i, .jw j => i == j
  | .V i x y, .V j x' y' => i == j && decide (x = x') && decide (y = y')
  | .W i e, .W j e' => i == j && decide (e = e')
  | .X i d, .X j d' => i == j && d == d'
  | _, _ => false

lemma eq_of_genSameB {L : Type*} [DecidableEq L] {g h : BGenB L} (hb : genSameB g h = true) : g = h := by
  cases g <;> cases h <;> simp_all [genSameB]

/-- Two band words of the same length agreeing generator by generator (`genSameB`), as a boolean. -/
def wordSameB {L : Type*} [DecidableEq L] : BWord L → BWord L → Bool
  | [], [] => true
  | g :: w, h :: v => genSameB g h && wordSameB w v
  | _, _ => false

lemma eq_of_wordSameB {L : Type*} [DecidableEq L] {w v : BWord L} (hb : wordSameB w v = true) : w = v := by
  induction w generalizing v with
  | nil => cases v <;> simp_all [wordSameB]
  | cons g w ih =>
    cases v with
    | nil => simp [wordSameB] at hb
    | cons h v =>
      simp only [wordSameB, Bool.and_eq_true] at hb
      rw [eq_of_genSameB hb.1, ih hb.2]

theorem star33JBWord_eq : star33JBWord = jbWord.relabel jbDecode :=
  eq_of_wordSameB (by decide +kernel)

theorem star33JBWordMirror_eq : star33JBWordMirror = jbWord'.relabel jbDecode :=
  eq_of_wordSameB (by decide +kernel)

lemma BandTriangle.swap12 {x y c : ℕ} (h : BandTriangle x y c) : BandTriangle y x c := by
  obtain ⟨hp, h1, h2, h3⟩ := h
  exact ⟨by rwa [Nat.add_comm y x], by omega, by omega, by omega⟩

lemma BandTriangle.swap23 {x y c : ℕ} (h : BandTriangle x y c) : BandTriangle x c y := by
  obtain ⟨hp, h1, h2, h3⟩ := h
  exact ⟨by rwa [Nat.add_assoc, Nat.add_comm c y, ← Nat.add_assoc], by omega, by omega, by omega⟩

/-- All six orders of a triangle with parity. -/
lemma BandTriangle.perms {x y c : ℕ} (h : BandTriangle x y c) :
    BandTriangle x y c ∧ BandTriangle y x c ∧ BandTriangle x c y ∧ BandTriangle c x y ∧ BandTriangle y c x ∧
      BandTriangle c y x :=
  ⟨h, BandTriangle.swap12 h, BandTriangle.swap23 h, BandTriangle.swap12 (BandTriangle.swap23 h),
    BandTriangle.swap23 (BandTriangle.swap12 h), BandTriangle.swap12 (BandTriangle.swap23 (BandTriangle.swap12 h))⟩

/-- **The certificate hypothesis from the boundary triads**: at `q = e^{-iπ/r}`, every colouring within the level with
the boundary triads of the star satisfies `CertHyp` for the labels read as faces. -/
theorem certHyp_jb {r : ℕ} (hr : 2 ≤ r) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2)
    (hB : star33BeforeBdry r c) : CertHyp (aHalf (-(Real.pi / r))) (c ∘ jbDecode) jbCertT jbCertLs := by
  refine ⟨?_, fun ℓ _ => (aHalf_sq _) ▸ jwOk_root (Or.inr rfl) hr (by have := hc (jbDecode ℓ); simp only [Function.comp_apply]; omega)⟩
  rw [star33BeforeBdry_iff] at hB
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hB
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := BandTriangle.perms (BandTriangle.of_qAdm h1).1
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := BandTriangle.perms (BandTriangle.of_qAdm h2).1
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := BandTriangle.perms (BandTriangle.of_qAdm h3).1
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := BandTriangle.perms (BandTriangle.of_qAdm h4).1
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := BandTriangle.perms (BandTriangle.of_qAdm h5).1
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := BandTriangle.perms (BandTriangle.of_qAdm h6).1
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := BandTriangle.perms (BandTriangle.of_qAdm h7).1
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := BandTriangle.perms (BandTriangle.of_qAdm h8).1
  obtain ⟨j1, j2, j3, j4, j5, j6⟩ := BandTriangle.perms (BandTriangle.of_qAdm h9).1
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := BandTriangle.perms (BandTriangle.of_qAdm h10).1
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := BandTriangle.perms (BandTriangle.of_qAdm h11).1
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := BandTriangle.perms (BandTriangle.of_qAdm h12).1
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := BandTriangle.perms (BandTriangle.of_qAdm h13).1
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := BandTriangle.perms (BandTriangle.of_qAdm h14).1
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := BandTriangle.perms (BandTriangle.of_qAdm h15).1
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := BandTriangle.perms (BandTriangle.of_qAdm h16).1
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := BandTriangle.perms (BandTriangle.of_qAdm h17).1
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := BandTriangle.perms (BandTriangle.of_qAdm h18).1
  intro t ht
  simp only [jbCertT, List.mem_cons, List.mem_nil_iff, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Function.comp_apply, jbDecode]
  all_goals assumption

/-- **The band-word identity from the ends of the chains**: at a colouring within the level with the boundary triads,
the joined band word and its mirror have the same closed value as soon as the two ends `jbWordEnd`, `jbWordEnd'` do,
read at the same colouring. -/
theorem star33JBWordsAgree_of_ends {r : ℕ} (hr : 2 ≤ r) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2)
    (hB : star33BeforeBdry r c)
    (hends : closedVal (BWord.eval (aHalf (-(Real.pi / r))) (c ∘ jbDecode) jbWordEnd) =
      closedVal (BWord.eval (aHalf (-(Real.pi / r))) (c ∘ jbDecode) jbWordEnd')) :
    Star33JBWordsAgree r c := by
  have hH := certHyp_jb hr c hc hB
  unfold Star33JBWordsAgree
  rw [star33JBWord_eq, star33JBWordMirror_eq, BWord.eval_relabel (f := jbDecode) _ _ rfl,
    BWord.eval_relabel (f := jbDecode) _ _ rfl,
    eval_jbWord _ _ hH, eval_jbWord' _ _ hH, hends]

/-- **The mirror symmetry of the joined word before the 3-3 move, from the ends of the certified chains**: if, at
every colouring within the level with the boundary triads, the ends `jbWordEnd` and `jbWordEnd'` have the same closed
value (the drawing independence of the closed value for the two isomorphic labelled maps, `jbWordEnd_iso`), then
`star33JoinBefore r (star33Mirror c) = star33JoinBefore r c`. -/
theorem star33JoinBefore_mirror_of_ends (r : ℕ) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2)
    (hends : 2 ≤ r → star33BeforeBdry r c →
      closedVal (BWord.eval (aHalf (-(Real.pi / r))) (c ∘ jbDecode) jbWordEnd) =
        closedVal (BWord.eval (aHalf (-(Real.pi / r))) (c ∘ jbDecode) jbWordEnd')) :
    star33JoinBefore r (star33Mirror c) = star33JoinBefore r c := by
  by_cases hr : 2 ≤ r
  · exact star33JoinBefore_mirror_of_map r c hc fun hB => star33JBWordsAgree_of_ends hr c hc hB (hends hr hB)
  · unfold star33JoinBefore
    simp only [hr, false_and, ite_false]

end Lightlike.TV
