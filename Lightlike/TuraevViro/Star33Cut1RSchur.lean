import Lightlike.TuraevViro.ModelFlipCut
import Lightlike.TemperleyLieb.ReflectionQ
import Lightlike.TemperleyLieb.CrossingRotate
import Lightlike.TemperleyLieb.RainbowBendCup
import Lightlike.TemperleyLieb.RainbowSlide
import Lightlike.TemperleyLieb.CrossingPushPlanar
import Lightlike.TemperleyLieb.CapShift
import Lightlike.TuraevViro.Star33Host1ReflQ
import Lightlike.TuraevViro.Star33InvertedCut
import Lightlike.TuraevViro.GlobalJoinSpherical

/-!
# The cut word at `1̂` as a word of generators

The cut word `net15jCut1RQ (a²) c J I` at `1̂` (`ModelFlipCut.lean`) is the evaluation of a list of generators
(`cut1RWord`, `net15jCut1RQ_eq_evalWordQ`), so that the reflection invariance of closed words
(`closedVal_evalWordQ_refl`) applies to it.

The left bend of a slot between two vertices (`closedVal_bend_left`): the closed value of `T · sh p (V · W) · B` is
the left closure of `W · M · V`, with `M` the slot bent to the left.

The reflected cut word is the host at `1̂` bent to the left (`wordRefl_cut1RWord`), so closed with a dumbbell of colour
`e` the cut word is the 15j network with `I 1 = e` (`mtr_Wop_net15jCut1RQ_Vop`), for any crossing coefficient of a
Temperley–Lieb family.
-/

open Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k]

/-- The generators of the cut word at `1̂`, in the order of the product. -/
def cut1RWord (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) : List Gen :=
  let j : Fin 5 → Fin 5 → Fin 5 → ℕ := fun x y z => J {x, y, z}
  let f012 := j 0 1 2; let f013 := j 0 1 3; let f014 := j 0 1 4; let f023 := j 0 2 3; let f024 := j 0 2 4
  let f034 := j 0 3 4; let f123 := j 1 2 3; let f124 := j 1 2 4; let f134 := j 1 3 4; let f234 := j 2 3 4
  let arms : ℕ → ℕ → ℕ → ℕ := fun x y c => (x + y - c) / 2
  let n := f234 + f024
  let p1 := f024 + I 3 + f014 + I 0
  [Gen.cap 0 n, Gen.cap n f024, Gen.cap (n + f024) f124, Gen.cap (n + f024 + 2 * f124) f234,
    Gen.cap (n + f024 + f124) f014,
    Gen.V (n + f024) f124 f014 (arms f124 f014 (I 3)), Gen.V (n + f024 + I 3 + f014) f124 f234 (arms f124 f234 (I 0)),
    Gen.cup (n + p1) n,
    Gen.W (n + f024) f024 f012 (arms f024 f012 (I 3)), Gen.W (n + 2 * f024 + f012 + f014) f123 f134 (arms f123 f134 (I 0)),
    Gen.cup n f024,
    Gen.X (n + f012 + f014) f134 f123, Gen.X (n + f012 + f014 + f134) f034 f123,
    Gen.cap (n + f012 + f014 + f134 + f034) f013,
    Gen.V (n + f012) f014 f134 (arms f014 f134 (I 2)), Gen.V (n + f012 + I 2 + f034 + f013) f013 f123 (arms f013 f123 (I 4)),
    Gen.W (n + f012) f013 f034 (arms f013 f034 (I 2)),
    Gen.W (n + f012 + 2 * f013 + 2 * f034) f012 f023 (arms f012 f023 (I 4)),
    Gen.cup (n + f012 + f013) f034, Gen.cup (n + f012) f013, Gen.cup (n + 2 * f012) f023, Gen.cup n f012]

/-- **The cut word at `1̂` is the evaluation of its generators.** -/
theorem net15jCut1RQ_eq_evalWordQ (a : kˣ) (c : k) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ) :
    (net15jCut1RQ (a ^ 2) c J I : Module.End k (ModelSpace k)) = evalWordQ a c (cut1RWord J I) := by
  simp only [net15jCut1RQ, cut1RWord, evalWordQ, List.map, List.prod_cons, List.prod_nil, mul_one, Gen.evalQ,
    mul_assoc]
  rfl

/-- A generator translated by `t` strands. -/
def genShift (t : ℕ) : Gen → Gen
  | Gen.cup l i => Gen.cup (l + t) i
  | Gen.cap l i => Gen.cap (l + t) i
  | Gen.V p x y f => Gen.V (p + t) x y f
  | Gen.W p x y f => Gen.W (p + t) x y f
  | Gen.X s m n => Gen.X (s + t) m n

lemma sh_bundleX_at (a : kˣ) (c : k) (t s m n : ℕ) :
    sh t (bundleX c (eA a) s m n : Module.End k (ModelSpace k)) = bundleX c (eA a) (s + t) m n := by
  rw [← sh_bundleX_gen a c s m n, sh_sh, sh_bundleX_gen, add_comm t s]

lemma evalQ_shift (a : kˣ) (c : k) (t : ℕ) (g : Gen) :
    Gen.evalQ (k := k) a c (genShift t g) = sh t (Gen.evalQ a c g) := by
  cases g with
  | cup l i => simp only [genShift, Gen.evalQ, sh_nestCup]
  | cap l i => simp only [genShift, Gen.evalQ, sh_nestCap]
  | V p x y f => simp only [genShift, Gen.evalQ, sh_sh, add_comm t p]
  | W p x y f => simp only [genShift, Gen.evalQ, sh_sh, add_comm t p]
  | X s m n => simp only [genShift, Gen.evalQ, sh_bundleX_at]

/-- **A translated word is the translate of its evaluation.** -/
theorem evalWordQ_shift (a : kˣ) (c : k) (t : ℕ) : ∀ L : List Gen,
    evalWordQ (k := k) a c (L.map (genShift t)) = sh t (evalWordQ a c L)
  | [] => by simp [evalWordQ, sh_one]
  | g :: L => by
    have ih := evalWordQ_shift a c t L
    simp only [evalWordQ] at ih ⊢
    simp only [List.map_cons, List.prod_cons]
    rw [evalQ_shift, ih, sh_mul]

/-- **Opening a closed word at a band.** For a state `B` creating `w + n` strands at the left end, the closed value
of `Tp * B` is the left closure of the word opened at the last `n` strands of `B`. -/
theorem closedVal_eq_left_open (q : kˣ) {w n : ℕ} {Tp B : Module.End k (ModelSpace k)} (hB : IsCreation (w + n) B) :
    closedVal (nestCap q 0 n * sh n (sh n Tp * nestCap q (n + w) n * sh n B * nestCup q 0 n) * nestCup q 0 n) =
      closedVal (Tp * B) := by
  simp only [sh_mul, sh_sh, sh_nestCap, sh_nestCup, zero_add, mul_assoc]
  have k1 : ∀ Z : Module.End k (ModelSpace k), nestCap q 0 n * (sh (n + n) Tp * Z) = Tp * (nestCap q 0 n * Z) :=
    fun Z => by
      have := nestCap_comm_sh (k := k) q (s := 0) (le_refl 0) Tp n
      rw [sh_zero_left, zero_add] at this
      rw [← two_mul]; exact push_aux this Z
  have k2 : ∀ Z : Module.End k (ModelSpace k), nestCap q 0 n * (nestCap q (n + w + n) n * Z) =
      nestCap q w n * (nestCap q 0 n * Z) := fun Z => by
    have := nestCap_comm_sh (k := k) q (s := w) (Nat.zero_le w) (nestCap q 0 n) n
    rw [sh_nestCap, sh_nestCap, zero_add, zero_add, show w + 2 * n = n + w + n by ring] at this
    exact push_aux this Z
  have k3 : ∀ Z : Module.End k (ModelSpace k), nestCap q 0 n * (sh (n + n) B * Z) = B * (nestCap q 0 n * Z) :=
    fun Z => by
      have := nestCap_comm_sh (k := k) q (s := 0) (le_refl 0) B n
      rw [sh_zero_left, zero_add] at this
      rw [← two_mul]; exact push_aux this Z
  have k5 : B * nestCup q 0 n = nestCup q (w + n) n * B := by
    rw [hB, sh_nestCup, zero_add]
  rw [k1, k2, k3, snake_right q (show n = 0 + n by ring), k5, snake_right q rfl]

/-- An operator translated past `p` strands of the base and the opened band of `l` strands moves to the input of
the opened word. -/
theorem open_mul_sh_eq (q : kˣ) {p l : ℕ} {T B : Module.End k (ModelSpace k)} (hB : IsCreation (p + l) B)
    (Z : Module.End k (ModelSpace k)) :
    sh l (T * sh p Z) * nestCap q (l + p) l * sh l B * nestCup q 0 l =
      sh l T * nestCap q (l + p) l * sh l B * nestCup q 0 l * Z := by
  have c1 : sh (l + p) Z * nestCap q (l + p) l = nestCap q (l + p) l * sh (l + p + 2 * l) Z :=
    (nestCap_comm_sh (k := k) q (le_refl (l + p)) Z l).symm
  have c2 : sh l B * sh (2 * l) Z = sh (l + p + 2 * l) Z * sh l B := by
    have := congrArg (sh l) (hB (sh l Z))
    rwa [sh_mul, sh_mul, sh_sh, sh_sh, sh_sh, show l + l = 2 * l by ring,
      show l + (p + l) + l = l + p + 2 * l by ring] at this
  have c3 : nestCup q 0 l * Z = sh (2 * l) Z * nestCup q 0 l := by
    have := nestCup_comm_sh (k := k) q (le_refl 0) Z l
    rwa [sh_zero_left, zero_add] at this
  rw [sh_mul, sh_sh, mul_assoc (sh l T), c1]
  simp only [mul_assoc]
  rw [c3, ← mul_assoc (sh l B) (sh (2 * l) Z), c2, mul_assoc]

/-- **Rotating a dual vertex around the left closure.** For `Y` from `e = x + y - 2 i` strands to `x + y`, the left
closure of `Y · W(x,y;i)` on `x + y` strands is the left closure of `W(x,y;i) · Y` on `e` strands. -/
theorem closedVal_left_mul_Wop_rot (q : kˣ) {x y i : ℕ} (hix : i ≤ x) (hiy : i ≤ y)
    (hd : ∀ j, j < max x y → chebD (loopVal q) j ≠ 0)
    (hde : ∀ j, j < x + y - 2 * i → chebD (loopVal q) j ≠ 0) (Y : Module.End k (ModelSpace k)) :
    closedVal (nestCap q 0 (x + y) * sh (x + y) (Y * Wop q x y i) * nestCup q 0 (x + y)) =
      closedVal (nestCap q 0 (x + y - 2 * i) * sh (x + y - 2 * i) (Wop q x y i * Y) *
        nestCup q 0 (x + y - 2 * i)) := by
  have b1 := sh_Wop_mul_nestCup_bend (k := k) q hix hiy hd hde
  have b2 := nestCap_mul_sh_Wop_bend (k := k) q hix hiy hd hde
  have c := Vop_comm_sh (k := k) q hiy hix Y
  rw [show y + x - 2 * i = x + y - 2 * i by omega, add_comm y x] at c
  rw [sh_mul, sh_mul, mul_assoc, mul_assoc, b1, ← mul_assoc (sh (x + y) Y), ← c, mul_assoc, mul_assoc,
    ← mul_assoc (nestCap q 0 (x + y)), ← b2]
  simp only [mul_assoc]

/-- **The left bend of a slot.** Let `B` create `p + l` strands at the left end (`l = x + y`) and `T` be any operator.
The closed value of `T · sh p (V · W(x,y;i)) · B` is the left closure on `e = x + y - 2 i` strands of
`W(x,y;i) · M · V`, where `M = sh l T · nestCap (l + p) l · sh l B · nestCup 0 l` is the slot bent to the left (`u`
strands in, `l` out). The leg order of the dual vertex is kept. -/
theorem closedVal_bend_left_gen (q : kˣ) {p x y i l e : ℕ} (hl : x + y = l) (he : x + y - 2 * i = e)
    (hix : i ≤ x) (hiy : i ≤ y) (hd : ∀ j, j < max x y → chebD (loopVal q) j ≠ 0)
    (hde : ∀ j, j < e → chebD (loopVal q) j ≠ 0) {T B : Module.End k (ModelSpace k)}
    (hB : IsCreation (p + l) B) (V : Module.End k (ModelSpace k)) :
    closedVal (T * sh p (V * Wop q x y i) * B) =
      closedVal (nestCap q 0 e * sh e (Wop q x y i * (sh l T * nestCap q (l + p) l * sh l B * nestCup q 0 l) * V) *
        nestCup q 0 e) := by
  subst hl he
  rw [← closedVal_eq_left_open (k := k) q (w := p) (n := x + y) (Tp := T * sh p (V * Wop q x y i)) hB,
    open_mul_sh_eq q hB, ← mul_assoc, closedVal_left_mul_Wop_rot q hix hiy hd hde, mul_assoc (Wop q x y i)]

/-- **The left bend of a slot between two vertices**, with `V = V(u₁,u₂;j)`. -/
theorem closedVal_bend_left (q : kˣ) {p x y i u1 u2 j l e : ℕ} (hl : x + y = l) (he : x + y - 2 * i = e)
    (hix : i ≤ x) (hiy : i ≤ y) (hd : ∀ j, j < max x y → chebD (loopVal q) j ≠ 0)
    (hde : ∀ j, j < e → chebD (loopVal q) j ≠ 0) {T B : Module.End k (ModelSpace k)}
    (hB : IsCreation (p + l) B) :
    closedVal (T * sh p (Vop q u1 u2 j * Wop q x y i) * B) =
      closedVal (nestCap q 0 e * sh e (Wop q x y i * (sh l T * nestCap q (l + p) l * sh l B * nestCup q 0 l) *
        Vop q u1 u2 j) * nestCup q 0 e) :=
  closedVal_bend_left_gen q hl he hix hiy hd hde hB _

section schur

variable (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)

/-- Reflection commutes with translation. -/
lemma wordRefl_map_genShift (t : ℕ) (L : List Gen) : wordRefl (L.map (genShift t)) = (wordRefl L).map (genShift t) := by
  have h : Gen.refl ∘ genShift t = genShift t ∘ Gen.refl := by
    funext g; cases g <;> rfl
  simp only [wordRefl, List.map_map, h, List.map_reverse]

/-- **The reflected cut word at `1̂` is the host at `1̂` bent to the left**: the top part of the host and its bottom
part translated past the band `234 + 024`, the bottom part's band capped with the right half of a rainbow of that
width. -/
lemma wordRefl_cut1RWord :
    wordRefl (cut1RWord J I) =
      (host1TopWord J I).map (genShift (J {2, 3, 4} + J {0, 2, 4})) ++
        Gen.cap (J {2, 3, 4} + J {0, 2, 4} + (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0)) (J {2, 3, 4} + J {0, 2, 4}) ::
          ((host1BotWord J I).map (genShift (J {2, 3, 4} + J {0, 2, 4})) ++
            [Gen.cup 0 (J {2, 3, 4} + J {0, 2, 4})]) := by
  simp [wordRefl, cut1RWord, host1TopWord, host1BotWord, Gen.refl, genShift]
  omega

/-- **The bottom part of the host at `1̂` creates its strands at the left end**, for any crossing coefficient. -/
theorem isCreation_host1Bot (a : kˣ) (c : k) (hT : Net15jAdmissible J I) :
    IsCreation (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0 + (J {2, 3, 4} + J {0, 2, 4}))
      (evalWordQ (k := k) a c (host1BotWord J I)) := by
  intro Y
  obtain ⟨-, -, -, -, -, -, -, -, t9, t10⟩ := hT
  obtain ⟨_, _, _⟩ := t9.arms; obtain ⟨_, _, _⟩ := t10.arms
  clear t9 t10
  have pU : ∀ {l i s : ℕ}, l ≤ s → ∀ Z : Module.End k (ModelSpace k),
      nestCup (a ^ 2) l i * (sh s Y * Z) = sh (s + 2 * i) Y * (nestCup (a ^ 2) l i * Z) :=
    fun h Z => pass_cup _ h Y Z
  have pW : ∀ {p x y f s : ℕ}, f ≤ x → f ≤ y → p + (x + y) ≤ s → ∀ Z : Module.End k (ModelSpace k),
      sh p (Wop (a ^ 2) x y f) * (sh s Y * Z) = sh (s - 2 * f) Y * (sh p (Wop (a ^ 2) x y f) * Z) :=
    fun hx hy h Z => pass_Wop _ hx hy h Y Z
  conv_lhs => rw [← sh_zero_left Y, ← mul_one (sh 0 Y)]
  simp only [host1BotWord, evalWordQ, List.map, List.prod_cons, List.prod_nil, Gen.evalQ, mul_assoc, one_mul]
  simp (disch := omega) only [pU, pW]
  simp only [mul_one]
  congr 2
  omega

/-- **The Schur value of the cut word at `1̂`**: closed with the dumbbell of colour `e`
(`W(034, 023; j)` above, `V(234, 024; i)` below), the cut word at `1̂` with crossing coefficient `c` of a
Temperley–Lieb family is the 15j network with crossing coefficient `c` and `I 1 = e`. -/
theorem mtr_Wop_net15jCut1RQ_Vop (a : kˣ) {c : k} (hTL : IsTL (-(c ^ 2 + c⁻¹ ^ 2)) (eA (k := k) a))
    (hT : Net15jAdmissible J I) {i j e : ℕ}
    (he : J {2, 3, 4} + J {0, 2, 4} - 2 * i = e) (he' : J {0, 3, 4} + J {0, 2, 3} - 2 * j = e)
    (hi1 : i ≤ J {2, 3, 4}) (hi2 : i ≤ J {0, 2, 4}) (hj1 : j ≤ J {0, 3, 4}) (hj2 : j ≤ J {0, 2, 3})
    (hd : ∀ m, m < max (J {2, 3, 4}) (J {0, 2, 4}) → chebD (loopVal (a ^ 2)) m ≠ 0)
    (hde : ∀ m, m < e → chebD (loopVal (a ^ 2)) m ≠ 0) :
    mtr (a ^ 2) e (Wop (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) j * net15jCut1RQ (a ^ 2) c J I *
        Vop (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) i) =
      closedVal (net15jQ (a ^ 2) c J (Function.update I 1 e) : Module.End k (ModelSpace k)) := by
  -- the closed operator is a word from `e` strands to `e` strands
  have hW : IsTLWord (a ^ 2) (J {0, 3, 4} + J {0, 2, 3}) e
      (Wop (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) j : Module.End k (ModelSpace k)) := by
    have := isTLWord_sh_Wop (k := k) (a ^ 2) (p := 0) (x := J {0, 3, 4}) (y := J {0, 2, 3}) (f := j) (m := e)
      hj1 hj2 (by omega)
    rw [sh_zero_left] at this
    exact this.cast_counts (by omega) rfl
  have hV : IsTLWord (a ^ 2) e (J {2, 3, 4} + J {0, 2, 4})
      (Vop (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) i : Module.End k (ModelSpace k)) := by
    have := isTLWord_sh_Vop (k := k) (a ^ 2) (p := 0) (x := J {2, 3, 4}) (y := J {0, 2, 4}) (f := i) (m := e)
      hi1 hi2 (by omega)
    rw [sh_zero_left] at this
    exact this.cast_counts rfl (by omega)
  have hX : IsTLWord (a ^ 2) (J {2, 3, 4} + J {0, 2, 4}) (J {0, 3, 4} + J {0, 2, 3})
      (net15jCut1RQ (a ^ 2) c J I : Module.End k (ModelSpace k)) :=
    (isTLWord_net15jCut1RQ J I (a ^ 2) c hT).cast_counts (add_comm _ _) rfl
  have hO := ((hW.mul hX).mul hV).mem_CSub
  -- the Markov trace is the closure on the left (sphericality)
  have hL : closedVal (nestCap (a ^ 2) 0 e * sh e (Wop (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) j *
      net15jCut1RQ (a ^ 2) c J I * Vop (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) i) * nestCup (a ^ 2) 0 e) =
      mtr (a ^ 2) e (Wop (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) j * net15jCut1RQ (a ^ 2) c J I *
        Vop (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) i) := by
    rcases Nat.eq_zero_or_pos e with h0 | hpos
    · rw [h0]; simp [mtr, nestCap, nestCup, sh_zero_left]
    · exact closedVal_left_eq_mtr_of_mem (a ^ 2) hpos hO
  rw [← hL]
  -- the closed word, and its reflection
  set L : List Gen := [Gen.cap 0 e, Gen.W e (J {0, 3, 4}) (J {0, 2, 3}) j] ++ (cut1RWord J I).map (genShift e) ++
    [Gen.V e (J {2, 3, 4}) (J {0, 2, 4}) i, Gen.cup 0 e] with hLdef
  have hLe : nestCap (a ^ 2) 0 e * sh e (Wop (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) j *
      net15jCut1RQ (a ^ 2) c J I * Vop (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) i) * nestCup (a ^ 2) 0 e =
      evalWordQ a c L := by
    rw [hLdef, evalWordQ_append, evalWordQ_append, evalWordQ_shift, ← net15jCut1RQ_eq_evalWordQ]
    simp only [evalWordQ, List.map, List.prod_cons, List.prod_nil, Gen.evalQ, sh_mul, mul_one, mul_assoc]
  have hwt : wordWt L = 0 := by
    obtain ⟨T4, T2, T4', T2', _, T0, T3, _, T0', T3'⟩ := hT
    have a1 := T4.arms.1; have a2 := T2.arms.1; have a3 := T4'.arms.1; have a4 := T2'.arms.1
    have a6 := T0.arms.1; have a7 := T3.arms.1; have a8 := T0'.arms.1; have a5 := T3'.arms.1
    simp only [hLdef, wordWt, cut1RWord, List.map_append, List.map, List.sum_append, List.sum_cons, List.sum_nil,
      genShift, Gen.wt]
    generalize (J {0, 1, 2} + J {0, 2, 3} - I 4) / 2 = b1 at *
    generalize (J {0, 1, 3} + J {0, 3, 4} - I 2) / 2 = b2 at *
    generalize (J {0, 1, 3} + J {1, 2, 3} - I 4) / 2 = b3 at *
    generalize (J {0, 1, 4} + J {1, 3, 4} - I 2) / 2 = b4 at *
    generalize (J {1, 2, 3} + J {1, 3, 4} - I 0) / 2 = b6 at *
    generalize (J {0, 2, 4} + J {0, 1, 2} - I 3) / 2 = b5 at *
    generalize (J {1, 2, 4} + J {2, 3, 4} - I 0) / 2 = b8 at *
    generalize (J {1, 2, 4} + J {0, 1, 4} - I 3) / 2 = b7 at *
    omega
  rw [hLe, ← closedVal_evalWordQ_refl a hTL hwt]
  have hR : evalWordQ (k := k) a c (wordRefl L) =
      nestCap (a ^ 2) 0 e * sh e (Wop (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) i *
        (sh (J {2, 3, 4} + J {0, 2, 4}) (evalWordQ a c (host1TopWord J I)) *
          nestCap (a ^ 2) (J {2, 3, 4} + J {0, 2, 4} + (J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0))
            (J {2, 3, 4} + J {0, 2, 4}) *
          sh (J {2, 3, 4} + J {0, 2, 4}) (evalWordQ a c (host1BotWord J I)) *
          nestCup (a ^ 2) 0 (J {2, 3, 4} + J {0, 2, 4})) *
        Vop (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) j) * nestCup (a ^ 2) 0 e := by
    have s1 : evalWordQ (k := k) a c (wordRefl [Gen.V e (J {2, 3, 4}) (J {0, 2, 4}) i, Gen.cup 0 e]) =
        nestCap (a ^ 2) 0 e * sh e (Wop (a ^ 2) (J {2, 3, 4}) (J {0, 2, 4}) i) := by
      simp [wordRefl, Gen.refl, evalWordQ, Gen.evalQ]
    have s2 : evalWordQ (k := k) a c (wordRefl [Gen.cap 0 e, Gen.W e (J {0, 3, 4}) (J {0, 2, 3}) j]) =
        sh e (Vop (a ^ 2) (J {0, 3, 4}) (J {0, 2, 3}) j) * nestCup (a ^ 2) 0 e := by
      simp [wordRefl, Gen.refl, evalWordQ, Gen.evalQ]
    have s3 : ∀ t : ℕ, evalWordQ (k := k) a c [Gen.cup 0 t] = nestCup (a ^ 2) 0 t := fun t => by
      simp [evalWordQ, Gen.evalQ]
    have cons : ∀ (g : Gen) (M : List Gen), evalWordQ (k := k) a c (g :: M) = g.evalQ a c * evalWordQ a c M :=
      fun g M => by simp [evalWordQ]
    rw [hLdef, wordRefl_append, wordRefl_append, wordRefl_map_genShift, wordRefl_cut1RWord, evalWordQ_append,
      evalWordQ_append, s1, s2, evalWordQ_shift, evalWordQ_append, cons, evalWordQ_append, evalWordQ_shift,
      evalWordQ_shift, s3]
    simp only [Gen.evalQ, sh_mul, mul_assoc]
  rw [hR, ← closedVal_bend_left (a ^ 2) (p := J {0, 2, 4} + I 3 + J {0, 1, 4} + I 0) rfl he hi1 hi2 hd hde
    (isCreation_host1Bot J I a c hT)]
  obtain ⟨_, _, _, _, _, t0t, t3t, _, _, _⟩ := hT
  have hi : i = (J {2, 3, 4} + J {0, 2, 4} - e) / 2 := by omega
  have hj : j = (J {0, 3, 4} + J {0, 2, 3} - e) / 2 := by omega
  rw [hi, hj, host1Q_Vop_mul_Wop a c J I e t0t t3t]

end schur

end Lightlike.TV
