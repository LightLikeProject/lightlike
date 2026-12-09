import Mathlib
import Lightlike.TemperleyLieb.BandWord
import Lightlike.TemperleyLieb.WordMembership
import Lightlike.TuraevViro.MidBandRect
import Lightlike.TuraevViro.CraneYetterCrossRemove

/-!
# A band passes a whole sub-diagram

A band of `s` strands next to a part of a diagram that it crosses entirely, over all of it or under all of it, can be
moved from one side of that part to the other in one step, whatever the part contains: cups, caps, projectors,
vertices and crossings of its own. This file states that once, for every Temperley–Lieb word of the model and so for
every band word.

For a word `Z` from `n` to `m` strands (`IsTLWord`) and a band of `s` strands:

* on the right of `Z`, either crossing sense (`bundleX_mul_word_right`):
  `X_d(0; m, s) · Z = sh_s Z · X_d(0; n, s)`;
* on the left of `Z`, either crossing sense (`bundleX_mul_word_left`):
  `X_d(0; s, m) · sh_s Z = Z · X_d(0; s, n)`.

The left pass with the direct crossing is `bundleX_mul_sh_of_word`. The right pass with the direct crossing is proved
here by induction over the word (`bundleX_mul_word_crossed`: the generators of the subalgebra by `bundleX_e_left`,
cups by `bundleX_cup_crossed`, caps by `bundleX_cap_crossed`). The two inverse senses follow from these two by
cancelling crossings (`bundleX_inv_mul`, `bundleX_mul_inv`): a direct pass on one side is an inverse pass on the other
side. No braid relation between bundles is needed: a crossing inside the part is an element of the subalgebra.

For band words: `BWord.bandsFrom` and `BWord.evalFrom` run a band word from any list of bands, `BWord.AdmFrom` asks for
the triangle conditions at every vertex and equal colours at every cap, and then `BWord.isTLWord_evalFrom` makes the
word a Temperley–Lieb word, so the passes apply to it (`BWord.bundleX_evalFrom_right`, `BWord.bundleX_evalFrom_left`).

For: every isotopy of a network that moves a strand bundle over or under a part of it (a block pass); comparing two
drawings of one network that differ by rerouting bands in layers.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- The coefficient of the crossing of sense `d`: `a` for the direct crossing, `a⁻¹` for the inverse one. -/
def crossCoef (a : kˣ) (d : Bool) : k := if d then (a : k) else (a : k)⁻¹

@[simp] theorem crossCoef_true (a : kˣ) : crossCoef a true = (a : k) := rfl

@[simp] theorem crossCoef_false (a : kˣ) : crossCoef a false = (a : k)⁻¹ := rfl

/-- The crossing of the opposite sense cancels: `X_d(s; m, b) · X_{¬d}(s; b, m) = 1`. -/
theorem bundleX_crossCoef_cancel (a : kˣ) (d : Bool) (s m b : ℕ) :
    bundleX (crossCoef a d) (eA a) s m b * bundleX (crossCoef a (!d)) (eA a) s b m = 1 := by
  cases d
  · simpa using bundleX_inv_mul a s b m
  · simpa using bundleX_mul_inv a s m b

/-- **The right pass of a subalgebra element, direct crossing**: for `Z` in the subalgebra of the first `m` strands,
`X(0; m, s) · Z = sh_s Z · X(0; m, s)`. -/
theorem bundleX_mul_of_mem_crossed (a : kˣ) (s : ℕ) {m : ℕ} {Z : Module.End k (ModelSpace k)}
    (hZ : Z ∈ CSub (a ^ 2) (m - 1)) :
    bundleX (a : k) (eA a) 0 m s * Z = sh s Z * bundleX (a : k) (eA a) 0 m s := by
  unfold CSub tlSub at hZ
  induction hZ using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    rw [sh_modelE]
    exact bundleX_e_left (a := (a : k)) (e := eA a) a.ne_zero (isTL_eA a) 0 m (j := j) (Nat.zero_le _)
      (by omega) s
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, sh_smul, sh_one, mul_smul_comm, mul_one, smul_mul_assoc, one_mul]
  | add x y _ _ hx hy => rw [sh_add, mul_add, add_mul, hx, hy]
  | mul x y _ _ hx hy => rw [sh_mul, ← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]

/-- **The right pass of a word, direct crossing**: a band of `s` strands on the right of a word `Z` from `n` to `m`
strands, crossed by it with the direct crossing, moves from below the word to above it:
`X(0; m, s) · Z = sh_s Z · X(0; n, s)`. -/
theorem bundleX_mul_word_crossed (a : kˣ) (s : ℕ) {n m : ℕ} {Z : Module.End k (ModelSpace k)}
    (hZ : IsTLWord (a ^ 2) n m Z) :
    bundleX (a : k) (eA a) 0 m s * Z = sh s Z * bundleX (a : k) (eA a) 0 n s := by
  induction hZ with
  | one => rw [sh_one, mul_one, one_mul]
  | @csub m X W _ hW ih =>
    rw [sh_mul, ← mul_assoc, bundleX_mul_of_mem_crossed a s hW, mul_assoc, ih, ← mul_assoc]
  | @cup m X j _ hj ih =>
    have e := bundleX_cup_crossed a 0 m hj s
    rw [zero_add, zero_add] at e
    rw [sh_mul, sh_cupOp, ← mul_assoc, e, show s + j = j + s by omega, mul_assoc, ih, ← mul_assoc]
  | @cap m X j _ hj ih =>
    have e := bundleX_cap_crossed a 0 m hj s
    rw [zero_add, zero_add] at e
    rw [sh_mul, sh_capOp, ← mul_assoc, e, show s + j = j + s by omega, mul_assoc, ih, ← mul_assoc]

/-- **A band passes a word on its right, either crossing sense**: for a word `Z` from `n` to `m` strands,
`X_d(0; m, s) · Z = sh_s Z · X_d(0; n, s)`. -/
theorem bundleX_mul_word_right (a : kˣ) (d : Bool) (s : ℕ) {n m : ℕ} {Z : Module.End k (ModelSpace k)}
    (hZ : IsTLWord (a ^ 2) n m Z) :
    bundleX (crossCoef a d) (eA a) 0 m s * Z = sh s Z * bundleX (crossCoef a d) (eA a) 0 n s := by
  cases d
  · -- the inverse crossing on the right is the direct crossing on the left, inverted
    have L := bundleX_mul_sh_of_word a s hZ
    have c1 := bundleX_inv_mul (k := k) a 0 s m
    have c2 := bundleX_mul_inv (k := k) a 0 s n
    rw [crossCoef_false]
    calc bundleX ((a : k)⁻¹) (eA a) 0 m s * Z
        = bundleX ((a : k)⁻¹) (eA a) 0 m s * Z *
            (bundleX (a : k) (eA a) 0 s n * bundleX ((a : k)⁻¹) (eA a) 0 n s) := by rw [c2, mul_one]
      _ = bundleX ((a : k)⁻¹) (eA a) 0 m s * (Z * bundleX (a : k) (eA a) 0 s n) *
            bundleX ((a : k)⁻¹) (eA a) 0 n s := by simp only [mul_assoc]
      _ = bundleX ((a : k)⁻¹) (eA a) 0 m s * (bundleX (a : k) (eA a) 0 s m * sh s Z) *
            bundleX ((a : k)⁻¹) (eA a) 0 n s := by rw [L]
      _ = (bundleX ((a : k)⁻¹) (eA a) 0 m s * bundleX (a : k) (eA a) 0 s m) * sh s Z *
            bundleX ((a : k)⁻¹) (eA a) 0 n s := by simp only [mul_assoc]
      _ = sh s Z * bundleX ((a : k)⁻¹) (eA a) 0 n s := by rw [c1, one_mul]
  · rw [crossCoef_true]; exact bundleX_mul_word_crossed a s hZ

/-- **A band passes a word on its left, either crossing sense**: for a word `Z` from `n` to `m` strands,
`X_d(0; s, m) · sh_s Z = Z · X_d(0; s, n)`. -/
theorem bundleX_mul_word_left (a : kˣ) (d : Bool) (s : ℕ) {n m : ℕ} {Z : Module.End k (ModelSpace k)}
    (hZ : IsTLWord (a ^ 2) n m Z) :
    bundleX (crossCoef a d) (eA a) 0 s m * sh s Z = Z * bundleX (crossCoef a d) (eA a) 0 s n := by
  -- the pass on the left in sense `d` is the pass on the right in the opposite sense, inverted
  have R := bundleX_mul_word_right a (!d) s hZ
  have c1 := bundleX_crossCoef_cancel a d 0 s m
  have c2 := bundleX_crossCoef_cancel a (!d) 0 n s
  rw [Bool.not_not] at c2
  calc bundleX (crossCoef a d) (eA a) 0 s m * sh s Z
      = bundleX (crossCoef a d) (eA a) 0 s m * sh s Z *
          (bundleX (crossCoef a (!d)) (eA a) 0 n s * bundleX (crossCoef a d) (eA a) 0 s n) := by
        rw [c2, mul_one]
    _ = bundleX (crossCoef a d) (eA a) 0 s m * (sh s Z * bundleX (crossCoef a (!d)) (eA a) 0 n s) *
          bundleX (crossCoef a d) (eA a) 0 s n := by simp only [mul_assoc]
    _ = bundleX (crossCoef a d) (eA a) 0 s m * (bundleX (crossCoef a (!d)) (eA a) 0 m s * Z) *
          bundleX (crossCoef a d) (eA a) 0 s n := by rw [R]
    _ = (bundleX (crossCoef a d) (eA a) 0 s m * bundleX (crossCoef a (!d)) (eA a) 0 m s) * Z *
          bundleX (crossCoef a d) (eA a) 0 s n := by simp only [mul_assoc]
    _ = Z * bundleX (crossCoef a d) (eA a) 0 s n := by rw [c1, one_mul]

/-! ### Band words from any bands -/

variable {L : Type*} [Inhabited L]

/-- The bands after a band word applied to the bands `bs` (the head acts last). -/
def BWord.bandsFrom (bs : List L) : BWord L → Option (List L)
  | [] => some bs
  | g :: w => (BWord.bandsFrom bs w).bind g.bands

theorem BWord.bands_eq_bandsFrom (w : BWord L) : BWord.bands w = BWord.bandsFrom [] w := by
  induction w with
  | nil => rfl
  | cons g w ih => simp only [BWord.bands, BWord.bandsFrom, ih]

/-- The operator of a band word applied to the bands `bs`: each generator on the bands below it. -/
noncomputable def BWord.evalFrom (a : kˣ) (ν : L → ℕ) (bs : List L) : BWord L → Module.End k (ModelSpace k)
  | [] => 1
  | g :: w => ((BWord.bandsFrom bs w).map fun bs' => g.op a ν bs').getD 0 * BWord.evalFrom a ν bs w

theorem BWord.eval_eq_evalFrom (a : kˣ) (ν : L → ℕ) (w : BWord L) :
    BWord.eval a ν w = BWord.evalFrom a ν [] w := by
  induction w with
  | nil => rfl
  | cons g w ih => simp only [BWord.eval, BWord.evalFrom, ih, BWord.bands_eq_bandsFrom]

/-- **The bands after an appended word**: `u` acts first, then `w` from the bands `u` ends on. -/
theorem BWord.bandsFrom_append (bs : List L) (w u : BWord L) :
    BWord.bandsFrom bs (w ++ u) = (BWord.bandsFrom bs u).bind fun bs' => BWord.bandsFrom bs' w := by
  induction w with
  | nil => simp [BWord.bandsFrom]
  | cons g w ih => simp only [List.cons_append, BWord.bandsFrom, ih, Option.bind_assoc]

/-- **The operator of an appended word is the product**: when `u` runs from the bands `bs` to `bs'`,
`evalFrom bs (w ++ u) = evalFrom bs' w * evalFrom bs u` (the head acts last). -/
theorem BWord.evalFrom_append (a : kˣ) (ν : L → ℕ) {bs bs' : List L} (w : BWord L) {u : BWord L}
    (h : BWord.bandsFrom bs u = some bs') :
    BWord.evalFrom a ν bs (w ++ u) = BWord.evalFrom a ν bs' w * BWord.evalFrom a ν bs u := by
  induction w with
  | nil => simp [BWord.evalFrom]
  | cons g w ih =>
    simp only [List.cons_append, BWord.evalFrom, ih, BWord.bandsFrom_append, h, Option.bind_some, mul_assoc]

/-- The operator of an appended closed-from-nothing word: `eval (w ++ u) = evalFrom bs' w * eval u` when `u` ends on
the bands `bs'`. -/
theorem BWord.eval_append (a : kˣ) (ν : L → ℕ) {bs' : List L} (w : BWord L) {u : BWord L}
    (h : BWord.bands u = some bs') :
    BWord.eval a ν (w ++ u) = BWord.evalFrom a ν bs' w * BWord.eval a ν u := by
  rw [BWord.bands_eq_bandsFrom] at h
  rw [BWord.eval_eq_evalFrom, BWord.eval_eq_evalFrom, BWord.evalFrom_append a ν w h]

/-- The number of strands of the bands `bs`. -/
def bandStrands (ν : L → ℕ) (bs : List L) : ℕ := (bs.map ν).sum

/-- The conditions under which a generator on the bands `bs` is a Temperley–Lieb word: equal colours at a cap, and
the triangle conditions (with parity) at a vertex `V` (band `i` splits into `x`, `y`) and a dual vertex `W` (bands `i`,
`i + 1` fuse into `e`). -/
def BGenB.Adm (ν : L → ℕ) (bs : List L) : BGenB L → Prop
  | .cap i => ν (bs.getD i default) = ν (bs.getD (i + 1) default)
  | .V i x y => ∃ f, f ≤ ν x ∧ f ≤ ν y ∧ ν (bs.getD i default) + 2 * f = ν x + ν y
  | .W i e => ∃ f, f ≤ ν (bs.getD i default) ∧ f ≤ ν (bs.getD (i + 1) default) ∧
      ν e + 2 * f = ν (bs.getD i default) + ν (bs.getD (i + 1) default)
  | _ => True

/-- Every generator of a band word run from the bands `bs` satisfies its conditions (`BGenB.Adm`). -/
def BWord.AdmFrom (ν : L → ℕ) (bs : List L) : BWord L → Prop
  | [] => True
  | g :: w => BWord.AdmFrom ν bs w ∧ ∀ bs', BWord.bandsFrom bs w = some bs' → g.Adm ν bs'

omit [Inhabited L] in
lemma bandStrands_eq (ν : L → ℕ) (bs : List L) (i : ℕ) :
    bandStrands ν bs = strandsBelow ν bs i + ((bs.drop i).map ν).sum := by
  unfold bandStrands strandsBelow
  conv_lhs => rw [← List.take_append_drop i bs]
  rw [List.map_append, List.sum_append]

lemma sum_drop_eq (ν : L → ℕ) (bs : List L) {i : ℕ} (h : i < bs.length) :
    ((bs.drop i).map ν).sum = ν (bs.getD i default) + ((bs.drop (i + 1)).map ν).sum := by
  rw [List.drop_eq_getElem_cons h, List.getD_eq_getElem _ _ h, List.map_cons, List.sum_cons]

omit [Inhabited L] in
lemma strands_take_append (ν : L → ℕ) (bs : List L) (i : ℕ) (l : List L) (j : ℕ) :
    bandStrands ν (bs.take i ++ l ++ bs.drop j) =
      strandsBelow ν bs i + (l.map ν).sum + ((bs.drop j).map ν).sum := by
  simp only [bandStrands, strandsBelow, List.map_append, List.sum_append]

/-- **A generator satisfying its conditions is a Temperley–Lieb word** from the strands of its input bands to those of
its output bands. -/
theorem BGenB.isTLWord_op (a : kˣ) (ν : L → ℕ) {bs bs' : List L} (g : BGenB L) (h : g.bands bs = some bs')
    (hadm : g.Adm ν bs) : IsTLWord (a ^ 2) (bandStrands ν bs) (bandStrands ν bs') (g.op a ν bs) := by
  cases g with
  | cup i ℓ =>
    simp only [BGenB.bands] at h
    split_ifs at h with hi
    cases h
    have hT := bandStrands_eq ν bs i
    simp only [BGenB.op]
    convert isTLWord_nestCup (a ^ 2) (l := strandsBelow ν bs i) (m := bandStrands ν bs) (by omega) (ν ℓ) using 2
    rw [strands_take_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  | cap i =>
    simp only [BGenB.bands] at h
    split_ifs at h with hi
    cases h
    simp only [BGenB.Adm] at hadm
    have hT := bandStrands_eq ν bs i
    have h1 := sum_drop_eq ν bs (i := i) (by omega)
    have h2 := sum_drop_eq ν bs (i := i + 1) (by omega)
    rw [show i + 1 + 1 = i + 2 by omega] at h2
    simp only [BGenB.op]
    convert isTLWord_nestCap (a ^ 2) (l := strandsBelow ν bs i)
      (m := strandsBelow ν bs i + ((bs.drop (i + 2)).map ν).sum) (by omega) (ν (bs.getD i default)) using 2
    · omega
    · rw [← List.append_nil (bs.take i), strands_take_append]
      simp
  | jw i =>
    simp only [BGenB.bands] at h
    split_ifs at h with hi
    cases h
    have hT := bandStrands_eq ν bs i
    have h1 := sum_drop_eq ν bs hi
    exact isTLWord_jwAt (a ^ 2) (by omega)
  | V i x y =>
    simp only [BGenB.bands] at h
    split_ifs at h with hi
    cases h
    obtain ⟨f, hfx, hfy, hf⟩ := hadm
    have hT := bandStrands_eq ν bs i
    have h1 := sum_drop_eq ν bs hi
    have hf' : (ν x + ν y - ν (bs.getD i default)) / 2 = f := by omega
    simp only [BGenB.op, hf']
    convert isTLWord_sh_Vop (a ^ 2) (p := strandsBelow ν bs i) (m := bandStrands ν bs) hfx hfy (by omega) using 2
    rw [strands_take_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  | W i e =>
    simp only [BGenB.bands] at h
    split_ifs at h with hi
    cases h
    obtain ⟨f, hfx, hfy, hf⟩ := hadm
    have hT := bandStrands_eq ν bs i
    have h1 := sum_drop_eq ν bs (i := i) (by omega)
    have h2 := sum_drop_eq ν bs (i := i + 1) (by omega)
    rw [show i + 1 + 1 = i + 2 by omega] at h2
    have hf' : (ν (bs.getD i default) + ν (bs.getD (i + 1) default) - ν e) / 2 = f := by omega
    simp only [BGenB.op, hf']
    convert isTLWord_sh_Wop (a ^ 2) (p := strandsBelow ν bs i)
      (m := strandsBelow ν bs i + ν e + ((bs.drop (i + 2)).map ν).sum) hfx hfy (by omega) using 2
    · omega
    · rw [strands_take_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
  | X i d =>
    simp only [BGenB.bands] at h
    split_ifs at h with hi
    cases h
    have hT := bandStrands_eq ν bs i
    have h1 := sum_drop_eq ν bs (i := i) (by omega)
    have h2 := sum_drop_eq ν bs (i := i + 1) (by omega)
    rw [show i + 1 + 1 = i + 2 by omega] at h2
    simp only [BGenB.op]
    have e : bandStrands ν (bs.take i ++ [bs.getD (i + 1) (bs.getD i default), bs.getD i default] ++
        bs.drop (i + 2)) = bandStrands ν bs := by
      have g1 : bs.getD (i + 1) (bs.getD i default) = bs.getD (i + 1) default := by
        rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi]
      rw [strands_take_append, g1]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
    rw [e]
    exact isTLWord_of_mem (bundleX_eA_mem (N := bandStrands ν bs - 1) a (if d then (a : k) else (a : k)⁻¹)
      (strandsBelow ν bs i) (ν (bs.getD i default)) (ν (bs.getD (i + 1) default)) (by omega))

/-- **A band word satisfying its conditions is a Temperley–Lieb word** from the strands of the bands it starts on to
the strands of the bands it ends on. -/
theorem BWord.isTLWord_evalFrom (a : kˣ) (ν : L → ℕ) (bs : List L) :
    ∀ (w : BWord L) {bs' : List L}, BWord.bandsFrom bs w = some bs' → BWord.AdmFrom ν bs w →
      IsTLWord (a ^ 2) (bandStrands ν bs) (bandStrands ν bs') (BWord.evalFrom a ν bs w)
  | [], bs', h, _ => by
    simp only [BWord.bandsFrom, Option.some.injEq] at h
    subst h
    exact IsTLWord.one _
  | g :: w, bs'', h, hadm => by
    simp only [BWord.bandsFrom] at h
    obtain ⟨bs', h1, h2⟩ := Option.bind_eq_some_iff.mp h
    simp only [BWord.evalFrom, h1, Option.map_some, Option.getD_some]
    exact (g.isTLWord_op a ν h2 (hadm.2 bs' h1)).mul (BWord.isTLWord_evalFrom a ν bs w h1 hadm.1)

/-- **A band passes a whole band word on its right** (block pass), either crossing sense: a band of `s` strands on the
right of a band word `w` from the bands `bs` to the bands `bs'`, crossing all of it with the crossing of sense `d`,
moves from below `w` to above it. -/
theorem BWord.bundleX_evalFrom_right (a : kˣ) (d : Bool) (ν : L → ℕ) {bs bs' : List L} {w : BWord L}
    (h : BWord.bandsFrom bs w = some bs') (hadm : BWord.AdmFrom ν bs w) (s : ℕ) :
    bundleX (crossCoef a d) (eA a) 0 (bandStrands ν bs') s * BWord.evalFrom a ν bs w =
      sh s (BWord.evalFrom a ν bs w) * bundleX (crossCoef a d) (eA a) 0 (bandStrands ν bs) s :=
  bundleX_mul_word_right a d s (BWord.isTLWord_evalFrom a ν bs w h hadm)

/-- **A band passes a whole band word on its left** (block pass), either crossing sense: a band of `s` strands on the
left of a band word `w` from the bands `bs` to the bands `bs'`, crossing all of it with the crossing of sense `d`. -/
theorem BWord.bundleX_evalFrom_left (a : kˣ) (d : Bool) (ν : L → ℕ) {bs bs' : List L} {w : BWord L}
    (h : BWord.bandsFrom bs w = some bs') (hadm : BWord.AdmFrom ν bs w) (s : ℕ) :
    bundleX (crossCoef a d) (eA a) 0 s (bandStrands ν bs') * sh s (BWord.evalFrom a ν bs w) =
      BWord.evalFrom a ν bs w * bundleX (crossCoef a d) (eA a) 0 s (bandStrands ν bs) :=
  bundleX_mul_word_left a d s (BWord.isTLWord_evalFrom a ν bs w h hadm)

/-- Non-vacuity: a cup closed by its cap passes a band of three strands on its right. -/
example (a : kˣ) :
    bundleX (crossCoef a true) (eA a) 0 0 3 * BWord.evalFrom a (fun _ : ℕ => 2) [] [.cap 0, .cup 0 0] =
      sh 3 (BWord.evalFrom a (fun _ : ℕ => 2) [] [.cap 0, .cup 0 0]) *
        bundleX (crossCoef a true) (eA a) 0 0 3 :=
  BWord.bundleX_evalFrom_right a true _ (bs' := []) (by decide)
    (by simp [BWord.AdmFrom, BWord.bandsFrom, BGenB.Adm, BGenB.bands]) 3

end Lightlike.TemperleyLieb
