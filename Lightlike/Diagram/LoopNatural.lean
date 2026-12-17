import Lightlike.TemperleyLieb.HopfLink
import Lightlike.TemperleyLieb.CrossingCapMoving
import Lightlike.TemperleyLieb.Naturality
import Lightlike.TemperleyLieb.WordMembership
import Lightlike.TemperleyLieb.ShiftComm

/-!
# A coloured loop around a strand bundle slides through every Temperley–Lieb word

`loopOp a m c` is a loop of colour `c` around a bundle of `m` strands, with no projector on the bundle: `c` nested
cups to the right of the bundle, the projector `p_c` on their inner ends, the bundle passed under and back over them
(the monodromy `X(0; c, m) · X(0; m, c)`), and the caps. The Hopf operator `hopfOp a m c` is the same loop with `p_m`
on the bundle (`loopOp_mul_jwAt`).

The loop slides through any word `Z` from `n` to `m` strands: `loopOp a m c · Z = Z · loopOp a n c`
(`loopOp_mul_word`). The cups, the projector and the caps sit beyond the bundle, so a word carries them across
(`isTLWord_comm_sh'`); the two bundle crossings pass the word by the block passes (as `bundleX_mul_word_crossed` of
`Lightlike.Diagram.BlockPass` and `bundleX_mul_sh_of_word` of `Lightlike.TuraevViro.MidBandRect`, restated here on light
imports). This holds at every `q`; nothing is generic.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- **A loop of colour `c` around a bundle of `m` strands**, without a projector on the bundle. -/
noncomputable def loopOp (a : kˣ) (m c : ℕ) : Module.End k (ModelSpace k) :=
  nestCap (a ^ 2) m c * (bundleX (a : k) (eA a) 0 c m * bundleX (a : k) (eA a) 0 m c) * jwAt (a ^ 2) m c *
    nestCup (a ^ 2) m c

/-- A word carries an operator translated beyond its strands. -/
private lemma isTLWord_comm_sh' {q : kˣ} {n m : ℕ} {X : Module.End k (ModelSpace k)}
    (hX : IsTLWord q n m X) (Y : Module.End k (ModelSpace k)) : X * sh n Y = sh m Y * X := by
  induction hX with
  | one => rw [one_mul, mul_one]
  | @csub m X Z _ hZ ih => rw [mul_assoc, ih, ← mul_assoc, CSub_comm_sh_pred q hZ, mul_assoc]
  | @cup m X j _ hj ih => rw [mul_assoc, ih, ← mul_assoc, cupOp_comm_sh q hj, mul_assoc]
  | @cap m X j _ hj ih => rw [mul_assoc, ih, ← mul_assoc, capOp_comm_sh q hj, mul_assoc]

private lemma bundleX_mul_of_mem_crossed' (a : kˣ) (s : ℕ) {m : ℕ} {Z : Module.End k (ModelSpace k)}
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

/-- The right pass of a word: `X(0; m, s) · Z = sh_s Z · X(0; n, s)`. -/
private lemma bundleX_mul_word_crossed' (a : kˣ) (s : ℕ) {n m : ℕ} {Z : Module.End k (ModelSpace k)}
    (hZ : IsTLWord (a ^ 2) n m Z) :
    bundleX (a : k) (eA a) 0 m s * Z = sh s Z * bundleX (a : k) (eA a) 0 n s := by
  induction hZ with
  | one => rw [sh_one, mul_one, one_mul]
  | @csub m X W _ hW ih =>
    rw [sh_mul, ← mul_assoc, bundleX_mul_of_mem_crossed' a s hW, mul_assoc, ih, ← mul_assoc]
  | @cup m X j _ hj ih =>
    have e := bundleX_cup_crossed a 0 m hj s
    rw [zero_add, zero_add] at e
    rw [sh_mul, sh_cupOp, ← mul_assoc, e, show s + j = j + s by omega, mul_assoc, ih, ← mul_assoc]
  | @cap m X j _ hj ih =>
    have e := bundleX_cap_crossed a 0 m hj s
    rw [zero_add, zero_add] at e
    rw [sh_mul, sh_capOp, ← mul_assoc, e, show s + j = j + s by omega, mul_assoc, ih, ← mul_assoc]

private lemma bundleX_mul_sh_of_mem' (a : kˣ) (s : ℕ) {n : ℕ} {Z : Module.End k (ModelSpace k)}
    (hZ : Z ∈ CSub (a ^ 2) (n - 1)) :
    bundleX (a : k) (eA a) 0 s n * sh s Z = Z * bundleX (a : k) (eA a) 0 s n := by
  unfold CSub tlSub at hZ
  induction hZ using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    rw [sh_modelE]
    have h := bundleX_e_right (a := (a : k)) (e := eA a) a.ne_zero (isTL_eA a) 0 s n j (by omega)
    rw [zero_add, zero_add, add_comm s j] at h
    exact h
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, sh_smul, sh_one, mul_smul_comm, mul_one, smul_mul_assoc, one_mul]
  | add x y _ _ hx hy => rw [sh_add, mul_add, add_mul, hx, hy]
  | mul x y _ _ hx hy => rw [sh_mul, ← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]

private lemma cap_mul_bundleX_moving' (a : kˣ) (s : ℕ) {m j : ℕ} (hj : j ≤ m) :
    capOp (a ^ 2) j * bundleX (a : k) (eA a) 0 s (m + 2) =
      bundleX (a : k) (eA a) 0 s m * capOp (a ^ 2) (s + j) := by
  obtain ⟨u, rfl⟩ : ∃ u, m = j + u := ⟨m - j, by omega⟩
  have e1 : bundleX (a : k) (eA a) 0 s (j + u + 2) =
      bundleX (a : k) (eA a) (j + 2) s u * (bundleX (a : k) (eA a) j s 2 * bundleX (a : k) (eA a) 0 s j) := by
    rw [show j + u + 2 = j + (2 + u) by ring, bundleX_add_right, bundleX_add_right]
    try simp only [zero_add]
    rw [mul_assoc]
  have e2 : bundleX (a : k) (eA a) 0 s (j + u) = bundleX (a : k) (eA a) j s u * bundleX (a : k) (eA a) 0 s j := by
    rw [bundleX_add_right]
    try simp only [zero_add]
  have e3 : capOp (a ^ 2) j * bundleX (a : k) (eA a) j s 2 = capOp (a ^ 2) (j + s) := by
    have := nestCap_bundleX_moving (k := k) a j s 1 0
    simpa [nestCap, bundleX] using this
  have e4 := cap_bundleX_far (k := k) a j 0 s u
  simp only [add_zero] at e4
  rw [e1, ← mul_assoc, e4, mul_assoc, ← mul_assoc (capOp _ _), e3,
    cap_bundleX_near (k := k) a (s := 0) (m := s) (p := j + s) j (by omega), ← mul_assoc, ← e2, add_comm j s]

/-- The left pass of a word: `X(0; s, m) · sh_s Z = Z · X(0; s, n)`. -/
private lemma bundleX_mul_sh_of_word' (a : kˣ) (s : ℕ) {n m : ℕ} {Z : Module.End k (ModelSpace k)}
    (hZ : IsTLWord (a ^ 2) n m Z) :
    bundleX (a : k) (eA a) 0 s m * sh s Z = Z * bundleX (a : k) (eA a) 0 s n := by
  induction hZ with
  | one => rw [sh_one, mul_one, one_mul]
  | @csub m X W _ hW ih =>
    rw [sh_mul, ← mul_assoc, bundleX_mul_sh_of_mem' a s hW, mul_assoc, ih, ← mul_assoc]
  | @cup m X j _ hj ih =>
    rw [sh_mul, sh_cupOp, ← mul_assoc, show j + s = 0 + s + j by omega, bundleX_cup a 0 s m j hj, zero_add,
      mul_assoc, ih, ← mul_assoc]
  | @cap m X j _ hj ih =>
    rw [sh_mul, sh_capOp, ← mul_assoc, show j + s = s + j by omega, ← cap_mul_bundleX_moving' a s hj, mul_assoc, ih,
      ← mul_assoc]

lemma loopOp_eq_sh (a : kˣ) (m c : ℕ) :
    loopOp a m c = sh m (nestCap (a ^ 2) 0 c) * (bundleX (a : k) (eA a) 0 c m * bundleX (a : k) (eA a) 0 m c) *
      sh m (jwAt (a ^ 2) 0 c * nestCup (a ^ 2) 0 c) := by
  rw [loopOp, sh_mul, sh_nestCap, sh_jwAt, sh_nestCup]
  simp only [zero_add, mul_assoc]

/-- **The loop slides through a word**: for a word `Z` from `n` to `m` strands, `loopOp m c · Z = Z · loopOp n c`. -/
theorem loopOp_mul_word (a : kˣ) (c : ℕ) {n m : ℕ} {Z : Module.End k (ModelSpace k)} (hZ : IsTLWord (a ^ 2) n m Z) :
    loopOp a m c * Z = Z * loopOp a n c := by
  have hR := bundleX_mul_word_crossed' a c hZ
  have hL := bundleX_mul_sh_of_word' a c hZ
  rw [loopOp_eq_sh, loopOp_eq_sh]
  calc sh m (nestCap (a ^ 2) 0 c) * (bundleX (a : k) (eA a) 0 c m * bundleX (a : k) (eA a) 0 m c) *
        sh m (jwAt (a ^ 2) 0 c * nestCup (a ^ 2) 0 c) * Z
      = sh m (nestCap (a ^ 2) 0 c) * (bundleX (a : k) (eA a) 0 c m * (bundleX (a : k) (eA a) 0 m c * Z)) *
          sh n (jwAt (a ^ 2) 0 c * nestCup (a ^ 2) 0 c) := by
        rw [mul_assoc _ _ Z, ← isTLWord_comm_sh' hZ]; simp only [mul_assoc]
    _ = sh m (nestCap (a ^ 2) 0 c) * (bundleX (a : k) (eA a) 0 c m * sh c Z * bundleX (a : k) (eA a) 0 n c) *
          sh n (jwAt (a ^ 2) 0 c * nestCup (a ^ 2) 0 c) := by rw [hR]; simp only [mul_assoc]
    _ = sh m (nestCap (a ^ 2) 0 c) * Z * (bundleX (a : k) (eA a) 0 c n * bundleX (a : k) (eA a) 0 n c) *
          sh n (jwAt (a ^ 2) 0 c * nestCup (a ^ 2) 0 c) := by rw [hL]; simp only [mul_assoc]
    _ = Z * sh n (nestCap (a ^ 2) 0 c) * (bundleX (a : k) (eA a) 0 c n * bundleX (a : k) (eA a) 0 n c) *
          sh n (jwAt (a ^ 2) 0 c * nestCup (a ^ 2) 0 c) := by
        rw [← isTLWord_comm_sh' hZ]
    _ = Z * (sh n (nestCap (a ^ 2) 0 c) * (bundleX (a : k) (eA a) 0 c n * bundleX (a : k) (eA a) 0 n c) *
          sh n (jwAt (a ^ 2) 0 c * nestCup (a ^ 2) 0 c)) := by simp only [mul_assoc]

/-- **With the projector on the bundle, the loop is the Hopf operator**: `loopOp m c · p_m = hopfOp m c`. -/
theorem loopOp_mul_jwAt (a : kˣ) (m c : ℕ) : loopOp a m c * jwAt (a ^ 2) 0 m = hopfOp a m c := by
  have h1 : nestCup (a ^ 2) m c * jwAt (a ^ 2) 0 m = jwAt (a ^ 2) 0 m * nestCup (a ^ 2) m c := by
    have := isTLWord_comm_sh' (isTLWord_jwAt (a ^ 2) (s := 0) (n := m) (m := m) (by omega)) (nestCup (a ^ 2) 0 c)
    rw [sh_nestCup, zero_add] at this
    exact this.symm
  have h2 : jwAt (a ^ 2) m c * jwAt (a ^ 2) 0 m = jwAt (a ^ 2) 0 m * jwAt (a ^ 2) m c := by
    have := isTLWord_comm_sh' (isTLWord_jwAt (a ^ 2) (s := 0) (n := m) (m := m) (by omega)) (jwAt (a ^ 2) 0 c)
    rw [sh_jwAt, zero_add] at this
    exact this.symm
  rw [loopOp, hopfOp, Qab, mul_assoc _ (nestCup _ _ _), h1, ← mul_assoc, mul_assoc _ (jwAt _ m c), h2,
    ← mul_assoc]

end Lightlike.TemperleyLieb
