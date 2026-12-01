import Mathlib
import Lightlike.TemperleyLieb.Gram
import Lightlike.TemperleyLieb.RainbowCross
import Lightlike.TemperleyLieb.ChannelFusion

/-!
# Words of the Temperley–Lieb model are Temperley–Lieb elements

A word of the model is a product of cups, caps and elements of the Temperley–Lieb subalgebras, each acting within the
strands present at its stage (`IsTLWord q n m X`: from `n` strands to `m` strands). A word from `n` strands to `n`
strands lies in the Temperley–Lieb subalgebra `C(n - 1)` on those strands (`IsTLWord.mem_CSub`).

The proof is a normal form. A cap at any position is the cap at the far right after a product of generators,
`cap_j = cap_m e_{m-1} ⋯ e_j` (`capOp_eq_mul`), and a cup at any position is a product of generators after the cup
at the far right, `cup_j = e_j ⋯ e_{m-1} cup_m` (`cupOp_eq_mul`). Pushing these through a word gives
`X = capsFar m d · Z · cupsFar n e` with `Z` in the subalgebra on `m + 2d = n + 2e` strands (`IsTLWord.normalForm`),
where `capsFar` and `cupsFar` are the caps and cups at the far right. For `m = n` the far caps and cups close against
each other one pair at a time, by the reduction of a cap and a cup around an element of the subalgebra
(`nestCap_mul_nestCup_mem_gen`).

Words are closed under products (`IsTLWord.mul`), translation (`IsTLWord.sh`) and scalars; the nests of cups and
caps, the projectors, the vertices `V`, `W` and the bundle crossings are words (`isTLWord_nestCup`,
`isTLWord_nestCap`, `isTLWord_jwAt`, `isTLWord_sh_Vop`, `isTLWord_sh_Wop`, `isTLWord_bundleX`). No condition on `q`
is needed.

## References

* L. H. Kauffman and S. Lins, *Temperley–Lieb recoupling theory and invariants of 3-manifolds*, Annals of Mathematics
  Studies 134, Princeton (1994), Chap. 2.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- **A word of the model** from `n` strands to `m` strands: a product of cups, caps and elements of the
Temperley–Lieb subalgebra on the strands present, built from the right. -/
inductive IsTLWord (q : kˣ) : ℕ → ℕ → Module.End k (ModelSpace k) → Prop
  | one (n : ℕ) : IsTLWord q n n 1
  | csub {n m : ℕ} {X Z : Module.End k (ModelSpace k)} :
      IsTLWord q n m X → Z ∈ CSub q (m - 1) → IsTLWord q n m (Z * X)
  | cup {n m : ℕ} {X : Module.End k (ModelSpace k)} (j : ℕ) :
      IsTLWord q n m X → j ≤ m → IsTLWord q n (m + 2) (cupOp q j * X)
  | cap {n m : ℕ} {X : Module.End k (ModelSpace k)} (j : ℕ) :
      IsTLWord q n (m + 2) X → j ≤ m → IsTLWord q n m (capOp q j * X)

/-- The caps at the far right: `d` caps taking `m + 2d` strands to `m`, the last pair first. -/
noncomputable def capsFar (q : kˣ) (m : ℕ) : ℕ → Module.End k (ModelSpace k)
  | 0 => 1
  | d + 1 => capsFar q m d * capOp q (m + 2 * d)

/-- The cups at the far right: `e` cups taking `n` strands to `n + 2e`, each at the right end. -/
noncomputable def cupsFar (q : kˣ) (n : ℕ) : ℕ → Module.End k (ModelSpace k)
  | 0 => 1
  | e + 1 => cupOp q (n + 2 * e) * cupsFar q n e

/-! ### Commutation with the far right -/

/-- An element of the subalgebra on `m` strands commutes with an operator translated beyond them. -/
theorem CSub_comm_sh_pred (q : kˣ) {m : ℕ} {Z : Module.End k (ModelSpace k)} (hZ : Z ∈ CSub q (m - 1))
    (Y : Module.End k (ModelSpace k)) : Z * sh m Y = sh m Y * Z := by
  unfold CSub tlSub at hZ
  induction hZ using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    exact modelE_comm_sh q (by omega) Y
  | algebraMap r => exact Algebra.commutes r (sh m Y)
  | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
  | mul x y _ _ hx hy => rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]

/-- The subalgebra on `m` strands is carried to the subalgebra on `m + p` strands by the translation. -/
theorem sh_mem_CSub (q : kˣ) {m : ℕ} (p : ℕ) {Z : Module.End k (ModelSpace k)} (hZ : Z ∈ CSub q (m - 1)) :
    sh p Z ∈ CSub q (m + p - 1) := by
  unfold CSub tlSub at hZ
  induction hZ using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    rw [sh_modelE]
    exact e_mem_tlSub (by omega)
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, sh_smul, sh_one]
    exact Subalgebra.smul_mem _ (Subalgebra.one_mem _) r
  | add x y _ _ hx hy => rw [sh_add]; exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => rw [sh_mul]; exact Subalgebra.mul_mem _ hx hy

theorem capsFar_eq_sh (q : kˣ) (m : ℕ) : ∀ d, capsFar q m d = sh m (capsFar q 0 d)
  | 0 => by simp [capsFar, sh_one]
  | d + 1 => by rw [capsFar, capsFar, sh_mul, ← capsFar_eq_sh q m d, sh_capOp, zero_add, add_comm]

/-- A cap just left of the far caps joins them. -/
theorem capOp_mul_capsFar (q : kˣ) (p : ℕ) : ∀ d, capOp q p * capsFar q (p + 2) d = capsFar q p (d + 1)
  | 0 => by simp [capsFar]
  | d + 1 => by
    rw [capsFar, ← mul_assoc, capOp_mul_capsFar q p d]
    conv_rhs => rw [capsFar]
    rw [show p + 2 + 2 * d = p + 2 * (d + 1) by ring]

/-- A cup at a position `j ≤ m` moves the far caps on `m` strands by two. -/
theorem cupOp_mul_capsFar (q : kˣ) {j m : ℕ} (hj : j ≤ m) (d : ℕ) :
    cupOp q j * capsFar q m d = capsFar q (m + 2) d * cupOp q j := by
  rw [capsFar_eq_sh q m, capsFar_eq_sh q (m + 2), cupOp_comm_sh q hj]

/-- A cap at a position `j ≤ m` is the far cap on `m + 2` strands after generators. -/
theorem capOp_eq_mul (q : kˣ) {j : ℕ} : ∀ m, j ≤ m →
    ∃ Y ∈ CSub q (m + 1), capOp q j = (capOp q m * Y : Module.End k (ModelSpace k)) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact ⟨1, Subalgebra.one_mem _, (mul_one _).symm⟩
  | succ m hjm ih =>
    obtain ⟨Y, hY, hYe⟩ := ih
    refine ⟨modelE q m * Y, Subalgebra.mul_mem _ (e_mem_tlSub (by omega)) (tlSub_mono (by omega) hY), ?_⟩
    rw [hYe, ← mul_assoc, cap_mul_e_pred]

/-- A cup at a position `j ≤ m` is generators after the far cup on `m` strands. -/
theorem cupOp_eq_mul (q : kˣ) {j : ℕ} : ∀ m, j ≤ m →
    ∃ Y ∈ CSub q (m + 1), cupOp q j = (Y * cupOp q m : Module.End k (ModelSpace k)) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact ⟨1, Subalgebra.one_mem _, (one_mul _).symm⟩
  | succ m hjm ih =>
    obtain ⟨Y, hY, hYe⟩ := ih
    refine ⟨Y * modelE q m, Subalgebra.mul_mem _ (tlSub_mono (by omega) hY) (e_mem_tlSub (by omega)), ?_⟩
    rw [hYe, mul_assoc, e_mul_cup_pred]

/-! ### The normal form -/

/-- **The normal form of a word**: the far caps, an element of the subalgebra, the far cups. -/
theorem IsTLWord.normalForm {q : kˣ} {n m : ℕ} {X : Module.End k (ModelSpace k)} (hX : IsTLWord q n m X) :
    ∃ d e M : ℕ, ∃ Z ∈ CSub q (M - 1), m + 2 * d = M ∧ n + 2 * e = M ∧
      X = capsFar q m d * Z * cupsFar q n e := by
  induction hX with
  | one => exact ⟨0, 0, n, 1, Subalgebra.one_mem _, by ring, by ring, by simp [capsFar, cupsFar]⟩
  | @csub m X Z' _ hZ' ih =>
    obtain ⟨d, e, M, Z, hZ, hm, hn, rfl⟩ := ih
    refine ⟨d, e, M, Z' * Z, Subalgebra.mul_mem _ (tlSub_mono (by omega) hZ') hZ, hm, hn, ?_⟩
    rw [capsFar_eq_sh q m, ← mul_assoc, ← mul_assoc, CSub_comm_sh_pred q hZ']
    simp only [mul_assoc]
  | @cup m X j _ hj ih =>
    obtain ⟨d, e, M, Z, hZ, hm, hn, rfl⟩ := ih
    obtain ⟨Y, hY, hYe⟩ := cupOp_eq_mul q M (show j ≤ M by omega)
    have hc : cupOp q M * Z = Z * cupOp q M := by
      rw [show (cupOp q M : Module.End k (ModelSpace k)) = sh M (cupOp q 0) by rw [sh_cupOp, zero_add]]
      exact (CSub_comm_sh_pred q hZ _).symm
    refine ⟨d, e + 1, M + 2, Y * Z, Subalgebra.mul_mem _ hY (tlSub_mono (by omega) hZ), by omega, by omega, ?_⟩
    rw [← mul_assoc, ← mul_assoc, cupOp_mul_capsFar q hj, mul_assoc (capsFar q (m + 2) d), hYe, mul_assoc Y, hc,
      cupsFar, show n + 2 * e = M by omega]
    simp only [mul_assoc]
  | @cap m X j _ hj ih =>
    obtain ⟨d, e, M, Z, hZ, hm, hn, rfl⟩ := ih
    obtain ⟨Y, hY, hYe⟩ := capOp_eq_mul q m hj
    have hY' : Y ∈ CSub q (m + 2 - 1) := by simpa using hY
    refine ⟨d + 1, e, M, Y * Z, Subalgebra.mul_mem _ (tlSub_mono (by omega) hY) hZ, by omega, hn, ?_⟩
    have hc : Y * capsFar q (m + 2) d = capsFar q (m + 2) d * Y := by
      rw [capsFar_eq_sh q (m + 2)]; exact CSub_comm_sh_pred q hY' _
    rw [hYe]
    calc capOp q m * Y * (capsFar q (m + 2) d * Z * cupsFar q n e)
        = capOp q m * (Y * capsFar q (m + 2) d) * Z * cupsFar q n e := by simp only [mul_assoc]
      _ = capOp q m * capsFar q (m + 2) d * (Y * Z) * cupsFar q n e := by rw [hc]; simp only [mul_assoc]
      _ = capsFar q m (d + 1) * (Y * Z) * cupsFar q n e := by rw [capOp_mul_capsFar]

/-- The far caps and cups around an element of the subalgebra close to an element of the subalgebra. -/
theorem capsFar_mul_cupsFar_mem (q : kˣ) (n : ℕ) : ∀ d {Z : Module.End k (ModelSpace k)},
    Z ∈ CSub q (n + 2 * d - 1) → capsFar q n d * Z * cupsFar q n d ∈ CSub q (n - 1)
  | 0, Z, hZ => by simpa [capsFar, cupsFar] using hZ
  | d + 1, Z, hZ => by
    have h1 := nestCap_mul_nestCup_mem_gen (k := k) q (n + 2 * d) (n + 2 * d) 1 (n + 2 * d + 1)
      (by rwa [show n + 2 * (d + 1) - 1 = n + 2 * d + 1 by omega] at hZ) (by omega) (by omega)
    simp only [nestCap, nestCup, one_mul, mul_one, add_zero] at h1
    rw [show n + 2 * d + 1 - 2 * 1 = n + 2 * d - 1 by omega] at h1
    have := capsFar_mul_cupsFar_mem q n d h1
    rw [capsFar, cupsFar]
    simpa only [mul_assoc] using this

/-- **A word from `n` strands to `n` strands is an element of the Temperley–Lieb subalgebra on them.** -/
theorem IsTLWord.mem_CSub {q : kˣ} {n : ℕ} {X : Module.End k (ModelSpace k)} (hX : IsTLWord q n n X) :
    X ∈ CSub q (n - 1) := by
  obtain ⟨d, e, M, Z, hZ, hm, hn, rfl⟩ := hX.normalForm
  obtain rfl : e = d := by omega
  subst hm
  exact capsFar_mul_cupsFar_mem q n e hZ

/-! ### Closure properties -/

/-- Words compose. -/
theorem IsTLWord.mul {q : kˣ} {n m p : ℕ} {X Y : Module.End k (ModelSpace k)} (hX : IsTLWord q m p X)
    (hY : IsTLWord q n m Y) : IsTLWord q n p (X * Y) := by
  induction hX with
  | one => rwa [one_mul]
  | csub _ hZ ih => rw [mul_assoc]; exact ih.csub hZ
  | cup j _ hj ih => rw [mul_assoc]; exact ih.cup j hj
  | cap j _ hj ih => rw [mul_assoc]; exact ih.cap j hj

/-- An element of the subalgebra on `m` strands is a word. -/
theorem isTLWord_of_mem {q : kˣ} {m : ℕ} {Z : Module.End k (ModelSpace k)} (hZ : Z ∈ CSub q (m - 1)) :
    IsTLWord q m m Z := by
  simpa using (IsTLWord.one (q := q) m).csub hZ

/-- A scalar multiple of a word is a word. -/
theorem IsTLWord.smul {q : kˣ} {n m : ℕ} {X : Module.End k (ModelSpace k)} (hX : IsTLWord q n m X) (c : k) :
    IsTLWord q n m (c • X) := by
  rw [Algebra.smul_def]
  exact hX.csub (Subalgebra.algebraMap_mem _ c)

/-- A cup is a word. -/
theorem isTLWord_cupOp (q : kˣ) {j m : ℕ} (hj : j ≤ m) : IsTLWord q m (m + 2) (cupOp q j) := by
  simpa using (IsTLWord.one (q := q) m).cup j hj

/-- A cap is a word. -/
theorem isTLWord_capOp (q : kˣ) {j m : ℕ} (hj : j ≤ m) : IsTLWord q (m + 2) m (capOp q j) := by
  simpa using (IsTLWord.one (q := q) (m + 2)).cap j hj

/-- The translate of a word is a word on the translated strands. -/
theorem IsTLWord.sh {q : kˣ} {n m : ℕ} {X : Module.End k (ModelSpace k)} (hX : IsTLWord q n m X) (p : ℕ) :
    IsTLWord q (n + p) (m + p) (Lightlike.TemperleyLieb.sh p X) := by
  induction hX with
  | one => rw [sh_one]; exact IsTLWord.one _
  | @csub m X Z _ hZ ih => rw [sh_mul]; exact ih.csub (sh_mem_CSub q p hZ)
  | @cup m X j _ hj ih =>
    rw [sh_mul, sh_cupOp, show m + 2 + p = m + p + 2 by ring]; exact ih.cup (j + p) (by omega)
  | @cap m X j _ hj ih =>
    rw [sh_mul, sh_capOp]
    exact (show IsTLWord q (n + p) (m + p + 2) _ by rwa [show m + p + 2 = m + 2 + p by ring]).cap (j + p) (by omega)

/-! ### Generators -/

/-- A nest of cups is a word. -/
theorem isTLWord_nestCup (q : kˣ) {l m : ℕ} (hl : l ≤ m) : ∀ i, IsTLWord q m (m + 2 * i) (nestCup q l i)
  | 0 => by simpa [nestCup] using IsTLWord.one (q := q) m
  | i + 1 => by
    rw [nestCup, show m + 2 * (i + 1) = m + 2 * i + 2 by ring]
    exact (isTLWord_nestCup q hl i).cup (l + i) (by omega)

/-- A nest of caps is a word. -/
theorem isTLWord_nestCap (q : kˣ) {l m : ℕ} (hl : l ≤ m) : ∀ i, IsTLWord q (m + 2 * i) m (nestCap q l i)
  | 0 => by simpa [nestCap] using IsTLWord.one (q := q) m
  | i + 1 => by
    rw [nestCap, show m + 2 * (i + 1) = m + 2 * i + 2 by ring]
    exact (isTLWord_nestCap q hl i).mul (isTLWord_capOp q (by omega))

/-- A projector is a word. -/
theorem isTLWord_jwAt (q : kˣ) {s n m : ℕ} (h : s + n ≤ m) : IsTLWord q m m (jwAt q s n) :=
  isTLWord_of_mem (tlSub_mono (by omega) (jwAt_mem q s n))

/-- **A translated vertex is a word**: `sh p V(x, y; f)` from `m` strands to `m + 2f`, for `p + (x + y - 2f) ≤ m`. -/
theorem isTLWord_sh_Vop (q : kˣ) {p x y f m : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) (h : p + (x + y - 2 * f) ≤ m) :
    IsTLWord q m (m + 2 * f) (Lightlike.TemperleyLieb.sh p (Vop q x y f)) := by
  unfold Vop Qab
  rw [sh_mul, sh_mul, sh_mul, sh_jwAt, sh_jwAt, sh_nestCup, sh_jwAt]
  have h1 : IsTLWord q (m + 2 * f) (m + 2 * f) (jwAt q (0 + p) x) := isTLWord_jwAt q (by omega)
  have h2 : IsTLWord q (m + 2 * f) (m + 2 * f) (jwAt q (x + p) y) := isTLWord_jwAt q (by omega)
  have h3 : IsTLWord q m (m + 2 * f) (nestCup q (x - f + p) f) := isTLWord_nestCup q (by omega) f
  have h4 : IsTLWord q m m (jwAt q (0 + p) (x + y - 2 * f)) := isTLWord_jwAt q (by omega)
  exact ((h1.mul h2).mul h3).mul h4

/-- **A translated dual vertex is a word**: `sh p W(x, y; f)` from `m + 2f` strands to `m`, for `p + (x + y) ≤ m + 2f`. -/
theorem isTLWord_sh_Wop (q : kˣ) {p x y f m : ℕ} (hfx : f ≤ x) (hfy : f ≤ y) (h : p + (x + y) ≤ m + 2 * f) :
    IsTLWord q (m + 2 * f) m (Lightlike.TemperleyLieb.sh p (Wop q x y f)) := by
  unfold Wop Qab
  rw [sh_mul, sh_mul, sh_mul, sh_jwAt, sh_nestCap, sh_jwAt, sh_jwAt]
  have h1 : IsTLWord q m m (jwAt q (0 + p) (x + y - 2 * f)) := isTLWord_jwAt q (by omega)
  have h2 : IsTLWord q (m + 2 * f) m (nestCap q (x - f + p) f) := isTLWord_nestCap q (by omega) f
  have h3 : IsTLWord q (m + 2 * f) (m + 2 * f) (jwAt q (0 + p) x) := isTLWord_jwAt q (by omega)
  have h4 : IsTLWord q (m + 2 * f) (m + 2 * f) (jwAt q (x + p) y) := isTLWord_jwAt q (by omega)
  exact (h1.mul h2).mul (h3.mul h4)

/-- A bundle crossing is a word. -/
theorem isTLWord_bundleX (a : kˣ) {s m' n' m : ℕ} (h : s + m' + n' ≤ m) :
    IsTLWord (a ^ 2) m m (bundleX (a : k) (eA a) s m' n') := by
  rcases Nat.eq_zero_or_pos m' with h0 | hpos
  · rw [h0, bundleX_zero_block]; exact IsTLWord.one m
  · exact isTLWord_of_mem (bundleX_mem a s m' n' (by omega) hpos)

end Lightlike.TemperleyLieb
