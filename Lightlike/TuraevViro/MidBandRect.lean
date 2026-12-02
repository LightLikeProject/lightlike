import Lightlike.TuraevViro.MidBandRoot
import Lightlike.TemperleyLieb.CrossingCapMoving
import Lightlike.TemperleyLieb.Naturality
import Lightlike.TuraevViro.CraneYetterNet15jMarkov

/-!
# A closed network is a trace on a band between legs of different widths

The rectangular form of `closedVal_mid_band_eq_mtr`: for a costate `T` on `s + m + t` strands, a state `B` on
`s + n + t` strands and a word `Z` from `n` to `m` strands, `⟨T · sh_s Z · B⟩ = tr_n (X · Z)` with one operator
`X : m → n` for every `Z` (`closedVal_mid_band_eq_mtr_rect`). The bundle crossing of the first `s` strands carries a
word of the moving block through, cups and caps included (`bundleX_mul_sh_of_word`), which replaces the square
naturality of `MidBandRoot`.

The band is taken in the order its legs have in the network the lemma is applied to. The band operator of a second
network therefore carries that network's leg order: using it as the cut word of a host at a different slot (a
cross-slot pair, such as the tetrahedron `0124` of `01245` at `4̂` against `01234` at `3̂`) needs the two legs of each
pair exchanged first.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- **A cap in the moving block passes the crossed block**: `cap_j X(0; s, m + 2) = X(0; s, m) cap_{s+j}` for
`j ≤ m`. -/
theorem cap_mul_bundleX_moving (a : kˣ) (s : ℕ) {m j : ℕ} (hj : j ≤ m) :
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

/-- **The bundle crossing of the first `s` strands carries a word of the next block to the front**: for a word
`Z : n → m`, `X(0; s, m) · sh_s Z = Z · X(0; s, n)`. -/
theorem bundleX_mul_sh_of_word (a : kˣ) (s : ℕ) {n m : ℕ} {Z : Module.End k (ModelSpace k)}
    (hZ : IsTLWord (a ^ 2) n m Z) :
    bundleX (a : k) (eA a) 0 s m * sh s Z = Z * bundleX (a : k) (eA a) 0 s n := by
  induction hZ with
  | one => rw [sh_one, mul_one, one_mul]
  | @csub m X W _ hW ih =>
    rw [sh_mul, ← mul_assoc, bundleX_mul_sh_of_mem a s hW, mul_assoc, ih, ← mul_assoc]
  | @cup m X j _ hj ih =>
    rw [sh_mul, sh_cupOp, ← mul_assoc, show j + s = 0 + s + j by omega, bundleX_cup a 0 s m j hj, zero_add,
      mul_assoc, ih, ← mul_assoc]
  | @cap m X j _ hj ih =>
    rw [sh_mul, sh_capOp, ← mul_assoc, show j + s = s + j by omega, ← cap_mul_bundleX_moving a s hj, mul_assoc, ih,
      ← mul_assoc]

/-- The band of a word translated by `s` is the word at the front conjugated by the bundle crossings. -/
theorem sh_word_eq_bundleX_conj (a : kˣ) (s : ℕ) {n m : ℕ} {Z : Module.End k (ModelSpace k)}
    (hZ : IsTLWord (a ^ 2) n m Z) :
    sh s Z = bundleX ((a : k)⁻¹) (eA a) 0 m s * Z * bundleX (a : k) (eA a) 0 s n := by
  rw [mul_assoc, ← bundleX_mul_sh_of_word a s hZ, ← mul_assoc, bundleX_inv_mul a 0 s m, one_mul]

/-- The operator of a closed network on a band from `m` to `n` strands. -/
noncomputable def midBandOpRect (a : kˣ) (s n m t : ℕ) (T B : Module.End k (ModelSpace k)) :
    Module.End k (ModelSpace k) :=
  nestCap (a ^ 2) n s * (bundleX (a : k) (eA a) 0 s n *
    (nestCap (a ^ 2) (s + n) t * (B * T) * nestCup (a ^ 2) (s + m) t) * bundleX ((a : k)⁻¹) (eA a) 0 m s) *
      nestCup (a ^ 2) m s

/-- **The rectangular band operator is a word** from `m` to `n` strands. -/
theorem midBandOpRect_word (a : kˣ) {s n m t : ℕ} {T B : Module.End k (ModelSpace k)}
    (hT : IsTLWord (a ^ 2) (s + m + t) 0 T) (hB : IsTLWord (a ^ 2) 0 (s + n + t) B) :
    IsTLWord (a ^ 2) m n (midBandOpRect a s n m t T B) := by
  have hu1 := isTLWord_nestCup (k := k) (a ^ 2) (l := s + m) (m := s + m) le_rfl t
  have hc1 := isTLWord_nestCap (k := k) (a ^ 2) (l := s + n) (m := s + n) le_rfl t
  have hBT := (hB.mul hT).widen t
  have hY : IsTLWord (a ^ 2) (s + m) (s + n) (nestCap (a ^ 2) (s + n) t * (B * T) * nestCup (a ^ 2) (s + m) t) :=
    (hc1.mul (hBT.cast_counts (by omega) (by omega))).mul hu1
  have hβ : IsTLWord (a ^ 2) (s + n) (s + n) (bundleX (a : k) (eA a) 0 s n) :=
    isTLWord_of_mem (bundleX_eA_mem a (a : k) 0 s n (by omega))
  have hβ' : IsTLWord (a ^ 2) (s + m) (s + m) (bundleX ((a : k)⁻¹) (eA a) 0 m s) :=
    isTLWord_of_mem (bundleX_eA_mem a ((a : k)⁻¹) 0 m s (by omega))
  have hu := isTLWord_nestCup (k := k) (a ^ 2) (l := m) (m := m) le_rfl s
  have hc := isTLWord_nestCap (k := k) (a ^ 2) (l := n) (m := n) le_rfl s
  exact (hc.mul ((((hβ.mul hY).mul hβ').widen s).cast_counts (by omega) (by omega))).mul hu

/-- **A closed network is a trace on a band between legs of different widths**: for a costate `T` on `s + m + t`
strands, a state `B` on `s + n + t` strands (words, `q = a²`) and a word `Z` from `n ≥ 1` to `m ≥ 1` strands,
`⟨T · sh_s Z · B⟩ = tr_n (X · Z)` with `X = midBandOpRect a s n m t T B`. -/
theorem closedVal_mid_band_eq_mtr_rect (a : kˣ) {s n m t : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {T B Z : Module.End k (ModelSpace k)} (hT : IsTLWord (a ^ 2) (s + m + t) 0 T)
    (hB : IsTLWord (a ^ 2) 0 (s + n + t) B) (hZ : IsTLWord (a ^ 2) n m Z) :
    closedVal (T * sh s Z * B) = mtr (a ^ 2) n (midBandOpRect a s n m t T B * Z) := by
  set q := a ^ 2 with hq
  have hZs : IsTLWord q (s + n + t) (s + m + t) (sh s Z) := ((hZ.sh s).widen t).cast_counts (by omega) (by omega)
  have e1 : closedVal (T * sh s Z * B) = mtr q 0 (T * sh s Z * B) := by simp [mtr, nestCap, nestCup]
  rw [e1, mtr_mul_comm_word q (hT.mul hZs) hB, mtr_add_nest q (s + n) t]
  have hZs' : IsTLWord q (s + n) (s + m) (sh s Z) := (hZ.sh s).cast_counts (by omega) (by omega)
  have hcup : sh s Z * nestCup q (s + n) t = nestCup q (s + m) t * sh s Z := by
    rw [show (nestCup q (s + n) t : Module.End k (ModelSpace k)) = sh (s + n) (nestCup q 0 t) by
        rw [sh_nestCup, zero_add],
      show (nestCup q (s + m) t : Module.End k (ModelSpace k)) = sh (s + m) (nestCup q 0 t) by
        rw [sh_nestCup, zero_add]]
    exact hZs'.comm_sh _
  have e2 : nestCap q (s + n) t * (B * (T * sh s Z)) * nestCup q (s + n) t =
      nestCap q (s + n) t * (B * T) * nestCup q (s + m) t * sh s Z := by
    simp only [mul_assoc]
    rw [hcup]
  rw [e2, sh_word_eq_bundleX_conj a s hZ]
  set Y := nestCap q (s + n) t * (B * T) * nestCup q (s + m) t with hY
  have hYw : IsTLWord q (s + m) (s + n) Y := by
    have hu1 := isTLWord_nestCup (k := k) q (l := s + m) (m := s + m) le_rfl t
    have hc1 := isTLWord_nestCap (k := k) q (l := s + n) (m := s + n) le_rfl t
    have hBT := (hB.mul hT).widen t
    exact (hc1.mul (hBT.cast_counts (by omega) (by omega))).mul hu1
  have hβ : bundleX (a : k) (eA a) 0 s n ∈ CSub q (s + n - 1) := bundleX_eA_mem a (a : k) 0 s n (by omega)
  have hβ'w : IsTLWord q (s + m) (s + m) (bundleX ((a : k)⁻¹) (eA a) 0 m s) :=
    isTLWord_of_mem (bundleX_eA_mem a ((a : k)⁻¹) 0 m s (by omega))
  have hZw : IsTLWord q (s + n) (s + m) Z := (hZ.widen s).cast_counts (by omega) (by omega)
  have hX : Y * bundleX ((a : k)⁻¹) (eA a) 0 m s * Z ∈ CSub q (s + n - 1) :=
    ((hYw.mul hβ'w).mul hZw).mem_CSub
  rw [show Y * (bundleX ((a : k)⁻¹) (eA a) 0 m s * Z * bundleX (a : k) (eA a) 0 s n) =
      Y * bundleX ((a : k)⁻¹) (eA a) 0 m s * Z * bundleX (a : k) (eA a) 0 s n by simp only [mul_assoc],
    mtr_mul_comm q (by omega) hX hβ]
  have e3 := mtr_add_nest q n s (bundleX (a : k) (eA a) 0 s n * (Y * bundleX ((a : k)⁻¹) (eA a) 0 m s * Z))
  rw [add_comm n s] at e3
  rw [e3]
  congr 1
  have hcz : Z * nestCup q n s = nestCup q m s * Z := by
    rw [show (nestCup q n s : Module.End k (ModelSpace k)) = sh n (nestCup q 0 s) by rw [sh_nestCup, zero_add],
      show (nestCup q m s : Module.End k (ModelSpace k)) = sh m (nestCup q 0 s) by rw [sh_nestCup, zero_add]]
    exact hZ.comm_sh _
  unfold midBandOpRect
  rw [← hq, ← hY]
  simp only [mul_assoc]
  rw [hcz]

end Lightlike.TemperleyLieb

namespace Lightlike.TV

open Lightlike.TemperleyLieb

/-- The rectangular band operator of continuous families has continuous entries on every window. -/
theorem entryCont_midBandOpRect {s n m t : ℕ} {T B : ℝ → Module.End ℂ (ModelSpace ℂ)} {θ₀ : ℝ}
    (hTc : ∀ w, EntryCont (s + m + t + w) w T θ₀) (hBc : ∀ w, EntryCont w (s + n + t + w) B θ₀) (w : ℕ) :
    EntryCont (m + w) (n + w) (fun θ => midBandOpRect (aHalf θ) s n m t (T θ) (B θ)) θ₀ := by
  have c1 := entryCont_nestCup (l := m) (c := m + w) (by omega) θ₀ s
  have b1 := entryCont_bundleX_eA_inv (N := m + w + 2 * s) θ₀ 0 m s (by omega)
  have c2 := entryCont_nestCup (l := s + m) (c := m + w + 2 * s) (by omega) θ₀ t
  have bt := ((hBc (s + t + w)).mul (hTc (s + t + w))).cast_counts
    (n' := m + w + 2 * s + 2 * t) (m' := n + w + 2 * s + 2 * t) (by omega) (by omega)
  have c3 := entryCont_nestCap' (l := s + n) (m := n + w + 2 * s) (by omega) θ₀ t
  have b2 := entryCont_bundleX (N := n + w + 2 * s) θ₀ 0 s n (by omega)
  have c4 := entryCont_nestCap' (l := n) (m := n + w) (by omega) θ₀ s
  refine ((c4.mul ((b2.mul ((c3.mul bt).mul c2)).mul b1)).mul c1).congr fun θ => ?_
  simp only [midBandOpRect, aHalf_sq]

end Lightlike.TV
