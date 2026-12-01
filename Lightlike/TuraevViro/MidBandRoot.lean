import Lightlike.TemperleyLieb.WordTrace
import Lightlike.TemperleyLieb.HopfLink
import Lightlike.TemperleyLieb.CrossingInverse
import Lightlike.TuraevViro.FusionRootGlue
import Lightlike.TuraevViro.HopfLinkRoot
import Lightlike.TuraevViro.WordContinuity
import Lightlike.TuraevViro.Star33OpenWord
import Lightlike.TuraevViro.CraneYetterArcWord
import Lightlike.TemperleyLieb.Rotation

/-!
# The fusion identity at a band in the middle of a closed network, at the root of unity

A closed network `T · sh_s Z · B` (a costate `T` and a state `B` on `s + n + t` strands, `Z` on the band of the `n`
strands after the first `s`) is a Markov trace on the band: turn the trace to all strands (`mtr_mul_comm_word`), trace
out the last `t` strands (`mtr_add_nest`), carry the band to the front by the bundle crossing of the first `s` strands
(`bundleX_mul_sh_of_mem`, undone by the inverse crossing), turn the trace (`mtr_mul_comm`) and trace out the `s`
strands now behind the band. This gives `⟨T · sh_s Z · B⟩ = tr_n (X · Z)` with one operator `X` for every `Z`
(`closedVal_mid_band_eq_mtr`). At `q = e^{±iπ/r}` the fusion identity of the trace (`mtr_Qab_root`) then fuses the
projector pair of the band in place, wherever the band sits (`closedVal_mid_band_Qab_root`).
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- An element of the subalgebra on `m ≥ 1` strands commutes with the cups at the positions `≥ m`. -/
lemma mem_comm_nestCup (q : kˣ) {m : ℕ} (hm : 1 ≤ m) {z : Module.End k (ModelSpace k)} (hz : z ∈ CSub q (m - 1)) :
    ∀ i, z * nestCup q m i = nestCup q m i * z
  | 0 => by simp [nestCup]
  | i + 1 => by
    have h := (comm_cup_of_mem q (n := m - 1) (m := m + i) (by omega) hz).1
    rw [nestCup, ← mul_assoc, h, mul_assoc, mem_comm_nestCup q hm hz i, ← mul_assoc]

/-- An element of the subalgebra on `m ≥ 1` strands commutes with the caps at the positions `≥ m`. -/
lemma mem_comm_nestCap (q : kˣ) {m : ℕ} (hm : 1 ≤ m) {z : Module.End k (ModelSpace k)} (hz : z ∈ CSub q (m - 1)) :
    ∀ i, nestCap q m i * z = z * nestCap q m i
  | 0 => by simp [nestCap]
  | i + 1 => by
    have h := (comm_cup_of_mem q (n := m - 1) (m := m + i) (by omega) hz).2
    rw [nestCap, mul_assoc, h, ← mul_assoc, mem_comm_nestCap q hm hz i, mul_assoc]

/-- A crossing of the model generators with any coefficient lies in the subalgebra of its two strands. -/
theorem cross_eA_mem (a : kˣ) (c : k) {m N : ℕ} (hm : m < N) : cross c (eA a) m ∈ CSub (a ^ 2) N := by
  unfold cross eA
  refine Subalgebra.add_mem _ (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _) (Subalgebra.smul_mem _ ?_ _)
  exact Algebra.subset_adjoin ⟨m, hm, rfl⟩

theorem strandT_eA_mem (a : kˣ) (c : k) (s : ℕ) {N : ℕ} :
    ∀ n, s + n ≤ N → strandT c (eA a) s n ∈ CSub (a ^ 2) N
  | 0, _ => by simp [strandT]
  | n + 1, h => Subalgebra.mul_mem _ (strandT_eA_mem a c s n (by omega)) (cross_eA_mem a c (by omega))

/-- A bundle crossing with any coefficient lies in the subalgebra of the strands it touches. -/
theorem bundleX_eA_mem (a : kˣ) (c : k) (s m : ℕ) {N : ℕ} : ∀ n, s + m + n ≤ N + 1 →
    bundleX c (eA a) s m n ∈ CSub (a ^ 2) N
  | 0, _ => by simp [bundleX]
  | n + 1, h => by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [bundleX_zero_block_gen]; exact Subalgebra.one_mem _
    · exact Subalgebra.mul_mem _ (strandT_eA_mem a c (s + n) m (by omega)) (bundleX_eA_mem a c s m n (by omega))

/-- **The bundle crossing of the first `s` strands over the next `n` carries the band to the front**: for `Z` in the
subalgebra of the `n` strands, `X(0; s, n) · sh_s Z = Z · X(0; s, n)`. -/
theorem bundleX_mul_sh_of_mem (a : kˣ) (s : ℕ) {n : ℕ} {Z : Module.End k (ModelSpace k)}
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

/-- The band translated by `s` is the band at the front conjugated by the bundle crossing. -/
theorem sh_eq_bundleX_conj (a : kˣ) (s : ℕ) {n : ℕ} {Z : Module.End k (ModelSpace k)}
    (hZ : Z ∈ CSub (a ^ 2) (n - 1)) :
    sh s Z = bundleX ((a : k)⁻¹) (eA a) 0 n s * Z * bundleX (a : k) (eA a) 0 s n := by
  rw [mul_assoc, ← bundleX_mul_sh_of_mem a s hZ, ← mul_assoc, bundleX_inv_mul a 0 s n, one_mul]

/-- The operator on the band of a closed network: the last `t` strands traced out, the band carried to the front by
the bundle crossing, the `s` strands behind it traced out. -/
noncomputable def midBandOp (a : kˣ) (s n t : ℕ) (T B : Module.End k (ModelSpace k)) : Module.End k (ModelSpace k) :=
  nestCap (a ^ 2) n s * (bundleX (a : k) (eA a) 0 s n *
    (nestCap (a ^ 2) (s + n) t * (B * T) * nestCup (a ^ 2) (s + n) t) * bundleX ((a : k)⁻¹) (eA a) 0 n s) *
      nestCup (a ^ 2) n s

/-- The trace of the last `t` strands of `B T` is a word on the other `s + n` strands. -/
theorem isTLWord_trace_last (q : kˣ) {s n t : ℕ} {T B : Module.End k (ModelSpace k)}
    (hT : IsTLWord q (s + n + t) 0 T) (hB : IsTLWord q 0 (s + n + t) B) :
    IsTLWord q (s + n) (s + n) (nestCap q (s + n) t * (B * T) * nestCup q (s + n) t) := by
  have hu := isTLWord_nestCup (k := k) q (l := s + n) (m := s + n) le_rfl t
  have hc := isTLWord_nestCap (k := k) q (l := s + n) (m := s + n) le_rfl t
  have hBT := (hB.mul hT).widen t
  exact (hc.mul (hBT.cast_counts (by omega) (by omega))).mul hu

/-- **The band operator is a word** on the `n` strands of the band. -/
theorem midBandOp_mem (a : kˣ) {s n t : ℕ} {T B : Module.End k (ModelSpace k)}
    (hT : IsTLWord (a ^ 2) (s + n + t) 0 T) (hB : IsTLWord (a ^ 2) 0 (s + n + t) B) :
    midBandOp a s n t T B ∈ CSub (a ^ 2) (n - 1) := by
  have hY := isTLWord_trace_last (a ^ 2) hT hB
  have hβ : IsTLWord (a ^ 2) (s + n) (s + n) (bundleX (a : k) (eA a) 0 s n) :=
    isTLWord_of_mem (bundleX_eA_mem a (a : k) 0 s n (by omega))
  have hβ' : IsTLWord (a ^ 2) (s + n) (s + n) (bundleX ((a : k)⁻¹) (eA a) 0 n s) :=
    isTLWord_of_mem (bundleX_eA_mem a ((a : k)⁻¹) 0 n s (by omega))
  have hu := isTLWord_nestCup (k := k) (a ^ 2) (l := n) (m := n) le_rfl s
  have hc := isTLWord_nestCap (k := k) (a ^ 2) (l := n) (m := n) le_rfl s
  have h := (hc.mul ((((hβ.mul hY).mul hβ').widen s).cast_counts (by omega) (by omega))).mul hu
  exact h.mem_CSub

/-- **A closed network is a trace on any of its bands**: for a costate `T` and a state `B` on `s + n + t` strands
(words, `q = a²`) and any `Z` in the subalgebra of `n ≥ 1` strands, `⟨T · sh_s Z · B⟩ = tr_n (X · Z)` with
`X = midBandOp a s n t T B`. -/
theorem closedVal_mid_band_eq_mtr (a : kˣ) {s n t : ℕ} (hn : 1 ≤ n) {T B Z : Module.End k (ModelSpace k)}
    (hT : IsTLWord (a ^ 2) (s + n + t) 0 T) (hB : IsTLWord (a ^ 2) 0 (s + n + t) B)
    (hZ : Z ∈ CSub (a ^ 2) (n - 1)) :
    closedVal (T * sh s Z * B) = mtr (a ^ 2) n (midBandOp a s n t T B * Z) := by
  set q := a ^ 2 with hq
  have hZs : sh s Z ∈ CSub q (s + n - 1) := by
    have := sh_mem_CSub q s hZ; rwa [add_comm n s] at this
  have hZw : IsTLWord q (s + n + t) (s + n + t) (sh s Z) := isTLWord_of_mem (tlSub_mono (by omega) hZs)
  have e1 : closedVal (T * sh s Z * B) = mtr q 0 (T * sh s Z * B) := by simp [mtr, nestCap, nestCup]
  rw [e1, mtr_mul_comm_word q (hT.mul hZw) hB, mtr_add_nest q (s + n) t]
  have e2 : nestCap q (s + n) t * (B * (T * sh s Z)) * nestCup q (s + n) t =
      nestCap q (s + n) t * (B * T) * nestCup q (s + n) t * sh s Z := by
    simp only [mul_assoc]
    rw [mem_comm_nestCup q (by omega) hZs t]
  rw [e2, sh_eq_bundleX_conj a s hZ]
  set Y := nestCap q (s + n) t * (B * T) * nestCup q (s + n) t with hY
  have hYm : Y ∈ CSub q (s + n - 1) := (isTLWord_trace_last q hT hB).mem_CSub
  have hβ : bundleX (a : k) (eA a) 0 s n ∈ CSub q (s + n - 1) := bundleX_eA_mem a (a : k) 0 s n (by omega)
  have hβ' : bundleX ((a : k)⁻¹) (eA a) 0 n s ∈ CSub q (s + n - 1) :=
    bundleX_eA_mem a ((a : k)⁻¹) 0 n s (by omega)
  have hZ' : Z ∈ CSub q (s + n - 1) := tlSub_mono (by omega) hZ
  have hX : Y * bundleX ((a : k)⁻¹) (eA a) 0 n s * Z ∈ CSub q (s + n - 1) :=
    Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hYm hβ') hZ'
  rw [show Y * (bundleX ((a : k)⁻¹) (eA a) 0 n s * Z * bundleX (a : k) (eA a) 0 s n) =
      Y * bundleX ((a : k)⁻¹) (eA a) 0 n s * Z * bundleX (a : k) (eA a) 0 s n by simp only [mul_assoc],
    mtr_mul_comm q (by omega) hX hβ]
  have e3 := mtr_add_nest q n s (bundleX (a : k) (eA a) 0 s n * (Y * bundleX ((a : k)⁻¹) (eA a) 0 n s * Z))
  rw [add_comm n s] at e3
  rw [e3]
  congr 1
  unfold midBandOp
  rw [← hq, ← hY]
  have hc := mem_comm_nestCup q hn hZ s
  simp only [mul_assoc]
  rw [hc]

end Lightlike.TemperleyLieb

namespace Lightlike.TV

open Lightlike.TemperleyLieb

lemma entryCont_cross_eA_inv {N j : ℕ} (hj : j + 2 ≤ N) (θ₀ : ℝ) :
    EntryCont N N (fun θ => (cross (((aHalf θ : ℂˣ) : ℂ)⁻¹) (eA (aHalf θ)) j : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  have e : (fun θ => (cross (((aHalf θ : ℂˣ) : ℂ)⁻¹) (eA (aHalf θ)) j : Module.End ℂ (ModelSpace ℂ))) = fun θ =>
      ((aHalf θ : ℂˣ) : ℂ)⁻¹ • (1 : Module.End ℂ (ModelSpace ℂ)) + ((aHalf θ : ℂˣ) : ℂ) • modelE (qE θ) j := by
    funext θ; simp only [cross, eA, aHalf_sq, inv_inv]
  rw [e]
  exact ((EntryCont.one N θ₀).smul continuous_coe_aHalf_inv.continuousAt).add
    ((entryCont_modelE hj θ₀).smul continuous_coe_aHalf.continuousAt)

lemma entryCont_strandT_eA_inv {N : ℕ} (θ₀ : ℝ) (s : ℕ) : ∀ n, s + n + 1 ≤ N →
    EntryCont N N (fun θ => (strandT (((aHalf θ : ℂˣ) : ℂ)⁻¹) (eA (aHalf θ)) s n : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  intro n
  induction n with
  | zero => intro _; exact EntryCont.one N θ₀
  | succ n ih =>
    intro h
    have e : (fun θ => (strandT (((aHalf θ : ℂˣ) : ℂ)⁻¹) (eA (aHalf θ)) s (n + 1) : Module.End ℂ (ModelSpace ℂ))) =
        fun θ => strandT (((aHalf θ : ℂˣ) : ℂ)⁻¹) (eA (aHalf θ)) s n *
          cross (((aHalf θ : ℂˣ) : ℂ)⁻¹) (eA (aHalf θ)) (s + n) := rfl
    rw [e]; exact (ih (by omega)).mul (entryCont_cross_eA_inv (by omega) θ₀)

/-- The inverse bundle crossing has continuous entries. -/
lemma entryCont_bundleX_eA_inv {N : ℕ} (θ₀ : ℝ) (s m : ℕ) : ∀ n, s + m + n ≤ N →
    EntryCont N N (fun θ => (bundleX (((aHalf θ : ℂˣ) : ℂ)⁻¹) (eA (aHalf θ)) s m n : Module.End ℂ (ModelSpace ℂ)))
      θ₀ := by
  intro n
  induction n with
  | zero => intro _; exact EntryCont.one N θ₀
  | succ n ih =>
    intro h
    have e : (fun θ => (bundleX (((aHalf θ : ℂˣ) : ℂ)⁻¹) (eA (aHalf θ)) s m (n + 1) :
        Module.End ℂ (ModelSpace ℂ))) = fun θ => strandT (((aHalf θ : ℂˣ) : ℂ)⁻¹) (eA (aHalf θ)) (s + n) m *
          bundleX (((aHalf θ : ℂˣ) : ℂ)⁻¹) (eA (aHalf θ)) s m n := rfl
    rw [e]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; exact (EntryCont.one N θ₀).mul (ih (by omega))
    · exact (entryCont_strandT_eA_inv θ₀ (s + n) m (by omega)).mul (ih (by omega))

/-- The band operator of continuous families has continuous entries on every window. -/
theorem entryCont_midBandOp {s n t : ℕ} {T B : ℝ → Module.End ℂ (ModelSpace ℂ)} {θ₀ : ℝ}
    (hTc : ∀ w, EntryCont (s + n + t + w) w T θ₀) (hBc : ∀ w, EntryCont w (s + n + t + w) B θ₀) (w : ℕ) :
    EntryCont (n + w) (n + w) (fun θ => midBandOp (aHalf θ) s n t (T θ) (B θ)) θ₀ := by
  have c1 := entryCont_nestCup (l := n) (c := n + w) (by omega) θ₀ s
  have b1 := entryCont_bundleX_eA_inv (N := n + w + 2 * s) θ₀ 0 n s (by omega)
  have c2 := entryCont_nestCup (l := s + n) (c := n + w + 2 * s) (by omega) θ₀ t
  have bt := ((hBc (s + t + w)).mul (hTc (s + t + w))).cast_counts
    (show s + n + t + (s + t + w) = n + w + 2 * s + 2 * t by omega)
    (show s + n + t + (s + t + w) = n + w + 2 * s + 2 * t by omega)
  have c3 := entryCont_nestCap' (l := s + n) (m := n + w + 2 * s) (by omega) θ₀ t
  have b2 := entryCont_bundleX (N := n + w + 2 * s) θ₀ 0 s n (by omega)
  have c4 := entryCont_nestCap' (l := n) (m := n + w) (by omega) θ₀ s
  refine ((c4.mul ((b2.mul ((c3.mul bt).mul c2)).mul b1)).mul c1).congr fun θ => ?_
  simp only [midBandOp, aHalf_sq]

/-- **The fusion identity at a band in the middle of a closed network, at the root of unity**: for `q = e^{±iπ/r}`, a
state `B` and a costate `T` on `s + (a + b) + t` strands (continuous families of words), `1 ≤ a, b ≤ r - 2`,
`⟨T · sh_s Q(a, b) · B⟩ = Σ_i κ_i⁻¹ ⟨T · sh_s (V_i W_i) · B⟩` over the channels `i` with `a + b - i ≤ r - 2`. -/
theorem closedVal_mid_band_Qab_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {s a b t : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (ha' : a ≤ r - 2) (hb' : b ≤ r - 2) {T B : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hT : ∀ θ, IsTLWord (qE θ) (s + (a + b) + t) 0 (T θ)) (hB : ∀ θ, IsTLWord (qE θ) 0 (s + (a + b) + t) (B θ))
    (hTc : ∀ w, EntryCont (s + (a + b) + t + w) w T θ₀) (hBc : ∀ w, EntryCont w (s + (a + b) + t + w) B θ₀) :
    closedVal (T θ₀ * sh s (Qab (qE θ₀) a b) * B θ₀) =
      ∑ i ∈ (Finset.range (min a b + 1)).filter (fun i => a + b - i ≤ r - 2),
        (kapRec (qE θ₀) a b i)⁻¹ * closedVal (T θ₀ * sh s (Vop (qE θ₀) a b i * Wop (qE θ₀) a b i) * B θ₀) := by
  set n := a + b with hn
  let X : ℝ → Module.End ℂ (ModelSpace ℂ) := fun θ => midBandOp (aHalf θ) s n t (T θ) (B θ)
  have hX : ∀ θ, X θ ∈ CSub (qE θ) (n - 1) := fun θ => by
    have := midBandOp_mem (aHalf θ) (s := s) (n := n) (t := t) (by rw [aHalf_sq]; exact hT θ)
      (by rw [aHalf_sq]; exact hB θ)
    rwa [aHalf_sq] at this
  have hchain : ∀ Z, Z ∈ CSub (qE θ₀) (n - 1) →
      closedVal (T θ₀ * sh s Z * B θ₀) = mtr (qE θ₀) n (X θ₀ * Z) := fun Z hZ => by
    have := closedVal_mid_band_eq_mtr (aHalf θ₀) (s := s) (n := n) (t := t) (by omega) (T := T θ₀) (B := B θ₀)
      (by rw [aHalf_sq]; exact hT θ₀) (by rw [aHalf_sq]; exact hB θ₀) (by rw [aHalf_sq]; exact hZ)
    rwa [aHalf_sq] at this
  have hQ := Qab_mem (k := ℂ) (qE θ₀) a b
  rw [hchain _ hQ, mtr_mul_comm (qE θ₀) (by omega) (hX θ₀) hQ,
    mtr_Qab_root hθ₀ hr ha hb ha' hb' hX ((entryCont_midBandOp hTc hBc 0).cast_counts (add_zero _) (add_zero _))
      ((entryCont_midBandOp hTc hBc n).cast_counts (two_mul _).symm (two_mul _).symm)]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  have hia : i ≤ a := by have := min_le_left a b; omega
  have hib : i ≤ b := by have := min_le_right a b; omega
  have hV := isTLWord_sh_Vop (k := ℂ) (qE θ₀) (p := 0) (x := a) (y := b) (f := i) (m := a + b - 2 * i) hia hib
    (by omega)
  have hW := isTLWord_sh_Wop (k := ℂ) (qE θ₀) (p := 0) (x := a) (y := b) (f := i) (m := a + b - 2 * i) hia hib
    (by omega)
  rw [sh_zero_left] at hV hW
  have hVW : Vop (qE θ₀) a b i * Wop (qE θ₀) a b i ∈ CSub (qE θ₀) (n - 1) :=
    ((hV.cast_counts rfl (by omega)).mul (hW.cast_counts (by omega) rfl)).mem_CSub
  rw [hchain _ hVW, Eop, smul_mul_assoc, mtr_smul, mtr_mul_comm (qE θ₀) (by omega) hVW (hX θ₀)]

end Lightlike.TV
