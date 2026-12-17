import Lightlike.TuraevViro.LoopEncircleRoot
import Lightlike.TuraevViro.BandSlotRoot
import Lightlike.TemperleyLieb.CrossingInverse

/-!
# The fusion identity at an inner band of a closed word, at the root of unity

`closedVal_band_Qab_root` fuses the projector pair `Q(a, b)` when it sits on the last `a + b` strands of the
window. Here the pair may be followed by `t` further strands. The bundle crossing `X(s; a + b, t)` brings those
strands in front of the pair. A word on the pair's strands is carried along (`sh_eq_conj_bundleX`):
`sh_s Z = X⁻(s; t, a + b) · sh_{s+t} Z · X(s; a + b, t)`. Hence the fusion identity holds at any band of a closed
word, at `q = e^{±iπ/r}` (`closedVal_inner_band_Qab_root`).

The same crossings carry a word on a block to the front, `sh_s Z = X⁻(0; m, s) · Z · X(0; s, m)`
(`sh_eq_conj_front`). With the fusion identity at any band, the `ω`-loop around two bands of a closed word keeps only
the vacuum channel, wherever the bands sit (`closedVal_omega_band_root`). This is the two-band encirclement lemma of
`LoopEncircleRoot` for a general closed word in place of a rainbow closure.
-/

open Filter Topology Finsupp

namespace Lightlike.TV

open Lightlike.TemperleyLieb

section generic

variable {k : Type*} [Field k]

private lemma strandT_inv_mem (a : kˣ) (s : ℕ) {N : ℕ} :
    ∀ n, s + n ≤ N → strandT ((a : k)⁻¹) (eA a) s n ∈ CSub (a ^ 2) N
  | 0, _ => by simp [strandT]
  | n + 1, h => by
    refine Subalgebra.mul_mem _ (strandT_inv_mem a s n (by omega)) ?_
    unfold cross eA
    refine Subalgebra.add_mem _ (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _) (Subalgebra.smul_mem _ ?_ _)
    exact Algebra.subset_adjoin ⟨s + n, by omega, rfl⟩

/-- The inverse bundle crossing lies in the subalgebra of the strands it touches. -/
private lemma bundleX_inv_mem (a : kˣ) (s m : ℕ) {N : ℕ} :
    ∀ n, s + m + n ≤ N + 1 → 0 < m → bundleX ((a : k)⁻¹) (eA a) s m n ∈ CSub (a ^ 2) N
  | 0, _, _ => by simp [bundleX]
  | n + 1, h, hm =>
    Subalgebra.mul_mem _ (strandT_inv_mem a (s + n) m (by omega)) (bundleX_inv_mem a s m n (by omega) hm)

/-- **A word on a block is carried past the next block**: for a word `Z` on `m` strands,
`sh_s Z = X⁻(s; t, m) · sh_{s+t} Z · X(s; m, t)`. -/
theorem sh_eq_conj_bundleX (a : kˣ) (s t : ℕ) {m : ℕ} {Z : Module.End k (ModelSpace k)}
    (hZ : IsTLWord (a ^ 2) m m Z) :
    sh s Z = bundleX ((a : k)⁻¹) (eA a) s t m * sh (s + t) Z * bundleX (a : k) (eA a) s m t := by
  have h := congrArg (sh s) (bundleX_mul_word_crossed' a t hZ)
  rw [sh_mul, sh_mul, sh_bundleX, sh_sh] at h
  rw [mul_assoc, ← h, ← mul_assoc, bundleX_inv_mul a s m t, one_mul]

/-- **A word on a block is carried to the front**: for a word `Z` on `m` strands,
`sh_s Z = X⁻(0; m, s) · Z · X(0; s, m)`. -/
theorem sh_eq_conj_front (a : kˣ) (s : ℕ) {m : ℕ} {Z : Module.End k (ModelSpace k)}
    (hZ : IsTLWord (a ^ 2) m m Z) :
    sh s Z = bundleX ((a : k)⁻¹) (eA a) 0 m s * Z * bundleX (a : k) (eA a) 0 s m := by
  rw [mul_assoc, ← bundleX_mul_sh_of_word' a s hZ, ← mul_assoc, bundleX_inv_mul a 0 s m, one_mul]

end generic

private lemma entryCont_cross_inv' {N j : ℕ} (hj : j + 2 ≤ N) (θ₀ : ℝ) :
    EntryCont N N (fun θ => cross ((aHalf θ : ℂˣ) : ℂ)⁻¹ (eA (aHalf θ)) j) θ₀ := by
  have e : (fun θ => cross ((aHalf θ : ℂˣ) : ℂ)⁻¹ (eA (aHalf θ)) j) = fun θ =>
      ((aHalf θ : ℂˣ) : ℂ)⁻¹ • (1 : Module.End ℂ (ModelSpace ℂ)) + ((aHalf θ : ℂˣ) : ℂ) • modelE (qE θ) j := by
    funext θ; simp only [cross, eA, aHalf_sq, inv_inv]
  rw [e]
  exact ((EntryCont.one N θ₀).smul continuous_coe_aHalf_inv.continuousAt).add
    ((entryCont_modelE hj θ₀).smul continuous_coe_aHalf.continuousAt)

private lemma entryCont_strandT_inv' {N : ℕ} (θ₀ : ℝ) (s : ℕ) : ∀ n, s + n + 1 ≤ N →
    EntryCont N N (fun θ => strandT ((aHalf θ : ℂˣ) : ℂ)⁻¹ (eA (aHalf θ)) s n) θ₀ := by
  intro n
  induction n with
  | zero => intro _; exact EntryCont.one N θ₀
  | succ n ih =>
    intro h
    have e : (fun θ => strandT ((aHalf θ : ℂˣ) : ℂ)⁻¹ (eA (aHalf θ)) s (n + 1)) = fun θ =>
        strandT ((aHalf θ : ℂˣ) : ℂ)⁻¹ (eA (aHalf θ)) s n * cross ((aHalf θ : ℂˣ) : ℂ)⁻¹ (eA (aHalf θ)) (s + n) := rfl
    rw [e]; exact (ih (by omega)).mul (entryCont_cross_inv' (by omega) θ₀)

private lemma entryCont_bundleX_inv' {N : ℕ} (θ₀ : ℝ) (s m : ℕ) : ∀ n, s + m + n ≤ N →
    EntryCont N N (fun θ => bundleX ((aHalf θ : ℂˣ) : ℂ)⁻¹ (eA (aHalf θ)) s m n) θ₀ := by
  intro n
  induction n with
  | zero => intro _; exact EntryCont.one N θ₀
  | succ n ih =>
    intro h
    have e : (fun θ => bundleX ((aHalf θ : ℂˣ) : ℂ)⁻¹ (eA (aHalf θ)) s m (n + 1)) = fun θ =>
        strandT ((aHalf θ : ℂˣ) : ℂ)⁻¹ (eA (aHalf θ)) (s + n) m * bundleX ((aHalf θ : ℂˣ) : ℂ)⁻¹ (eA (aHalf θ)) s m n :=
      rfl
    rw [e]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; exact (EntryCont.one N θ₀).mul (ih (by omega))
    · exact (entryCont_strandT_inv' θ₀ (s + n) m (by omega)).mul (ih (by omega))

/-- The inverse bundle crossing at `q = qE θ` is a word on any window containing it. -/
theorem isTLWord_bundleX_inv_aHalf (θ : ℝ) {s m n N : ℕ} (h : s + m + n ≤ N) (hm : 0 < m) :
    IsTLWord (qE θ) N N (bundleX ((aHalf θ : ℂˣ) : ℂ)⁻¹ (eA (aHalf θ)) s m n) := by
  have := bundleX_inv_mem (aHalf θ) s m (N := N - 1) n (by omega) hm
  rw [aHalf_sq] at this
  exact isTLWord_of_mem this

/-- The inverse bundle crossing is a continuous family of words. -/
theorem entryCont_bundleX_aHalf_inv {N : ℕ} (θ₀ : ℝ) (s m n : ℕ) (h : s + m + n ≤ N) :
    EntryCont N N (fun θ => bundleX ((aHalf θ : ℂˣ) : ℂ)⁻¹ (eA (aHalf θ)) s m n) θ₀ :=
  entryCont_bundleX_inv' θ₀ s m n h

/-- **The fusion identity at an inner band, at the root of unity**: for `q = e^{±iπ/r}`, `1 ≤ a, b ≤ r - 2`, a state
`B` and a costate `T` on `s + (a + b) + t` strands (continuous families of words), `t ≥ 1`,
`⟨T · sh_s Q(a, b) · B⟩ = Σ_i κ_i⁻¹ ⟨T · sh_s (V_i W_i) · B⟩` over the channels `i` with `a + b - i ≤ r - 2`. -/
theorem closedVal_inner_band_Qab_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {s t a b : ℕ}
    (ht : 1 ≤ t) (ha : 1 ≤ a) (hb : 1 ≤ b) (ha' : a ≤ r - 2) (hb' : b ≤ r - 2) {T B : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hT : ∀ θ, IsTLWord (qE θ) (s + (a + b) + t) 0 (T θ)) (hB : ∀ θ, IsTLWord (qE θ) 0 (s + (a + b) + t) (B θ))
    (hTc : ∀ w, EntryCont (s + (a + b) + t + w) w T θ₀) (hBc : ∀ w, EntryCont w (s + (a + b) + t + w) B θ₀) :
    closedVal (T θ₀ * sh s (Qab (qE θ₀) a b) * B θ₀) =
      ∑ i ∈ (Finset.range (min a b + 1)).filter (fun i => a + b - i ≤ r - 2),
        (kapRec (qE θ₀) a b i)⁻¹ * closedVal (T θ₀ * sh s (Vop (qE θ₀) a b i * Wop (qE θ₀) a b i) * B θ₀) := by
  set n := a + b with hn
  have hNe : s + t + n = s + n + t := by omega
  let T' : ℝ → Module.End ℂ (ModelSpace ℂ) := fun θ =>
    T θ * bundleX ((aHalf θ : ℂˣ) : ℂ)⁻¹ (eA (aHalf θ)) s t n
  let B' : ℝ → Module.End ℂ (ModelSpace ℂ) := fun θ =>
    bundleX ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) s n t * B θ
  have hT' : ∀ θ, IsTLWord (qE θ) (s + t + n) 0 (T' θ) := fun θ => by
    have hX : IsTLWord (qE θ) (s + n + t) (s + n + t) (bundleX ((aHalf θ : ℂˣ) : ℂ)⁻¹ (eA (aHalf θ)) s t n) := by
      have := bundleX_inv_mem (aHalf θ) s t (N := s + n + t - 1) n (by omega) (by omega)
      rw [aHalf_sq] at this
      exact isTLWord_of_mem this
    rw [hNe]; exact (hT θ).mul hX
  have hB' : ∀ θ, IsTLWord (qE θ) 0 (s + t + n) (B' θ) := fun θ => by
    have hX := isTLWord_bundleX (aHalf θ) (s := s) (m' := n) (n' := t) (m := s + n + t) le_rfl
    rw [aHalf_sq] at hX
    rw [hNe]; exact hX.mul (hB θ)
  have hT'c : ∀ w, EntryCont (s + t + n + w) w T' θ₀ := fun w => by
    rw [hNe]; exact (hTc w).mul (entryCont_bundleX_inv' θ₀ s t n (by omega))
  have hB'c : ∀ w, EntryCont w (s + t + n + w) B' θ₀ := fun w => by
    rw [hNe]; exact (entryCont_bundleX (N := s + n + t + w) θ₀ s n t (by omega)).mul (hBc w)
  have key := closedVal_band_Qab_root hθ₀ hr (s := s + t) ha hb ha' hb' hT' hB' hT'c hB'c
  have conj : ∀ {Z : Module.End ℂ (ModelSpace ℂ)}, IsTLWord (qE θ₀) n n Z →
      T θ₀ * sh s Z * B θ₀ = T' θ₀ * sh (s + t) Z * B' θ₀ := fun {Z} hZ => by
    have hZ' : IsTLWord (aHalf θ₀ ^ 2) n n Z := by rwa [aHalf_sq]
    rw [sh_eq_conj_bundleX (aHalf θ₀) s t hZ']
    simp only [T', B', mul_assoc]
  have hQ : IsTLWord (qE θ₀) n n (Qab (qE θ₀) a b) := by
    unfold Qab
    exact (isTLWord_jwAt _ (s := 0) (n := a) (by omega)).mul (isTLWord_jwAt _ (s := a) (n := b) (by omega))
  rw [conj hQ, key]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  have hV := isTLWord_sh_Vop (qE θ₀) (p := 0) (m := a + b - 2 * i) (x := a) (y := b) (f := i)
    (by omega) (by omega) (by omega)
  have hW := isTLWord_sh_Wop (qE θ₀) (p := 0) (m := a + b - 2 * i) (x := a) (y := b) (f := i)
    (by omega) (by omega) (by omega)
  rw [sh_zero_left, show a + b - 2 * i + 2 * i = n by omega] at hV hW
  rw [conj (hV.mul hW)]


/-- The fusion identity at the first band of a closed word, with any number of strands after it. -/
private lemma fusion_front {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {t a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (ha' : a ≤ r - 2) (hb' : b ≤ r - 2) {T B : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hT : ∀ θ, IsTLWord (qE θ) (a + b + t) 0 (T θ)) (hB : ∀ θ, IsTLWord (qE θ) 0 (a + b + t) (B θ))
    (hTc : ∀ w, EntryCont (a + b + t + w) w T θ₀) (hBc : ∀ w, EntryCont w (a + b + t + w) B θ₀) :
    closedVal (T θ₀ * Qab (qE θ₀) a b * B θ₀) =
      ∑ i ∈ (Finset.range (min a b + 1)).filter (fun i => a + b - i ≤ r - 2),
        (kapRec (qE θ₀) a b i)⁻¹ * closedVal (T θ₀ * (Vop (qE θ₀) a b i * Wop (qE θ₀) a b i) * B θ₀) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have key := closedVal_band_Qab_root hθ₀ hr (s := 0) ha hb ha' hb' (T := T) (B := B)
      (fun θ => by simpa only [zero_add, add_zero] using hT θ) (fun θ => by simpa only [zero_add, add_zero] using hB θ)
      (fun w => by simpa only [zero_add, add_zero] using hTc w) (fun w => by simpa only [zero_add, add_zero] using hBc w)
    simpa only [sh_zero_left] using key
  · have key := closedVal_inner_band_Qab_root hθ₀ hr (s := 0) (t := t) ht ha hb ha' hb' (T := T) (B := B)
      (fun θ => by simpa only [zero_add] using hT θ) (fun θ => by simpa only [zero_add] using hB θ)
      (fun w => by simpa only [zero_add] using hTc w) (fun w => by simpa only [zero_add] using hBc w)
    simpa only [sh_zero_left] using key

/-- One channel under the `ω`-loop, in a general closed word. -/
private lemma omega_channel_front {r a b i t : ℕ} (hr : 2 ≤ r) (hia : i ≤ a) (hib : i ≤ b)
    (hlev : a + b - i ≤ r - 2) {T B : Module.End ℂ (ModelSpace ℂ)}
    (hB : IsTLWord (qE (Real.pi / r)) 0 (a + b + t) B) :
    closedVal (T * omegaLoop r (a + b) (Real.pi / r) *
        (Vop (qE (Real.pi / r)) a b i * Wop (qE (Real.pi / r)) a b i) * B) =
      if a + b - 2 * i = 0 then (∑ c ∈ Finset.range (r - 1),
        chebD (loopVal (qE (Real.pi / r))) c * chebD (loopVal (qE (Real.pi / r))) c) *
          closedVal (T * (Vop (qE (Real.pi / r)) a b i * Wop (qE (Real.pi / r)) a b i) * B)
      else 0 := by
  have hV : IsTLWord (qE (Real.pi / r)) (a + b - 2 * i) (a + b) (Vop (qE (Real.pi / r)) a b i) := by
    have := isTLWord_sh_Vop (qE (Real.pi / r)) (p := 0) (m := a + b - 2 * i) hia hib (by omega)
    rwa [sh_zero_left, show a + b - 2 * i + 2 * i = a + b by omega] at this
  have hslide : omegaLoop r (a + b) (Real.pi / r) * Vop (qE (Real.pi / r)) a b i =
      Vop (qE (Real.pi / r)) a b i * omegaLoop r (a + b - 2 * i) (Real.pi / r) :=
    omegaLoop_mul_word r (Real.pi / r) hV
  split_ifs with h0
  · have hz : omegaLoop r (a + b - 2 * i) (Real.pi / r) = (∑ c ∈ Finset.range (r - 1),
        chebD (loopVal (qE (Real.pi / r))) c * chebD (loopVal (qE (Real.pi / r))) c) • 1 := by
      rw [h0]; exact omegaLoop_zero_root hr
    have e : T * omegaLoop r (a + b) (Real.pi / r) *
        (Vop (qE (Real.pi / r)) a b i * Wop (qE (Real.pi / r)) a b i) * B =
        (∑ c ∈ Finset.range (r - 1),
          chebD (loopVal (qE (Real.pi / r))) c * chebD (loopVal (qE (Real.pi / r))) c) •
          (T * (Vop (qE (Real.pi / r)) a b i * Wop (qE (Real.pi / r)) a b i) * B) := by
      rw [mul_assoc T, ← mul_assoc (omegaLoop _ _ _), hslide, hz, mul_smul_comm, mul_one]
      simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
    rw [e, closedVal_smul]
  · have hd1 : 1 ≤ a + b - 2 * i := by omega
    have hR : IsTLWord (qE (Real.pi / r)) 0 (a + b - 2 * i + t)
        (nestCap (qE (Real.pi / r)) (a - i) i * Qab (qE (Real.pi / r)) a b * B) := by
      have hQ : IsTLWord (qE (Real.pi / r)) (a + b + t) (a + b + t) (Qab (qE (Real.pi / r)) a b) := by
        unfold Qab
        exact (isTLWord_jwAt _ (s := 0) (n := a) (by omega)).mul (isTLWord_jwAt _ (s := a) (n := b) (by omega))
      have hcap := isTLWord_nestCap (qE (Real.pi / r)) (l := a - i) (m := a + b - 2 * i + t) (by omega) i
      rw [show a + b - 2 * i + t + 2 * i = a + b + t by omega] at hcap
      exact (hcap.mul hQ).mul hB
    have hv : vac ℂ ∈ Win ℂ 0 := single_mem_Win (fun _ _ => rfl) 1
    have hu := hR.preserves (vac ℂ) hv
    have hzero := omegaLoop_jwAt_root hr hd1 (by omega) (by omega) hu
    have e : T * omegaLoop r (a + b) (Real.pi / r) *
        (Vop (qE (Real.pi / r)) a b i * Wop (qE (Real.pi / r)) a b i) * B =
        (T * Vop (qE (Real.pi / r)) a b i) *
          (omegaLoop r (a + b - 2 * i) (Real.pi / r) * jwAt (qE (Real.pi / r)) 0 (a + b - 2 * i)) *
          (nestCap (qE (Real.pi / r)) (a - i) i * Qab (qE (Real.pi / r)) a b * B) := by
      rw [mul_assoc T, ← mul_assoc (omegaLoop _ _ _), hslide, Wop]
      simp only [mul_assoc]
    rw [e]
    unfold closedVal
    rw [Module.End.mul_apply, Module.End.mul_apply, hzero, map_zero, Finsupp.zero_apply]

/-- **The `ω`-loop around two bands at the front of a closed word**, at `q = e^{iπ/r}`. -/
theorem closedVal_omega_front_root {r t a b : ℕ} (hr : 2 ≤ r) (ha : 1 ≤ a) (hb : 1 ≤ b) (ha' : a ≤ r - 2)
    (hb' : b ≤ r - 2) {T B : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hT : ∀ θ, IsTLWord (qE θ) (a + b + t) 0 (T θ)) (hB : ∀ θ, IsTLWord (qE θ) 0 (a + b + t) (B θ))
    (hTc : ∀ w, EntryCont (a + b + t + w) w T (Real.pi / r))
    (hBc : ∀ w, EntryCont w (a + b + t + w) B (Real.pi / r)) :
    closedVal (T (Real.pi / r) * (omegaLoop r (a + b) (Real.pi / r) * Qab (qE (Real.pi / r)) a b) *
        B (Real.pi / r)) =
      if a = b then (∑ c ∈ Finset.range (r - 1),
        chebD (loopVal (qE (Real.pi / r))) c * chebD (loopVal (qE (Real.pi / r))) c) *
          (kapRec (qE (Real.pi / r)) a b a)⁻¹ *
          closedVal (T (Real.pi / r) * (Vop (qE (Real.pi / r)) a b a * Wop (qE (Real.pi / r)) a b a) *
            B (Real.pi / r))
      else 0 := by
  have hθ₀ : IsRootAngle r (Real.pi / r) := Or.inl rfl
  have hT' : ∀ θ, IsTLWord (qE θ) (a + b + t) 0 (T θ * omegaLoop r (a + b) θ) := fun θ =>
    (hT θ).mul (isTLWord_of_mem (tlSub_mono (by omega) (omegaLoop_mem r (a + b) θ)))
  have hT'c : ∀ w, EntryCont (a + b + t + w) w (fun θ => T θ * omegaLoop r (a + b) θ) (Real.pi / r) :=
    fun w => (hTc w).mul (entryCont_omegaLoop hr hθ₀ (by omega))
  have key := fusion_front hθ₀ hr ha hb ha' hb' hT' hB hT'c hBc
  beta_reduce at key
  rw [← mul_assoc (T _), key]
  rw [Finset.sum_congr rfl fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    rw [omega_channel_front hr (by omega) (by omega) hi.2 (hB _)]]
  split_ifs with hab
  · subst hab
    rw [Finset.sum_eq_single a]
    · rw [ite_eq_left_iff.mpr (fun h => absurd (by omega) h)]; ring
    · intro i hi hia
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), mul_zero]
    · intro h
      exfalso; apply h
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
  · refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), mul_zero]

/-- **The `ω`-loop around two bands anywhere in a closed word**, at `q = e^{iπ/r}`: for `1 ≤ a, b ≤ r - 2` and
continuous families of words `T`, `B` on `s + (a + b) + t` strands,
`⟨T · sh_s (Ω(a + b) Q(a, b)) · B⟩ = [a = b] (Σ_c Δ_c²) κ_a⁻¹ ⟨T · sh_s (V_a W_a) · B⟩`. -/
theorem closedVal_omega_band_root {r s t a b : ℕ} (hr : 2 ≤ r) (ha : 1 ≤ a) (hb : 1 ≤ b) (ha' : a ≤ r - 2)
    (hb' : b ≤ r - 2) {T B : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hT : ∀ θ, IsTLWord (qE θ) (s + (a + b) + t) 0 (T θ)) (hB : ∀ θ, IsTLWord (qE θ) 0 (s + (a + b) + t) (B θ))
    (hTc : ∀ w, EntryCont (s + (a + b) + t + w) w T (Real.pi / r))
    (hBc : ∀ w, EntryCont w (s + (a + b) + t + w) B (Real.pi / r)) :
    closedVal (T (Real.pi / r) * sh s (omegaLoop r (a + b) (Real.pi / r) * Qab (qE (Real.pi / r)) a b) *
        B (Real.pi / r)) =
      if a = b then (∑ c ∈ Finset.range (r - 1),
        chebD (loopVal (qE (Real.pi / r))) c * chebD (loopVal (qE (Real.pi / r))) c) *
          (kapRec (qE (Real.pi / r)) a b a)⁻¹ *
          closedVal (T (Real.pi / r) * sh s (Vop (qE (Real.pi / r)) a b a * Wop (qE (Real.pi / r)) a b a) *
            B (Real.pi / r))
      else 0 := by
  set n := a + b with hn
  have hNe : n + (s + t) = s + n + t := by omega
  let T' : ℝ → Module.End ℂ (ModelSpace ℂ) := fun θ =>
    T θ * bundleX ((aHalf θ : ℂˣ) : ℂ)⁻¹ (eA (aHalf θ)) 0 n s
  let B' : ℝ → Module.End ℂ (ModelSpace ℂ) := fun θ =>
    bundleX ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) 0 s n * B θ
  have hT' : ∀ θ, IsTLWord (qE θ) (n + (s + t)) 0 (T' θ) := fun θ => by
    have hX : IsTLWord (qE θ) (s + n + t) (s + n + t) (bundleX ((aHalf θ : ℂˣ) : ℂ)⁻¹ (eA (aHalf θ)) 0 n s) := by
      have := bundleX_inv_mem (aHalf θ) 0 n (N := s + n + t - 1) s (by omega) (by omega)
      rw [aHalf_sq] at this
      exact isTLWord_of_mem this
    rw [hNe]; exact (hT θ).mul hX
  have hB' : ∀ θ, IsTLWord (qE θ) 0 (n + (s + t)) (B' θ) := fun θ => by
    have hX := isTLWord_bundleX (aHalf θ) (s := 0) (m' := s) (n' := n) (m := s + n + t) (by omega)
    rw [aHalf_sq] at hX
    rw [hNe]; exact hX.mul (hB θ)
  have hT'c : ∀ w, EntryCont (n + (s + t) + w) w T' (Real.pi / r) := fun w => by
    rw [hNe]; exact (hTc w).mul (entryCont_bundleX_inv' _ 0 n s (by omega))
  have hB'c : ∀ w, EntryCont w (n + (s + t) + w) B' (Real.pi / r) := fun w => by
    rw [hNe]; exact (entryCont_bundleX (N := s + n + t + w) _ 0 s n (by omega)).mul (hBc w)
  have key := closedVal_omega_front_root (t := s + t) hr ha hb ha' hb' hT' hB' hT'c hB'c
  have conj : ∀ {Z : Module.End ℂ (ModelSpace ℂ)}, IsTLWord (qE (Real.pi / r)) n n Z →
      T (Real.pi / r) * sh s Z * B (Real.pi / r) = T' (Real.pi / r) * Z * B' (Real.pi / r) := fun {Z} hZ => by
    have hZ' : IsTLWord (aHalf (Real.pi / r) ^ 2) n n Z := by rwa [aHalf_sq]
    rw [sh_eq_conj_front (aHalf (Real.pi / r)) s hZ']
    simp only [T', B', mul_assoc]
  have hQ : IsTLWord (qE (Real.pi / r)) n n (Qab (qE (Real.pi / r)) a b) := by
    unfold Qab
    exact (isTLWord_jwAt _ (s := 0) (n := a) (by omega)).mul (isTLWord_jwAt _ (s := a) (n := b) (by omega))
  have hΩQ : IsTLWord (qE (Real.pi / r)) n n (omegaLoop r n (Real.pi / r) * Qab (qE (Real.pi / r)) a b) :=
    (isTLWord_of_mem (omegaLoop_mem r n (Real.pi / r))).mul hQ
  rw [conj hΩQ, key]
  split_ifs with hab
  · subst hab
    have hV := isTLWord_sh_Vop (qE (Real.pi / r)) (p := 0) (m := 0) (x := a) (y := a) (f := a) le_rfl le_rfl
      (by omega)
    have hW := isTLWord_sh_Wop (qE (Real.pi / r)) (p := 0) (m := 0) (x := a) (y := a) (f := a) le_rfl le_rfl
      (by omega)
    rw [sh_zero_left, show 0 + 2 * a = n by omega] at hV hW
    rw [conj (hV.mul hW)]
  · rfl

end Lightlike.TV
