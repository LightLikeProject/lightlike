import Lightlike.Diagram.LoopNatural
import Lightlike.TuraevViro.BandSlotRoot
import Lightlike.TemperleyLieb.CrossingInverse

/-!
# The fusion identity at an inner band of a closed word, at the root of unity

`closedVal_band_Qab_root` fuses the projector pair `Q(a, b)` when it sits on the last `a + b` strands of the
window. Here the pair may be followed by `t` further strands. The bundle crossing `X(s; a + b, t)` brings those
strands in front of the pair. A word on the pair's strands is carried along (`sh_eq_conj_bundleX`):
`sh_s Z = X⁻(s; t, a + b) · sh_{s+t} Z · X(s; a + b, t)`. Hence the fusion identity holds at any band of a closed
word, at `q = e^{±iπ/r}` (`closedVal_inner_band_Qab_root`).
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

end Lightlike.TV
