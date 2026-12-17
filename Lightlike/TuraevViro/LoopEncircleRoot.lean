import Lightlike.Diagram.LoopNatural
import Lightlike.TuraevViro.HopfLinkRoot
import Lightlike.TemperleyLieb.WordTrace
import Lightlike.TemperleyLieb.Rotation

/-!
# The `ω`-loop around two bands at the root of unity

At `q = e^{iπ/r}`, the `ω`-loop `Ω(m) = Σ_{c ≤ r-2} Δ_c · loopOp(m, c)` is a dimension-weighted sum of loops of
colour `c` around an unprojected bundle of `m` strands. Placed around the two bands `Q(a, b) = p_a ⊗ p_b`,
`1 ≤ a, b ≤ r - 2`, in a closed network, it keeps only the vacuum channel:

`⟨cap X Ω(a + b) Q(a, b) Y cup⟩ = [a = b] (Σ_c Δ_c²) κ_a⁻¹ ⟨cap X V_a W_a Y cup⟩` (`closedVal_omega_Qab_root`).

Steps:
1. The fusion identity at the root (`closedVal_Qab_root`) expands `Q(a, b)` into the channels within the level.
2. The loop slides through each vertex `V_i` onto the band of colour `d = a + b - 2i` (`loopOp_mul_word`).
3. With `p_d` on the band, each loop is a Hopf operator (`loopOp_mul_jwAt`), and the `ω`-loop kills every band
   `d ≥ 1` (`omega_hopf_root`).
4. At `d = 0` each loop closes to `Δ_c` (`closed_loop`).

This is the two-band encirclement lemma of the chain-mail argument, at the root of unity.
-/

open Filter Topology Finsupp

namespace Lightlike.TV

open Lightlike.TemperleyLieb

/-- A loop around a bundle is a word on the bundle's strands. -/
lemma isTLWord_loopOp {k : Type*} [Field k] (a : kˣ) (m c : ℕ) : IsTLWord (a ^ 2) m m (loopOp a m c) := by
  unfold loopOp
  have hcup := isTLWord_nestCup (a ^ 2) (l := m) (m := m) le_rfl c
  have hcap := isTLWord_nestCap (a ^ 2) (l := m) (m := m) le_rfl c
  have hjw := isTLWord_jwAt (a ^ 2) (s := m) (n := c) (m := m + 2 * c) (by omega)
  have h1 := isTLWord_bundleX a (s := 0) (m' := c) (n' := m) (m := m + 2 * c) (by omega)
  have h2 := isTLWord_bundleX a (s := 0) (m' := m) (n' := c) (m := m + 2 * c) (by omega)
  exact ((hcap.mul (h1.mul h2)).mul hjw).mul hcup

lemma entryCont_loopOp {N m c : ℕ} (hmN : m ≤ N) (θ₀ : ℝ) (hd : ∀ j, j < c → chebD (loopVal (qE θ₀)) j ≠ 0) :
    EntryCont N N (fun θ => (loopOp (aHalf θ) m c : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  have e : (fun θ => (loopOp (aHalf θ) m c : Module.End ℂ (ModelSpace ℂ))) = fun θ =>
      nestCap (qE θ) m c * (bundleX ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) 0 c m *
        bundleX ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) 0 m c) * jwAt (qE θ) m c * nestCup (qE θ) m c := by
    funext θ; unfold loopOp; rw [aHalf_sq]
  rw [e]
  have hcup := entryCont_nestCup (c := N) (l := m) hmN θ₀ c
  have hcap := (entryCont_nestCap (l := m) θ₀ c (N + 2 * c) (by omega)).cast (show N + 2 * c - 2 * c = N by omega)
  have hJ := entryCont_jwAt (n := N + 2 * c) (s := m) θ₀ c (by omega) hd
  have h1 := entryCont_bundleX (N := N + 2 * c) θ₀ 0 m c (by omega)
  have h2 := entryCont_bundleX (N := N + 2 * c) θ₀ 0 c m (by omega)
  exact ((hcap.mul (h2.mul h1)).mul hJ).mul hcup

/-- **The `ω`-loop** of level `r` around a bundle of `m` strands, at the angle `θ`. -/
noncomputable def omegaLoop (r m : ℕ) (θ : ℝ) : Module.End ℂ (ModelSpace ℂ) :=
  ∑ c ∈ Finset.range (r - 1), chebD (loopVal (qE θ)) c • loopOp (aHalf θ) m c

lemma omegaLoop_mem (r m : ℕ) (θ : ℝ) : omegaLoop r m θ ∈ CSub (qE θ) (m - 1) := by
  unfold omegaLoop
  refine Subalgebra.sum_mem _ fun c _ => Subalgebra.smul_mem _ ?_ _
  have := (isTLWord_loopOp (aHalf θ) m c).mem_CSub
  rwa [aHalf_sq] at this

lemma entryCont_omegaLoop {r N m : ℕ} (hr : 2 ≤ r) {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hmN : m ≤ N) :
    EntryCont N N (omegaLoop r m) θ₀ := by
  unfold omegaLoop
  have key : ∀ s : Finset ℕ, (∀ c ∈ s, c < r - 1) → EntryCont N N
      (fun θ => ∑ c ∈ s, chebD (loopVal (qE θ)) c • (loopOp (aHalf θ) m c : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨fun θ σ _ => by simp, fun σ _ τ => by simp [continuousAt_const]⟩
    | insert c s hc ih =>
      intro hs
      have hT := ((entryCont_loopOp (c := c) hmN θ₀ fun j hj => hθ₀.chebD_ne hr (by
        have := hs c (Finset.mem_insert_self c s); omega)).smul (continuous_chebD_qE c).continuousAt).add
        (ih fun c' hc' => hs c' (Finset.mem_insert_of_mem hc'))
      simpa only [Finset.sum_insert hc] using hT
  exact key _ fun c hc => Finset.mem_range.mp hc

/-- The `ω`-loop slides through a word. -/
lemma omegaLoop_mul_word (r : ℕ) (θ : ℝ) {n m : ℕ} {Z : Module.End ℂ (ModelSpace ℂ)} (hZ : IsTLWord (qE θ) n m Z) :
    omegaLoop r m θ * Z = Z * omegaLoop r n θ := by
  have hZ' : IsTLWord (aHalf θ ^ 2) n m Z := by rwa [aHalf_sq]
  unfold omegaLoop
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, loopOp_mul_word _ c hZ']

/-- **The `ω`-loop kills every band within the level but the empty one**, on every window vector, at `q = e^{iπ/r}`:
with `p_d` on the band, `1 ≤ d ≤ r - 2`, `Ω(d) · p_d · v = 0` for `v` in a window `N ≥ d`. -/
lemma omegaLoop_jwAt_root {r d N : ℕ} (hr : 2 ≤ r) (hd1 : 1 ≤ d) (hd : d ≤ r - 2) (hdN : d ≤ N)
    {v : ModelSpace ℂ} (hv : v ∈ Win ℂ N) :
    (omegaLoop r d (Real.pi / r) * jwAt (qE (Real.pi / r)) 0 d) v = 0 := by
  classical
  have hH : omegaLoop r d (Real.pi / r) * jwAt (qE (Real.pi / r)) 0 d =
      ∑ c ∈ Finset.range (r - 1), chebD (loopVal (qE (Real.pi / r))) c • hopfOp (aHalf (Real.pi / r)) d c := by
    unfold omegaLoop
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [smul_mul_assoc, ← aHalf_sq, loopOp_mul_jwAt]
  rw [hH]
  ext σ
  rw [apply_eq_sum_winSet hv]
  refine Finset.sum_eq_zero fun τ hτ => ?_
  have h0 := omega_hopf_root hr hd1 hd hdN τ (mem_winSet.mp hτ)
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]
  rw [h0]
  simp

private lemma eq_smul_of_mem_CSub_zero'' (q : ℂˣ) {X : Module.End ℂ (ModelSpace ℂ)} (hX : X ∈ CSub q 0) :
    X = closedVal X • 1 := by
  have he : {x : Module.End ℂ (ModelSpace ℂ) | ∃ j < 0, x = modelE q j} = ∅ := by
    ext x; simp
  simp only [CSub, tlSub, he, Algebra.adjoin_empty] at hX
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hX
  rw [Algebra.algebraMap_eq_smul_one, closedVal_smul, closedVal_one, mul_one]

/-- Around the empty band the `ω`-loop is the scalar `Σ_{c ≤ r-2} Δ_c²`. -/
lemma omegaLoop_zero_root {r : ℕ} (hr : 2 ≤ r) :
    omegaLoop r 0 (Real.pi / r) = (∑ c ∈ Finset.range (r - 1),
      chebD (loopVal (qE (Real.pi / r))) c * chebD (loopVal (qE (Real.pi / r))) c) • 1 := by
  have hθ₀ : IsRootAngle r (Real.pi / r) := Or.inl rfl
  have hmem := omegaLoop_mem r 0 (Real.pi / r)
  rw [eq_smul_of_mem_CSub_zero'' _ hmem]
  congr 1
  unfold omegaLoop closedVal
  rw [LinearMap.sum_apply, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc' := Finset.mem_range.mp hc
  rw [LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul]
  congr 1
  have e : (loopOp (aHalf (Real.pi / r)) 0 c : Module.End ℂ (ModelSpace ℂ)) =
      nestCap (qE (Real.pi / r)) 0 c * jwAt (qE (Real.pi / r)) 0 c * nestCup (qE (Real.pi / r)) 0 c := by
    unfold loopOp
    rw [bundleX_zero_block, aHalf_sq]
    simp [bundleX]
  rw [e]
  exact closedVal_trace_jw _ c (fun j hj => hθ₀.chebD_ne hr (by omega)) c le_rfl

/-- The vacuum lies in every window. -/
private lemma vac_mem_Win (N : ℕ) : vac ℂ ∈ Win ℂ N :=
  single_mem_Win (fun _ _ => rfl) 1

/-- **One channel under the `ω`-loop**: for a channel `i` within the level, the loop around the two bands slides
onto the band of colour `d = a + b - 2i`; it is `0` for `d ≥ 1` and `Σ_c Δ_c²` for `d = 0`. -/
lemma closedVal_omega_channel_root {r a b i : ℕ} (hr : 2 ≤ r) (hia : i ≤ a) (hib : i ≤ b)
    (hlev : a + b - i ≤ r - 2) {X Y : Module.End ℂ (ModelSpace ℂ)}
    (hY : Y ∈ CSub (qE (Real.pi / r)) (a + b - 1)) :
    closedVal (nestCap (qE (Real.pi / r)) 0 (a + b) * (X * omegaLoop r (a + b) (Real.pi / r)) *
        (Vop (qE (Real.pi / r)) a b i * Wop (qE (Real.pi / r)) a b i) * Y * nestCup (qE (Real.pi / r)) 0 (a + b)) =
      if a + b - 2 * i = 0 then (∑ c ∈ Finset.range (r - 1),
        chebD (loopVal (qE (Real.pi / r))) c * chebD (loopVal (qE (Real.pi / r))) c) *
          closedVal (nestCap (qE (Real.pi / r)) 0 (a + b) * X *
            (Vop (qE (Real.pi / r)) a b i * Wop (qE (Real.pi / r)) a b i) * Y * nestCup (qE (Real.pi / r)) 0 (a + b))
      else 0 := by
  have hV : IsTLWord (qE (Real.pi / r)) (a + b - 2 * i) (a + b) (Vop (qE (Real.pi / r)) a b i) := by
    have := isTLWord_sh_Vop (qE (Real.pi / r)) (p := 0) (m := a + b - 2 * i) hia hib (by omega)
    rwa [sh_zero_left, show a + b - 2 * i + 2 * i = a + b by omega] at this
  have hslide : omegaLoop r (a + b) (Real.pi / r) * Vop (qE (Real.pi / r)) a b i =
      Vop (qE (Real.pi / r)) a b i * omegaLoop r (a + b - 2 * i) (Real.pi / r) :=
    omegaLoop_mul_word r (Real.pi / r) hV
  split_ifs with h0
  · -- the empty channel
    have hz : omegaLoop r (a + b - 2 * i) (Real.pi / r) = (∑ c ∈ Finset.range (r - 1),
        chebD (loopVal (qE (Real.pi / r))) c * chebD (loopVal (qE (Real.pi / r))) c) • 1 := by
      rw [h0]; exact omegaLoop_zero_root hr
    have e : nestCap (qE (Real.pi / r)) 0 (a + b) * (X * omegaLoop r (a + b) (Real.pi / r)) *
        (Vop (qE (Real.pi / r)) a b i * Wop (qE (Real.pi / r)) a b i) * Y * nestCup (qE (Real.pi / r)) 0 (a + b) =
        (∑ c ∈ Finset.range (r - 1),
          chebD (loopVal (qE (Real.pi / r))) c * chebD (loopVal (qE (Real.pi / r))) c) •
          (nestCap (qE (Real.pi / r)) 0 (a + b) * X *
            (Vop (qE (Real.pi / r)) a b i * Wop (qE (Real.pi / r)) a b i) * Y * nestCup (qE (Real.pi / r)) 0 (a + b)) := by
      rw [mul_assoc (nestCap _ _ _) (X * _), mul_assoc X, ← mul_assoc (omegaLoop _ _ _), hslide, hz, mul_smul_comm, mul_one]
      simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
    rw [e, closedVal_smul]
  · -- a nonzero channel
    have hd1 : 1 ≤ a + b - 2 * i := by omega
    have hT : IsTLWord (qE (Real.pi / r)) 0 (2 * (a + b) - 2 * i)
        (nestCap (qE (Real.pi / r)) (a - i) i * Qab (qE (Real.pi / r)) a b * Y * nestCup (qE (Real.pi / r)) 0 (a + b)) := by
      have hcup := isTLWord_nestCup (qE (Real.pi / r)) (l := 0) (m := 0) le_rfl (a + b)
      have hYw : IsTLWord (qE (Real.pi / r)) (0 + 2 * (a + b)) (0 + 2 * (a + b)) Y :=
        isTLWord_of_mem (tlSub_mono (by omega) hY)
      have hQ : IsTLWord (qE (Real.pi / r)) (0 + 2 * (a + b)) (0 + 2 * (a + b)) (Qab (qE (Real.pi / r)) a b) := by
        unfold Qab
        exact (isTLWord_jwAt _ (s := 0) (n := a) (by omega)).mul (isTLWord_jwAt _ (s := a) (n := b) (by omega))
      have hcap := isTLWord_nestCap (qE (Real.pi / r)) (l := a - i) (m := 2 * (a + b) - 2 * i) (by omega) i
      rw [show 2 * (a + b) - 2 * i + 2 * i = 0 + 2 * (a + b) by omega] at hcap
      exact ((hcap.mul hQ).mul hYw).mul hcup
    have hu := hT.preserves _ (vac_mem_Win 0)
    have hzero := omegaLoop_jwAt_root hr hd1 (by omega) (by omega) hu
    have e : nestCap (qE (Real.pi / r)) 0 (a + b) * (X * omegaLoop r (a + b) (Real.pi / r)) *
        (Vop (qE (Real.pi / r)) a b i * Wop (qE (Real.pi / r)) a b i) * Y * nestCup (qE (Real.pi / r)) 0 (a + b) =
        (nestCap (qE (Real.pi / r)) 0 (a + b) * X * Vop (qE (Real.pi / r)) a b i) *
          (omegaLoop r (a + b - 2 * i) (Real.pi / r) * jwAt (qE (Real.pi / r)) 0 (a + b - 2 * i)) *
          (nestCap (qE (Real.pi / r)) (a - i) i * Qab (qE (Real.pi / r)) a b * Y *
            nestCup (qE (Real.pi / r)) 0 (a + b)) := by
      rw [mul_assoc (nestCap _ _ _) (X * _), mul_assoc X, ← mul_assoc (omegaLoop _ _ _), hslide, Wop]
      simp only [mul_assoc]
    rw [e]
    unfold closedVal
    rw [Module.End.mul_apply, Module.End.mul_apply, hzero, map_zero, Finsupp.zero_apply]

/-- **The `ω`-loop around two bands at the root of unity.** At `q = e^{iπ/r}`, `1 ≤ a, b ≤ r - 2`, for families `X`,
`Y` in the Temperley–Lieb algebra on `a + b` strands with continuous entries, the rainbow closure of
`X · Ω(a + b) · Q(a, b) · Y` vanishes unless `a = b`, and for `a = b` it is `Σ_{c ≤ r-2} Δ_c²` times `κ_a⁻¹` times the
closure through the vacuum channel `V(a, a; a) W(a, a; a)`. -/
theorem closedVal_omega_Qab_root {r a b : ℕ} (hr : 2 ≤ r) (ha : 1 ≤ a) (hb : 1 ≤ b) (ha' : a ≤ r - 2)
    (hb' : b ≤ r - 2) {X Y : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hX : ∀ θ, X θ ∈ CSub (qE θ) (a + b - 1)) (hY : ∀ θ, Y θ ∈ CSub (qE θ) (a + b - 1))
    (hXn : EntryCont (a + b) (a + b) X (Real.pi / r)) (hYn : EntryCont (a + b) (a + b) Y (Real.pi / r))
    (hX2 : EntryCont (2 * (a + b)) (2 * (a + b)) X (Real.pi / r))
    (hY2 : EntryCont (2 * (a + b)) (2 * (a + b)) Y (Real.pi / r)) :
    closedVal (nestCap (qE (Real.pi / r)) 0 (a + b) * X (Real.pi / r) * omegaLoop r (a + b) (Real.pi / r) *
        Qab (qE (Real.pi / r)) a b * Y (Real.pi / r) * nestCup (qE (Real.pi / r)) 0 (a + b)) =
      if a = b then (∑ c ∈ Finset.range (r - 1),
        chebD (loopVal (qE (Real.pi / r))) c * chebD (loopVal (qE (Real.pi / r))) c) *
          (kapRec (qE (Real.pi / r)) a b a)⁻¹ *
          closedVal (nestCap (qE (Real.pi / r)) 0 (a + b) * X (Real.pi / r) *
            (Vop (qE (Real.pi / r)) a b a * Wop (qE (Real.pi / r)) a b a) * Y (Real.pi / r) *
              nestCup (qE (Real.pi / r)) 0 (a + b))
      else 0 := by
  have hθ₀ : IsRootAngle r (Real.pi / r) := Or.inl rfl
  have hX' : ∀ θ, X θ * omegaLoop r (a + b) θ ∈ CSub (qE θ) (a + b - 1) :=
    fun θ => Subalgebra.mul_mem _ (hX θ) (omegaLoop_mem r (a + b) θ)
  have hX'n : EntryCont (a + b) (a + b) (fun θ => X θ * omegaLoop r (a + b) θ) (Real.pi / r) :=
    hXn.mul (entryCont_omegaLoop hr hθ₀ le_rfl)
  have hX'2 : EntryCont (2 * (a + b)) (2 * (a + b)) (fun θ => X θ * omegaLoop r (a + b) θ) (Real.pi / r) :=
    hX2.mul (entryCont_omegaLoop hr hθ₀ (by omega))
  have key := closedVal_Qab_root hθ₀ hr ha hb ha' hb' hX' hY hX'n hYn hX'2 hY2
  rw [mul_assoc (nestCap _ _ _) (X _), key]
  rw [Finset.sum_congr rfl fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    rw [closedVal_omega_channel_root hr (by omega) (by omega) hi.2 (hY _)]]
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

end Lightlike.TV
