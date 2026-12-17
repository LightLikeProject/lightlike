import Lightlike.TuraevViro.HopfLinkRoot
import Lightlike.TemperleyLieb.TwistDual
import Lightlike.TemperleyLieb.CrossingInverse

/-!
# A curl on a band at the root of unity, for every colour within the level

`Lightlike.Diagram.BandCurl` removes a curl on a band of colour `m` (Reidemeister I with the twist factor
`θ(m) = twistEig a m m m`). It assumes the quantum integers are nonzero up to `2m + 1`, so at `q = e^{±iπ/r}`
it covers only `2m + 1 ≤ r - 2`. Here the four forms hold for every colour `m ≤ r - 2`, at a root angle `θ₀`
(`IsRootAngle r θ₀`) with crossing parameter `a = aHalf θ₀`, on every window:

* `bundleX_curl_cup_root`, `bundleX_curl_cup_inv_root`: `X_±(s; m, m) · sh_s V(m, m; m) = θ(m)^{±1} • sh_s V(m, m; m)`;
* `bundleX_curl_cap_root`, `bundleX_curl_cap_inv_root`: `sh_s W(m, m; m) · X_±(s; m, m) = θ(m)^{±1} • sh_s W(m, m; m)`.

Method (as `hopfOp_root`): at `(m, m; m)` the vertex is `(p_m ⊗ p_m)` times `m` nested cups, with no projector above
`p_m`. So both sides have continuous entries in `θ` at `θ₀` (`entryCont_sh_Vop_self`, `entryCont_sh_Wop_self`,
`entryCont_bundleX`, and the inverse crossings `entryCont_bundleX_inv`). The generic identity holds on a punctured
neighbourhood of `θ₀` (`eventually_generic`), so it passes to the limit.
-/

open Filter Topology Finsupp

namespace Lightlike.TV

open Lightlike.TemperleyLieb

section Generic

variable {k : Type*} [Field k]

private lemma twistEig_self_ne_zero' (a : kˣ) (m : ℕ) : twistEig a m m m ≠ 0 := by
  have e : twistEig a m m m = (-((a : k)⁻¹ ^ (m + 2))) ^ m := by simp [twistEig]
  rw [e]
  exact pow_ne_zero _ (neg_ne_zero.2 (pow_ne_zero _ (inv_ne_zero a.ne_zero)))

private lemma strandT_mul_bundleX_inv_one' (a : kˣ) (t : ℕ) : ∀ m,
    strandT (a : k) (eA a) t m * bundleX ((a : k)⁻¹) (eA a) t 1 m = 1
  | 0 => by simp [bundleX, strandT]
  | m + 1 => by
    have hc : cross (a : k) (eA a) (t + m) * cross ((a : k)⁻¹) (eA a) (t + m) = 1 := by
      have := cross_mul_crossInv (a := (a : k)) a.ne_zero (isTL_eA a) (t + m)
      simpa [crossInv, cross, inv_inv] using this
    simp only [bundleX, strandT, one_mul]
    rw [show t + m + 0 = t + m by ring, mul_assoc, ← mul_assoc (cross _ _ _), hc, one_mul,
      strandT_mul_bundleX_inv_one' a t m]

private lemma bundleX_mul_inv' (a : kˣ) (s m : ℕ) : ∀ b,
    bundleX (a : k) (eA a) s m b * bundleX ((a : k)⁻¹) (eA a) s b m = 1
  | 0 => by simp [bundleX, bundleX_zero_block_gen]
  | b + 1 => by
    rw [bundleX_split_last (isTL_eA_inv a) s b m, bundleX]
    calc strandT (a : k) (eA a) (s + b) m * bundleX (a : k) (eA a) s m b *
          (bundleX ((a : k)⁻¹) (eA a) s b m * bundleX ((a : k)⁻¹) (eA a) (s + b) 1 m)
        = strandT (a : k) (eA a) (s + b) m * (bundleX (a : k) (eA a) s m b * bundleX ((a : k)⁻¹) (eA a) s b m) *
            bundleX ((a : k)⁻¹) (eA a) (s + b) 1 m := by simp only [mul_assoc]
      _ = 1 := by rw [bundleX_mul_inv' a s m b, mul_one, strandT_mul_bundleX_inv_one']

private lemma curl_cup (a : kˣ) (s m : ℕ) {N : ℕ} (hd : ∀ j, j < N → chebD (loopVal (a ^ 2)) j ≠ 0)
    (hN : m + m + 2 ≤ N) :
    bundleX (a : k) (eA a) s m m * sh s (Vop (a ^ 2) m m m) = twistEig a m m m • sh s (Vop (a ^ 2) m m m) := by
  have h := congrArg (sh s) (twist_Vop' a (le_refl m) (le_refl m) hd hN)
  rwa [sh_mul, sh_bundleX, sh_smul] at h

private lemma curl_cap (a : kˣ) (s m : ℕ) {N : ℕ} (hd : ∀ j, j < N → chebD (loopVal (a ^ 2)) j ≠ 0)
    (hN : m + m + 2 ≤ N) :
    sh s (Wop (a ^ 2) m m m) * bundleX (a : k) (eA a) s m m = twistEig a m m m • sh s (Wop (a ^ 2) m m m) := by
  have h := congrArg (sh s) (twist_Wop' a (le_refl m) (le_refl m) hd hN)
  rwa [sh_mul, sh_bundleX, sh_smul] at h

private lemma curl_cup_inv (a : kˣ) (s m : ℕ) {N : ℕ} (hd : ∀ j, j < N → chebD (loopVal (a ^ 2)) j ≠ 0)
    (hN : m + m + 2 ≤ N) :
    bundleX ((a : k)⁻¹) (eA a) s m m * sh s (Vop (a ^ 2) m m m) =
      (twistEig a m m m)⁻¹ • sh s (Vop (a ^ 2) m m m) := by
  have hc := twistEig_self_ne_zero' a m
  have h := curl_cup a s m hd hN
  calc bundleX ((a : k)⁻¹) (eA a) s m m * sh s (Vop (a ^ 2) m m m)
      = (twistEig a m m m)⁻¹ • (twistEig a m m m • (bundleX ((a : k)⁻¹) (eA a) s m m *
          sh s (Vop (a ^ 2) m m m))) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    _ = (twistEig a m m m)⁻¹ • (bundleX ((a : k)⁻¹) (eA a) s m m *
          (bundleX (a : k) (eA a) s m m * sh s (Vop (a ^ 2) m m m))) := by rw [h, mul_smul_comm]
    _ = (twistEig a m m m)⁻¹ • sh s (Vop (a ^ 2) m m m) := by
        rw [← mul_assoc, bundleX_inv_mul a s m m, one_mul]

private lemma curl_cap_inv (a : kˣ) (s m : ℕ) {N : ℕ} (hd : ∀ j, j < N → chebD (loopVal (a ^ 2)) j ≠ 0)
    (hN : m + m + 2 ≤ N) :
    sh s (Wop (a ^ 2) m m m) * bundleX ((a : k)⁻¹) (eA a) s m m =
      (twistEig a m m m)⁻¹ • sh s (Wop (a ^ 2) m m m) := by
  have hc := twistEig_self_ne_zero' a m
  have h := curl_cap a s m hd hN
  calc sh s (Wop (a ^ 2) m m m) * bundleX ((a : k)⁻¹) (eA a) s m m
      = (twistEig a m m m)⁻¹ • (twistEig a m m m • (sh s (Wop (a ^ 2) m m m) *
          bundleX ((a : k)⁻¹) (eA a) s m m)) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    _ = (twistEig a m m m)⁻¹ • (sh s (Wop (a ^ 2) m m m) * bundleX (a : k) (eA a) s m m *
          bundleX ((a : k)⁻¹) (eA a) s m m) := by rw [h, smul_mul_assoc]
    _ = (twistEig a m m m)⁻¹ • sh s (Wop (a ^ 2) m m m) := by
        rw [mul_assoc, bundleX_mul_inv' a s m m, mul_one]

end Generic

/-- The vertex `sh_s V(m, m; m)` has continuous entries in `θ`, from the window `n ≥ s` to the window `n + 2m`. -/
lemma entryCont_sh_Vop_self {s m n : ℕ} (θ₀ : ℝ) (h : s ≤ n) (hd : ∀ j, j < m + 1 → chebD (loopVal (qE θ₀)) j ≠ 0) :
    EntryCont n (n + 2 * m) (fun θ => sh s (Vop (qE θ) m m m : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  have e : (fun θ => sh s (Vop (qE θ) m m m : Module.End ℂ (ModelSpace ℂ))) = fun θ =>
      jwAt (qE θ) (0 + s) m * jwAt (qE θ) (m + s) m * nestCup (qE θ) (m - m + s) m *
        jwAt (qE θ) (0 + s) (m + m - 2 * m) := by
    funext θ; unfold Vop Qab; rw [sh_mul, sh_mul, sh_mul, sh_jwAt, sh_jwAt, sh_nestCup, sh_jwAt]
  rw [e]
  have j1 := entryCont_jwAt (n := n + 2 * m) (s := 0 + s) θ₀ m (by omega) (fun j hj => hd j (by omega))
  have j2 := entryCont_jwAt (n := n + 2 * m) (s := m + s) θ₀ m (by omega) (fun j hj => hd j (by omega))
  have c := entryCont_nestCup (l := m - m + s) (c := n) (by omega) θ₀ m
  have j3 := entryCont_jwAt (n := n) (s := 0 + s) θ₀ (m + m - 2 * m) (by omega) (fun j hj => hd j (by omega))
  exact ((j1.mul j2).mul c).mul j3

/-- The dual vertex `sh_s W(m, m; m)` has continuous entries in `θ`, from the window `n + 2m` to `n ≥ s`. -/
lemma entryCont_sh_Wop_self {s m n : ℕ} (θ₀ : ℝ) (h : s ≤ n) (hd : ∀ j, j < m + 1 → chebD (loopVal (qE θ₀)) j ≠ 0) :
    EntryCont (n + 2 * m) n (fun θ => sh s (Wop (qE θ) m m m : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  have e : (fun θ => sh s (Wop (qE θ) m m m : Module.End ℂ (ModelSpace ℂ))) = fun θ =>
      jwAt (qE θ) (0 + s) (m + m - 2 * m) * nestCap (qE θ) (m - m + s) m *
        (jwAt (qE θ) (0 + s) m * jwAt (qE θ) (m + s) m) := by
    funext θ; unfold Wop Qab; rw [sh_mul, sh_mul, sh_mul, sh_jwAt, sh_nestCap, sh_jwAt, sh_jwAt]
  rw [e]
  have j1 := entryCont_jwAt (n := n) (s := 0 + s) θ₀ (m + m - 2 * m) (by omega) (fun j hj => hd j (by omega))
  have c : EntryCont (n + 2 * m) n (fun θ => (nestCap (qE θ) (m - m + s) m : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    (entryCont_nestCap (l := m - m + s) θ₀ m (n + 2 * m) (by omega)).cast (by omega)
  have j2 := entryCont_jwAt (n := n + 2 * m) (s := 0 + s) θ₀ m (by omega) (fun j hj => hd j (by omega))
  have j3 := entryCont_jwAt (n := n + 2 * m) (s := m + s) θ₀ m (by omega) (fun j hj => hd j (by omega))
  exact (j1.mul c).mul (j2.mul j3)

private lemma entryCont_cross_inv {N j : ℕ} (hj : j + 2 ≤ N) (θ₀ : ℝ) :
    EntryCont N N (fun θ => cross ((aHalf θ : ℂˣ) : ℂ)⁻¹ (eA (aHalf θ)) j) θ₀ := by
  have e : (fun θ => cross ((aHalf θ : ℂˣ) : ℂ)⁻¹ (eA (aHalf θ)) j) = fun θ =>
      ((aHalf θ : ℂˣ) : ℂ)⁻¹ • (1 : Module.End ℂ (ModelSpace ℂ)) + ((aHalf θ : ℂˣ) : ℂ) • modelE (qE θ) j := by
    funext θ; simp only [cross, eA, aHalf_sq, inv_inv]
  rw [e]
  exact ((EntryCont.one N θ₀).smul continuous_coe_aHalf_inv.continuousAt).add
    ((entryCont_modelE hj θ₀).smul continuous_coe_aHalf.continuousAt)

private lemma entryCont_strandT_inv {N : ℕ} (θ₀ : ℝ) (s : ℕ) : ∀ n, s + n + 1 ≤ N →
    EntryCont N N (fun θ => strandT ((aHalf θ : ℂˣ) : ℂ)⁻¹ (eA (aHalf θ)) s n) θ₀ := by
  intro n
  induction n with
  | zero => intro _; exact EntryCont.one N θ₀
  | succ n ih =>
    intro h
    have e : (fun θ => strandT ((aHalf θ : ℂˣ) : ℂ)⁻¹ (eA (aHalf θ)) s (n + 1)) = fun θ =>
        strandT ((aHalf θ : ℂˣ) : ℂ)⁻¹ (eA (aHalf θ)) s n * cross ((aHalf θ : ℂˣ) : ℂ)⁻¹ (eA (aHalf θ)) (s + n) := rfl
    rw [e]; exact (ih (by omega)).mul (entryCont_cross_inv (by omega) θ₀)

/-- The inverse bundle crossing `X⁻(s; m, n)` has continuous entries in `θ` at the crossing parameter `aHalf θ`. -/
private lemma entryCont_bundleX_inv {N : ℕ} (θ₀ : ℝ) (s m : ℕ) : ∀ n, s + m + n ≤ N →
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
    · exact (entryCont_strandT_inv θ₀ (s + n) m (by omega)).mul (ih (by omega))

lemma continuousAt_twistEig_aHalf_self (m : ℕ) (θ₀ : ℝ) :
    ContinuousAt (fun θ => twistEig (aHalf θ) m m m) θ₀ := by
  unfold twistEig
  exact ((((continuous_coe_aHalf_inv.pow (m + 2)).neg).pow _).mul
    (((continuous_coe_aHalf.pow _).mul (continuous_coe_aHalf_inv.pow _)).pow _)).continuousAt

lemma continuousAt_twistEig_aHalf_self_inv (m : ℕ) (θ₀ : ℝ) :
    ContinuousAt (fun θ => (twistEig (aHalf θ) m m m)⁻¹) θ₀ :=
  (continuousAt_twistEig_aHalf_self m θ₀).inv₀ (twistEig_self_ne_zero' _ m)

/-- The limit step shared by the four curls: an identity `F θ = c θ • G θ` of operators with continuous entries at
`θ₀`, holding on a punctured neighbourhood of `θ₀`, holds at `θ₀` on the window. -/
lemma eq_smul_of_eventually {n p : ℕ} {F G : ℝ → Module.End ℂ (ModelSpace ℂ)} {c : ℝ → ℂ} {θ₀ : ℝ}
    (hF : EntryCont n p F θ₀) (hG : EntryCont n p G θ₀) (hc : ContinuousAt c θ₀)
    (hgen : ∀ᶠ θ in 𝓝[≠] θ₀, F θ = c θ • G θ) :
    ∀ σ ∈ tailZero n, F θ₀ (single σ 1) = c θ₀ • G θ₀ (single σ 1) := by
  intro σ hσ
  ext τ
  have hL := (hF.cont σ hσ τ).tendsto.mono_left (nhdsWithin_le_nhds (s := {θ₀}ᶜ))
  have hR := ((hc.mul (hG.cont σ hσ τ)).tendsto).mono_left (nhdsWithin_le_nhds (s := {θ₀}ᶜ))
  refine tendsto_nhds_unique hL (hR.congr' ?_) |>.trans ?_
  · filter_upwards [hgen] with θ hθ
    rw [hθ, LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul]; rfl
  · rw [Finsupp.smul_apply, smul_eq_mul]; rfl

/-- **A curl on a cup at the root of unity, direct crossing**: for every colour `m ≤ r - 2`,
`X(s; m, m) · sh_s V(m, m; m) = θ(m) • sh_s V(m, m; m)` on the window `n ≥ s`. -/
theorem bundleX_curl_cup_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {s m n : ℕ}
    (hm : m ≤ r - 2) (hs : s ≤ n) :
    ∀ σ ∈ tailZero n, (bundleX ((aHalf θ₀ : ℂˣ) : ℂ) (eA (aHalf θ₀)) s m m * sh s (Vop (qE θ₀) m m m))
      (single σ 1) = twistEig (aHalf θ₀) m m m • sh s (Vop (qE θ₀) m m m) (single σ 1) := by
  have hd : ∀ j, j < m + 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hV : EntryCont n (n + 2 * m) (fun θ => sh s (Vop (qE θ) m m m : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    entryCont_sh_Vop_self θ₀ hs hd
  refine eq_smul_of_eventually ((entryCont_bundleX (N := n + 2 * m) θ₀ s m m (by omega)).mul hV) hV
    (continuousAt_twistEig_aHalf_self m θ₀) ?_
  filter_upwards [eventually_generic θ₀ (m + m + 2)] with θ hG
  have := curl_cup (k := ℂ) (aHalf θ) s m (N := m + m + 2)
    (fun j hj => by rw [aHalf_sq]; exact hG.1 j (by omega)) le_rfl
  rwa [aHalf_sq] at this

/-- **A curl on a cup at the root of unity, inverse crossing**: for every colour `m ≤ r - 2`,
`X⁻(s; m, m) · sh_s V(m, m; m) = θ(m)⁻¹ • sh_s V(m, m; m)` on the window `n ≥ s`. -/
theorem bundleX_curl_cup_inv_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {s m n : ℕ}
    (hm : m ≤ r - 2) (hs : s ≤ n) :
    ∀ σ ∈ tailZero n, (bundleX ((aHalf θ₀ : ℂˣ) : ℂ)⁻¹ (eA (aHalf θ₀)) s m m * sh s (Vop (qE θ₀) m m m))
      (single σ 1) = (twistEig (aHalf θ₀) m m m)⁻¹ • sh s (Vop (qE θ₀) m m m) (single σ 1) := by
  have hd : ∀ j, j < m + 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hV : EntryCont n (n + 2 * m) (fun θ => sh s (Vop (qE θ) m m m : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    entryCont_sh_Vop_self θ₀ hs hd
  refine eq_smul_of_eventually ((entryCont_bundleX_inv (N := n + 2 * m) θ₀ s m m (by omega)).mul hV) hV
    (continuousAt_twistEig_aHalf_self_inv m θ₀) ?_
  filter_upwards [eventually_generic θ₀ (m + m + 2)] with θ hG
  have := curl_cup_inv (k := ℂ) (aHalf θ) s m (N := m + m + 2)
    (fun j hj => by rw [aHalf_sq]; exact hG.1 j (by omega)) le_rfl
  rwa [aHalf_sq] at this

/-- **A curl on a cap at the root of unity, direct crossing**: for every colour `m ≤ r - 2`,
`sh_s W(m, m; m) · X(s; m, m) = θ(m) • sh_s W(m, m; m)` on the window `n + 2m`, `n ≥ s`. -/
theorem bundleX_curl_cap_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {s m n : ℕ}
    (hm : m ≤ r - 2) (hs : s ≤ n) :
    ∀ σ ∈ tailZero (n + 2 * m), (sh s (Wop (qE θ₀) m m m) * bundleX ((aHalf θ₀ : ℂˣ) : ℂ) (eA (aHalf θ₀)) s m m)
      (single σ 1) = twistEig (aHalf θ₀) m m m • sh s (Wop (qE θ₀) m m m) (single σ 1) := by
  have hd : ∀ j, j < m + 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hW : EntryCont (n + 2 * m) n (fun θ => sh s (Wop (qE θ) m m m : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    entryCont_sh_Wop_self θ₀ hs hd
  refine eq_smul_of_eventually (hW.mul (entryCont_bundleX (N := n + 2 * m) θ₀ s m m (by omega))) hW
    (continuousAt_twistEig_aHalf_self m θ₀) ?_
  filter_upwards [eventually_generic θ₀ (m + m + 2)] with θ hG
  have := curl_cap (k := ℂ) (aHalf θ) s m (N := m + m + 2)
    (fun j hj => by rw [aHalf_sq]; exact hG.1 j (by omega)) le_rfl
  rwa [aHalf_sq] at this

/-- **A curl on a cap at the root of unity, inverse crossing**: for every colour `m ≤ r - 2`,
`sh_s W(m, m; m) · X⁻(s; m, m) = θ(m)⁻¹ • sh_s W(m, m; m)` on the window `n + 2m`, `n ≥ s`. -/
theorem bundleX_curl_cap_inv_root {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {s m n : ℕ}
    (hm : m ≤ r - 2) (hs : s ≤ n) :
    ∀ σ ∈ tailZero (n + 2 * m), (sh s (Wop (qE θ₀) m m m) * bundleX ((aHalf θ₀ : ℂˣ) : ℂ)⁻¹ (eA (aHalf θ₀)) s m m)
      (single σ 1) = (twistEig (aHalf θ₀) m m m)⁻¹ • sh s (Wop (qE θ₀) m m m) (single σ 1) := by
  have hd : ∀ j, j < m + 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  have hW : EntryCont (n + 2 * m) n (fun θ => sh s (Wop (qE θ) m m m : Module.End ℂ (ModelSpace ℂ))) θ₀ :=
    entryCont_sh_Wop_self θ₀ hs hd
  refine eq_smul_of_eventually (hW.mul (entryCont_bundleX_inv (N := n + 2 * m) θ₀ s m m (by omega))) hW
    (continuousAt_twistEig_aHalf_self_inv m θ₀) ?_
  filter_upwards [eventually_generic θ₀ (m + m + 2)] with θ hG
  have := curl_cap_inv (k := ℂ) (aHalf θ) s m (N := m + m + 2)
    (fun j hj => by rw [aHalf_sq]; exact hG.1 j (by omega)) le_rfl
  rwa [aHalf_sq] at this

end Lightlike.TV
