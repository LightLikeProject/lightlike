import Lightlike.TuraevViro.BandInnerRoot
import Lightlike.TemperleyLieb.RungRecouplingZero

/-!
# The `ω`-loop cuts four strands at the root of unity

The encirclement step of Roberts' chain-mail argument (Crane–Kauffman–Yetter, Figure 32): at `q = e^{iπ/r}` an
`ω`-loop around the two band pairs `(a, b)` and `(c, d)` of a closed word is cut. Fuse each pair into its channels
within the level (`closedVal_inner_band_Qab_root`). The loop then slides onto the two channel bands
(`omegaLoop_mul_word`), and the two-band encirclement keeps only equal channels and their vacuum
(`closedVal_omega_front_all_root`).

The cut (`closedVal_omega_four_root`):
`⟨T · Ω(a+b+c+d) Q(a,b) sh_{a+b} Q(c,d) · B⟩ = Σ_{j,i} κ_j⁻¹ κ_i⁻¹ [e = f] (Σ_c Δ_c²) κ⁻¹ ⟨T · V_i sh_e V_j · V W · sh_e W_j W_i · B⟩`
with `e = a + b - 2i`, `f = c + d - 2j`, `V W = V(e, e; e) W(e, e; e)` the cut of the channel pair. The same cut holds
at any position `sh_s` of a closed word (`closedVal_omega_four_sh_root`).

`closedVal_omega_front_all_root` is the two-band encirclement for all `0 ≤ a, b ≤ r - 2`; an empty band is the
projector case (`omegaLoop_jwAt_root`, `omegaLoop_zero_root`).
-/

open Filter Topology Finsupp

namespace Lightlike.TV

open Lightlike.TemperleyLieb


/-- The empty band: `Q(0, b) = p_b`. -/
private lemma Qab_zero_left {k : Type*} [Field k] (q : kˣ) (b : ℕ) :
    (Qab q 0 b : Module.End k (ModelSpace k)) = jwAt q 0 b := by
  rw [Qab, jwAt_zero_len, one_mul]

private lemma Qab_zero_right {k : Type*} [Field k] (q : kˣ) (a : ℕ) :
    (Qab q a 0 : Module.End k (ModelSpace k)) = jwAt q 0 a := by
  rw [Qab, jwAt_zero_len, mul_one]

/-- The `ω`-loop around a single projected band of a closed word. -/
private lemma closedVal_omega_single_root {r d t : ℕ} (hr : 2 ≤ r) (hd : d ≤ r - 2) {T B : Module.End ℂ (ModelSpace ℂ)}
    (hB : IsTLWord (qE (Real.pi / r)) 0 (d + t) B) :
    closedVal (T * (omegaLoop r d (Real.pi / r) * jwAt (qE (Real.pi / r)) 0 d) * B) =
      if d = 0 then (∑ c ∈ Finset.range (r - 1),
        chebD (loopVal (qE (Real.pi / r))) c * chebD (loopVal (qE (Real.pi / r))) c) * closedVal (T * B)
      else 0 := by
  split_ifs with h0
  · subst h0
    rw [omegaLoop_zero_root hr, jwAt_zero_len, mul_one, mul_smul_comm, mul_one, smul_mul_assoc, closedVal_smul]
  · have hv : vac ℂ ∈ Win ℂ 0 := single_mem_Win (fun _ _ => rfl) 1
    have hu := hB.preserves (vac ℂ) hv
    have hzero := omegaLoop_jwAt_root hr (by omega) hd (by omega) hu
    unfold closedVal
    rw [Module.End.mul_apply, Module.End.mul_apply, hzero, map_zero, Finsupp.zero_apply]

/-- **The two-band encirclement at the front of a closed word, for all colours within the level** (an empty band
allowed), at `q = e^{iπ/r}`. -/
theorem closedVal_omega_front_all_root {r t a b : ℕ} (hr : 2 ≤ r) (ha' : a ≤ r - 2) (hb' : b ≤ r - 2)
    {T B : ℝ → Module.End ℂ (ModelSpace ℂ)}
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
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [Qab_zero_left]
    have h := closedVal_omega_single_root (d := b) (t := t) (T := T (Real.pi / r)) (B := B (Real.pi / r)) hr hb'
      (by simpa using hB (Real.pi / r))
    simp only [zero_add]
    rw [h]
    split_ifs with h1 h2 h2
    · subst h1
      simp [kapRec, Vop, Wop, Qab, nestCup, nestCap, jwAt_zero_len]
    · omega
    · omega
    · rfl
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [Qab_zero_right]
    have h := closedVal_omega_single_root (d := a) (t := t) (T := T (Real.pi / r)) (B := B (Real.pi / r)) hr ha'
      (by simpa using hB (Real.pi / r))
    simp only [add_zero]
    rw [h, ite_eq_right_iff.mpr (fun h => absurd h (show ¬a = 0 by omega)),
      ite_eq_right_iff.mpr (fun h => absurd h (show ¬a = 0 by omega))]
  exact closedVal_omega_front_root hr ha hb ha' hb' hT hB hTc hBc


private lemma isTLWord_Qab' {k : Type*} [Field k] (q : kˣ) {a b N : ℕ} (h : a + b ≤ N) :
    IsTLWord q N N (Qab q a b : Module.End k (ModelSpace k)) := by
  unfold Qab
  exact (isTLWord_jwAt q (s := 0) (n := a) (by omega)).mul (isTLWord_jwAt q (s := a) (n := b) (by omega))

private lemma entryCont_sh_Vop' {p x y f m N : ℕ} (θ₀ : ℝ) (hfx : f ≤ x) (hfy : f ≤ y) (h : p + (x + y - 2 * f) ≤ m)
    (hx : x ≤ N) (hy : y ≤ N) (hc : x + y - 2 * f ≤ N) (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) :
    EntryCont m (m + 2 * f) (fun θ => sh p (Vop (qE θ) x y f : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  have e : (fun θ => sh p (Vop (qE θ) x y f : Module.End ℂ (ModelSpace ℂ))) = fun θ =>
      jwAt (qE θ) (0 + p) x * jwAt (qE θ) (x + p) y * nestCup (qE θ) (x - f + p) f *
        jwAt (qE θ) (0 + p) (x + y - 2 * f) := by
    funext θ; unfold Vop Qab; rw [sh_mul, sh_mul, sh_mul, sh_jwAt, sh_jwAt, sh_nestCup, sh_jwAt]
  rw [e]
  have j1 := entryCont_jwAt (n := m + 2 * f) (s := 0 + p) θ₀ x (by omega) (fun j hj => hd j (by omega))
  have j2 := entryCont_jwAt (n := m + 2 * f) (s := x + p) θ₀ y (by omega) (fun j hj => hd j (by omega))
  have c := entryCont_nestCup (l := x - f + p) (c := m) (by omega) θ₀ f
  have j3 := entryCont_jwAt (n := m) (s := 0 + p) θ₀ (x + y - 2 * f) (by omega) (fun j hj => hd j (by omega))
  exact ((j1.mul j2).mul c).mul j3

private lemma entryCont_sh_Wop' {p x y f m N : ℕ} (θ₀ : ℝ) (hfx : f ≤ x) (hfy : f ≤ y) (h : p + (x + y) ≤ m + 2 * f)
    (hx : x ≤ N) (hy : y ≤ N) (hc : x + y - 2 * f ≤ N) (hd : ∀ j, j < N → chebD (loopVal (qE θ₀)) j ≠ 0) :
    EntryCont (m + 2 * f) m (fun θ => sh p (Wop (qE θ) x y f : Module.End ℂ (ModelSpace ℂ))) θ₀ := by
  have e : (fun θ => sh p (Wop (qE θ) x y f : Module.End ℂ (ModelSpace ℂ))) = fun θ =>
      jwAt (qE θ) (0 + p) (x + y - 2 * f) * nestCap (qE θ) (x - f + p) f *
        (jwAt (qE θ) (0 + p) x * jwAt (qE θ) (x + p) y) := by
    funext θ; unfold Wop Qab; rw [sh_mul, sh_mul, sh_mul, sh_jwAt, sh_nestCap, sh_jwAt, sh_jwAt]
  rw [e]
  have j1 := entryCont_jwAt (n := m) (s := 0 + p) θ₀ (x + y - 2 * f) (by omega) (fun j hj => hd j (by omega))
  have c := (entryCont_nestCap (l := x - f + p) θ₀ f (m + 2 * f) (by omega)).cast (by omega : m + 2 * f - 2 * f = m)
  have j2 := entryCont_jwAt (n := m + 2 * f) (s := 0 + p) θ₀ x (by omega) (fun j hj => hd j (by omega))
  have j3 := entryCont_jwAt (n := m + 2 * f) (s := x + p) θ₀ y (by omega) (fun j hj => hd j (by omega))
  exact (j1.mul c).mul (j2.mul j3)

/-- The fusion identity at any band of a closed word, trailing strands or none. -/
private lemma fusion_any {r : ℕ} {θ₀ : ℝ} (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {s t a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (ha' : a ≤ r - 2) (hb' : b ≤ r - 2) {T B : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hT : ∀ θ, IsTLWord (qE θ) (s + (a + b) + t) 0 (T θ)) (hB : ∀ θ, IsTLWord (qE θ) 0 (s + (a + b) + t) (B θ))
    (hTc : ∀ w, EntryCont (s + (a + b) + t + w) w T θ₀) (hBc : ∀ w, EntryCont w (s + (a + b) + t + w) B θ₀) :
    closedVal (T θ₀ * sh s (Qab (qE θ₀) a b) * B θ₀) =
      ∑ i ∈ (Finset.range (min a b + 1)).filter (fun i => a + b - i ≤ r - 2),
        (kapRec (qE θ₀) a b i)⁻¹ * closedVal (T θ₀ * sh s (Vop (qE θ₀) a b i * Wop (qE θ₀) a b i) * B θ₀) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact closedVal_band_Qab_root hθ₀ hr ha hb ha' hb' (T := T) (B := B)
      (fun θ => by simpa only [add_zero] using hT θ) (fun θ => by simpa only [add_zero] using hB θ)
      (fun w => by simpa only [add_zero] using hTc w) (fun w => by simpa only [add_zero] using hBc w)
  · exact closedVal_inner_band_Qab_root hθ₀ hr ht ha hb ha' hb' hT hB hTc hBc

/-- The slide of the `ω`-loop through the two fused pairs (one channel pair `(i, j)`). -/
private lemma omega_pair_slide {r a b c d i j : ℕ} (hia : i ≤ a) (hib : i ≤ b) (hjc : j ≤ c) (hjd : j ≤ d)
    (hlev : a + b - 2 * i ≤ r - 2) (hlev' : c + d - 2 * j ≤ r - 2) (θ : ℝ)
    (hdN : ∀ l, l < r - 1 → chebD (loopVal (qE θ)) l ≠ 0) :
    omegaLoop r (a + b + (c + d)) θ * (Vop (qE θ) a b i * Wop (qE θ) a b i) *
        (sh (a + b) (Vop (qE θ) c d j) * sh (a + b) (Wop (qE θ) c d j)) =
      (Vop (qE θ) a b i * sh (a + b - 2 * i) (Vop (qE θ) c d j)) *
        (omegaLoop r (a + b - 2 * i + (c + d - 2 * j)) θ * Qab (qE θ) (a + b - 2 * i) (c + d - 2 * j)) *
        (sh (a + b - 2 * i) (Wop (qE θ) c d j) * Wop (qE θ) a b i) := by
  have hWi : IsTLWord (qE θ) (a + b) (a + b - 2 * i) (Wop (qE θ) a b i) := by
    have := isTLWord_sh_Wop (qE θ) (p := 0) (m := a + b - 2 * i) hia hib (by omega)
    rwa [sh_zero_left, show a + b - 2 * i + 2 * i = a + b by omega] at this
  have hVi : IsTLWord (qE θ) (a + b - 2 * i + (c + d - 2 * j) + 2 * j)
      (a + b + (c + d)) (Vop (qE θ) a b i) := by
    have := isTLWord_sh_Vop (qE θ) (p := 0) (m := a + b - 2 * i + (c + d - 2 * j) + 2 * j) hia hib (by omega)
    rwa [sh_zero_left, show a + b - 2 * i + (c + d - 2 * j) + 2 * j + 2 * i = a + b + (c + d) by omega] at this
  have hVj := isTLWord_sh_Vop (qE θ) (p := a + b - 2 * i) (m := a + b - 2 * i + (c + d - 2 * j)) hjc hjd le_rfl
  have hZ := hVi.mul hVj
  have hslide := omegaLoop_mul_word r θ hZ
  have c1 := isTLWord_comm_sh' hWi (Vop (qE θ) c d j)
  have c2 := isTLWord_comm_sh' hWi (Wop (qE θ) c d j)
  -- the projectors at the two channel bands
  have hpe : IsTLWord (qE θ) (a + b - 2 * i) (a + b - 2 * i) (jwAt (qE θ) 0 (a + b - 2 * i)) :=
    isTLWord_jwAt (qE θ) (by omega)
  have c3 := isTLWord_comm_sh' hpe (Wop (qE θ) c d j)
  have pWi : jwAt (qE θ) 0 (a + b - 2 * i) * Wop (qE θ) a b i = Wop (qE θ) a b i := by
    unfold Wop
    rw [← mul_assoc, ← mul_assoc, jwAt_idem (qE θ) (c := a + b - 2 * i) (N := r - 1) (by omega) hdN]
  have pWj : jwAt (qE θ) (a + b - 2 * i) (c + d - 2 * j) * sh (a + b - 2 * i) (Wop (qE θ) c d j) =
      sh (a + b - 2 * i) (Wop (qE θ) c d j) := by
    have h0 : jwAt (qE θ) 0 (c + d - 2 * j) * Wop (qE θ) c d j = Wop (qE θ) c d j := by
      unfold Wop
      rw [← mul_assoc, ← mul_assoc, jwAt_idem (qE θ) (c := c + d - 2 * j) (N := r - 1) (by omega) hdN]
    have idem : jwAt (qE θ) (a + b - 2 * i) (c + d - 2 * j) * jwAt (qE θ) (a + b - 2 * i) (c + d - 2 * j) =
        (jwAt (qE θ) (a + b - 2 * i) (c + d - 2 * j) : Module.End ℂ (ModelSpace ℂ)) := by
      have := congrArg (sh (a + b - 2 * i))
        (jwAt_idem (k := ℂ) (qE θ) (c := c + d - 2 * j) (N := r - 1) (by omega) hdN)
      rwa [sh_mul, sh_jwAt, zero_add] at this
    rw [← h0, sh_mul, sh_jwAt, zero_add, ← mul_assoc, idem]
  have hQ : Qab (qE θ) (a + b - 2 * i) (c + d - 2 * j) *
      (sh (a + b - 2 * i) (Wop (qE θ) c d j) * Wop (qE θ) a b i) =
      sh (a + b - 2 * i) (Wop (qE θ) c d j) * Wop (qE θ) a b i := by
    unfold Qab
    rw [mul_assoc, ← mul_assoc (jwAt _ _ _) (sh _ _), pWj, ← mul_assoc, c3, mul_assoc, pWi]
  calc omegaLoop r (a + b + (c + d)) θ * (Vop (qE θ) a b i * Wop (qE θ) a b i) *
        (sh (a + b) (Vop (qE θ) c d j) * sh (a + b) (Wop (qE θ) c d j))
      = omegaLoop r (a + b + (c + d)) θ * (Vop (qE θ) a b i * sh (a + b - 2 * i) (Vop (qE θ) c d j)) *
          (sh (a + b - 2 * i) (Wop (qE θ) c d j) * Wop (qE θ) a b i) := by
        simp only [mul_assoc]
        rw [← mul_assoc (Wop _ _ _ _) (sh _ _), c1, mul_assoc, c2]
    _ = (Vop (qE θ) a b i * sh (a + b - 2 * i) (Vop (qE θ) c d j)) *
          omegaLoop r (a + b - 2 * i + (c + d - 2 * j)) θ *
          (sh (a + b - 2 * i) (Wop (qE θ) c d j) * Wop (qE θ) a b i) := by
        rw [hslide]
    _ = _ := by
        conv_lhs => rw [← hQ]
        simp only [mul_assoc]

/-- **The `ω`-loop cuts four strands** (Crane–Kauffman–Yetter, Figure 32), at `q = e^{iπ/r}`: for
`1 ≤ a, b, c, d ≤ r - 2` and continuous families of words `T`, `B` on `a + b + (c + d) + t` strands, the loop around
the band pairs `(a, b)` and `(c, d)` fuses each pair into a channel within the level and keeps only the cut of equal
channels. -/
theorem closedVal_omega_four_root {r t a b c d : ℕ} (hr : 2 ≤ r) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 1 ≤ d) (ha' : a ≤ r - 2) (hb' : b ≤ r - 2) (hc' : c ≤ r - 2) (hd' : d ≤ r - 2)
    {T B : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hT : ∀ θ, IsTLWord (qE θ) (a + b + (c + d) + t) 0 (T θ))
    (hB : ∀ θ, IsTLWord (qE θ) 0 (a + b + (c + d) + t) (B θ))
    (hTc : ∀ w, EntryCont (a + b + (c + d) + t + w) w T (Real.pi / r))
    (hBc : ∀ w, EntryCont w (a + b + (c + d) + t + w) B (Real.pi / r)) :
    closedVal (T (Real.pi / r) * (omegaLoop r (a + b + (c + d)) (Real.pi / r) *
        (Qab (qE (Real.pi / r)) a b * sh (a + b) (Qab (qE (Real.pi / r)) c d))) * B (Real.pi / r)) =
      ∑ j ∈ (Finset.range (min c d + 1)).filter (fun j => c + d - j ≤ r - 2),
        (kapRec (qE (Real.pi / r)) c d j)⁻¹ *
        ∑ i ∈ (Finset.range (min a b + 1)).filter (fun i => a + b - i ≤ r - 2),
          (kapRec (qE (Real.pi / r)) a b i)⁻¹ *
          if a + b - 2 * i = c + d - 2 * j then (∑ l ∈ Finset.range (r - 1),
            chebD (loopVal (qE (Real.pi / r))) l * chebD (loopVal (qE (Real.pi / r))) l) *
              (kapRec (qE (Real.pi / r)) (a + b - 2 * i) (c + d - 2 * j) (a + b - 2 * i))⁻¹ *
              closedVal (T (Real.pi / r) *
                (Vop (qE (Real.pi / r)) a b i * sh (a + b - 2 * i) (Vop (qE (Real.pi / r)) c d j)) *
                (Vop (qE (Real.pi / r)) (a + b - 2 * i) (c + d - 2 * j) (a + b - 2 * i) *
                  Wop (qE (Real.pi / r)) (a + b - 2 * i) (c + d - 2 * j) (a + b - 2 * i)) *
                ((sh (a + b - 2 * i) (Wop (qE (Real.pi / r)) c d j) * Wop (qE (Real.pi / r)) a b i) *
                  B (Real.pi / r)))
          else 0 := by
  have hθ₀ : IsRootAngle r (Real.pi / r) := Or.inl rfl
  have hdN : ∀ l, l < r - 1 → chebD (loopVal (qE (Real.pi / r))) l ≠ 0 := fun l hl => hθ₀.chebD_ne hr (by omega)
  have hdab : ∀ l, l ≤ max a b → chebD (loopVal (qE (Real.pi / r))) l ≠ 0 :=
    fun l hl => hθ₀.chebD_ne hr (by omega)
  -- step 1: fuse the pair `(c, d)`
  let T1 : ℝ → Module.End ℂ (ModelSpace ℂ) := fun θ =>
    T θ * (omegaLoop r (a + b + (c + d)) θ * Qab (qE θ) a b)
  have hT1 : ∀ θ, IsTLWord (qE θ) (a + b + (c + d) + t) 0 (T1 θ) := fun θ =>
    (hT θ).mul ((isTLWord_of_mem (tlSub_mono (by omega) (omegaLoop_mem r (a + b + (c + d)) θ))).mul
      (isTLWord_Qab' (qE θ) (by omega)))
  have hT1c : ∀ w, EntryCont (a + b + (c + d) + t + w) w T1 (Real.pi / r) := fun w =>
    (hTc w).mul ((entryCont_omegaLoop hr hθ₀ (by omega)).mul (entryCont_Qab (by omega) _ hdab))
  have step1 := fusion_any hθ₀ hr (s := a + b) (t := t) hc hd hc' hd' hT1 hB hT1c hBc
  rw [show T (Real.pi / r) * (omegaLoop r (a + b + (c + d)) (Real.pi / r) *
      (Qab (qE (Real.pi / r)) a b * sh (a + b) (Qab (qE (Real.pi / r)) c d))) * B (Real.pi / r) =
      T1 (Real.pi / r) * sh (a + b) (Qab (qE (Real.pi / r)) c d) * B (Real.pi / r) by simp only [T1, mul_assoc],
    step1]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hj
  have hjc : j ≤ c := by omega
  have hjd : j ≤ d := by omega
  -- step 2: fuse the pair `(a, b)`
  let T2 : ℝ → Module.End ℂ (ModelSpace ℂ) := fun θ => T θ * omegaLoop r (a + b + (c + d)) θ
  let B2 : ℝ → Module.End ℂ (ModelSpace ℂ) := fun θ =>
    sh (a + b) (Vop (qE θ) c d j) * sh (a + b) (Wop (qE θ) c d j) * B θ
  have hT2 : ∀ θ, IsTLWord (qE θ) (0 + (a + b) + (c + d + t)) 0 (T2 θ) := fun θ => by
    rw [show 0 + (a + b) + (c + d + t) = a + b + (c + d) + t by omega]
    exact (hT θ).mul (isTLWord_of_mem (tlSub_mono (by omega) (omegaLoop_mem r (a + b + (c + d)) θ)))
  have hB2 : ∀ θ, IsTLWord (qE θ) 0 (0 + (a + b) + (c + d + t)) (B2 θ) := fun θ => by
    have hV := isTLWord_sh_Vop (qE θ) (p := a + b) (m := a + b + (c + d - 2 * j) + t) hjc hjd (by omega)
    have hW := isTLWord_sh_Wop (qE θ) (p := a + b) (m := a + b + (c + d - 2 * j) + t) hjc hjd (by omega)
    rw [show a + b + (c + d - 2 * j) + t + 2 * j = 0 + (a + b) + (c + d + t) by omega] at hV hW
    exact (hV.mul hW).mul (by rw [show 0 + (a + b) + (c + d + t) = a + b + (c + d) + t by omega]; exact hB θ)
  have hT2c : ∀ w, EntryCont (0 + (a + b) + (c + d + t) + w) w T2 (Real.pi / r) := fun w => by
    rw [show 0 + (a + b) + (c + d + t) + w = a + b + (c + d) + t + w by omega]
    exact (hTc w).mul (entryCont_omegaLoop hr hθ₀ (by omega))
  have hB2c : ∀ w, EntryCont w (0 + (a + b) + (c + d + t) + w) B2 (Real.pi / r) := fun w => by
    have hV := entryCont_sh_Vop' (p := a + b) (m := a + b + (c + d - 2 * j) + t + w) (N := r - 1) (Real.pi / r)
      hjc hjd (by omega) (by omega) (by omega) (by omega) hdN
    have hW := entryCont_sh_Wop' (p := a + b) (m := a + b + (c + d - 2 * j) + t + w) (N := r - 1) (Real.pi / r)
      hjc hjd (by omega) (by omega) (by omega) (by omega) hdN
    have hB' := (hBc w).cast (show a + b + (c + d) + t + w = a + b + (c + d - 2 * j) + t + w + 2 * j by omega)
    exact ((hV.mul hW).mul hB').cast (by omega)
  have step2 := fusion_any hθ₀ hr (s := 0) (t := c + d + t) ha hb ha' hb' hT2 hB2 hT2c hB2c
  simp only [sh_zero_left] at step2
  rw [show T1 (Real.pi / r) * sh (a + b) (Vop (qE (Real.pi / r)) c d j * Wop (qE (Real.pi / r)) c d j) *
      B (Real.pi / r) = T2 (Real.pi / r) * Qab (qE (Real.pi / r)) a b * B2 (Real.pi / r) by
    simp only [T1, T2, B2, sh_mul, mul_assoc], step2]
  refine congrArg ((kapRec (qE (Real.pi / r)) c d j)⁻¹ * ·) (Finset.sum_congr rfl fun i hi => ?_)
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  have hia : i ≤ a := by omega
  have hib : i ≤ b := by omega
  -- step 3: slide the loop onto the channel bands and encircle them
  let T3 : ℝ → Module.End ℂ (ModelSpace ℂ) := fun θ =>
    T θ * (Vop (qE θ) a b i * sh (a + b - 2 * i) (Vop (qE θ) c d j))
  let B3 : ℝ → Module.End ℂ (ModelSpace ℂ) := fun θ =>
    (sh (a + b - 2 * i) (Wop (qE θ) c d j) * Wop (qE θ) a b i) * B θ
  have hT3 : ∀ θ, IsTLWord (qE θ) (a + b - 2 * i + (c + d - 2 * j) + t) 0 (T3 θ) := fun θ => by
    have hVj := isTLWord_sh_Vop (qE θ) (p := a + b - 2 * i) (m := a + b - 2 * i + (c + d - 2 * j) + t) hjc hjd
      (by omega)
    have hVi := isTLWord_sh_Vop (qE θ) (p := 0) (m := a + b - 2 * i + (c + d - 2 * j) + t + 2 * j) hia hib
      (by omega)
    rw [sh_zero_left, show a + b - 2 * i + (c + d - 2 * j) + t + 2 * j + 2 * i = a + b + (c + d) + t by omega] at hVi
    exact (hT θ).mul (hVi.mul hVj)
  have hB3 : ∀ θ, IsTLWord (qE θ) 0 (a + b - 2 * i + (c + d - 2 * j) + t) (B3 θ) := fun θ => by
    have hWj := isTLWord_sh_Wop (qE θ) (p := a + b - 2 * i) (m := a + b - 2 * i + (c + d - 2 * j) + t) hjc hjd
      (by omega)
    have hWi := isTLWord_sh_Wop (qE θ) (p := 0) (m := a + b - 2 * i + (c + d - 2 * j) + t + 2 * j) hia hib
      (by omega)
    rw [sh_zero_left, show a + b - 2 * i + (c + d - 2 * j) + t + 2 * j + 2 * i = a + b + (c + d) + t by omega] at hWi
    exact (hWj.mul hWi).mul (hB θ)
  have hT3c : ∀ w, EntryCont (a + b - 2 * i + (c + d - 2 * j) + t + w) w T3 (Real.pi / r) := fun w => by
    have hVj := entryCont_sh_Vop' (p := a + b - 2 * i) (m := a + b - 2 * i + (c + d - 2 * j) + t + w) (N := r - 1)
      (Real.pi / r) hjc hjd (by omega) (by omega) (by omega) (by omega) hdN
    have hVi := entryCont_sh_Vop' (p := 0) (m := a + b - 2 * i + (c + d - 2 * j) + t + w + 2 * j) (N := r - 1)
      (Real.pi / r) hia hib (by omega) (by omega) (by omega) (by omega) hdN
    simp only [sh_zero_left] at hVi
    have hT' := hTc w
    rw [show a + b + (c + d) + t + w = a + b - 2 * i + (c + d - 2 * j) + t + w + 2 * j + 2 * i by omega] at hT'
    exact hT'.mul (hVi.mul hVj)
  have hB3c : ∀ w, EntryCont w (a + b - 2 * i + (c + d - 2 * j) + t + w) B3 (Real.pi / r) := fun w => by
    have hWj := entryCont_sh_Wop' (p := a + b - 2 * i) (m := a + b - 2 * i + (c + d - 2 * j) + t + w) (N := r - 1)
      (Real.pi / r) hjc hjd (by omega) (by omega) (by omega) (by omega) hdN
    have hWi := entryCont_sh_Wop' (p := 0) (m := a + b - 2 * i + (c + d - 2 * j) + t + w + 2 * j) (N := r - 1)
      (Real.pi / r) hia hib (by omega) (by omega) (by omega) (by omega) hdN
    simp only [sh_zero_left] at hWi
    have hB' := (hBc w).cast (show a + b + (c + d) + t + w = a + b - 2 * i + (c + d - 2 * j) + t + w + 2 * j + 2 * i
      by omega)
    exact (hWj.mul hWi).mul hB'
  have key := closedVal_omega_front_all_root hr (by omega : a + b - 2 * i ≤ r - 2)
    (by omega : c + d - 2 * j ≤ r - 2) hT3 hB3 hT3c hB3c
  have hsl := omega_pair_slide hia hib hjc hjd (by omega) (by omega) (Real.pi / r) hdN
  rw [show T2 (Real.pi / r) * (Vop (qE (Real.pi / r)) a b i * Wop (qE (Real.pi / r)) a b i) * B2 (Real.pi / r) =
      T (Real.pi / r) * (omegaLoop r (a + b + (c + d)) (Real.pi / r) *
        (Vop (qE (Real.pi / r)) a b i * Wop (qE (Real.pi / r)) a b i) *
        (sh (a + b) (Vop (qE (Real.pi / r)) c d j) * sh (a + b) (Wop (qE (Real.pi / r)) c d j))) * B (Real.pi / r) by
    simp only [T2, B2, mul_assoc], hsl]
  rw [show T (Real.pi / r) * ((Vop (qE (Real.pi / r)) a b i * sh (a + b - 2 * i) (Vop (qE (Real.pi / r)) c d j)) *
      (omegaLoop r (a + b - 2 * i + (c + d - 2 * j)) (Real.pi / r) *
        Qab (qE (Real.pi / r)) (a + b - 2 * i) (c + d - 2 * j)) *
      (sh (a + b - 2 * i) (Wop (qE (Real.pi / r)) c d j) * Wop (qE (Real.pi / r)) a b i)) * B (Real.pi / r) =
      T3 (Real.pi / r) * (omegaLoop r (a + b - 2 * i + (c + d - 2 * j)) (Real.pi / r) *
        Qab (qE (Real.pi / r)) (a + b - 2 * i) (c + d - 2 * j)) * B3 (Real.pi / r) by
    simp only [T3, B3, mul_assoc]]
  exact congrArg ((kapRec (qE (Real.pi / r)) a b i)⁻¹ * ·) key


/-- **The four-strand cut anywhere in a closed word**, at `q = e^{iπ/r}`: `closedVal_omega_four_root` with `s` strands
before the four bands. -/
theorem closedVal_omega_four_sh_root {r s t a b c d : ℕ} (hr : 2 ≤ r) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 1 ≤ d) (ha' : a ≤ r - 2) (hb' : b ≤ r - 2) (hc' : c ≤ r - 2) (hd' : d ≤ r - 2)
    {T B : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hT : ∀ θ, IsTLWord (qE θ) (s + (a + b + (c + d)) + t) 0 (T θ))
    (hB : ∀ θ, IsTLWord (qE θ) 0 (s + (a + b + (c + d)) + t) (B θ))
    (hTc : ∀ w, EntryCont (s + (a + b + (c + d)) + t + w) w T (Real.pi / r))
    (hBc : ∀ w, EntryCont w (s + (a + b + (c + d)) + t + w) B (Real.pi / r)) :
    closedVal (T (Real.pi / r) * sh s (omegaLoop r (a + b + (c + d)) (Real.pi / r) *
        (Qab (qE (Real.pi / r)) a b * sh (a + b) (Qab (qE (Real.pi / r)) c d))) * B (Real.pi / r)) =
      ∑ j ∈ (Finset.range (min c d + 1)).filter (fun j => c + d - j ≤ r - 2),
        (kapRec (qE (Real.pi / r)) c d j)⁻¹ *
        ∑ i ∈ (Finset.range (min a b + 1)).filter (fun i => a + b - i ≤ r - 2),
          (kapRec (qE (Real.pi / r)) a b i)⁻¹ *
          if a + b - 2 * i = c + d - 2 * j then (∑ l ∈ Finset.range (r - 1),
            chebD (loopVal (qE (Real.pi / r))) l * chebD (loopVal (qE (Real.pi / r))) l) *
              (kapRec (qE (Real.pi / r)) (a + b - 2 * i) (c + d - 2 * j) (a + b - 2 * i))⁻¹ *
              closedVal (T (Real.pi / r) * sh s (
                (Vop (qE (Real.pi / r)) a b i * sh (a + b - 2 * i) (Vop (qE (Real.pi / r)) c d j)) *
                (Vop (qE (Real.pi / r)) (a + b - 2 * i) (c + d - 2 * j) (a + b - 2 * i) *
                  Wop (qE (Real.pi / r)) (a + b - 2 * i) (c + d - 2 * j) (a + b - 2 * i)) *
                (sh (a + b - 2 * i) (Wop (qE (Real.pi / r)) c d j) * Wop (qE (Real.pi / r)) a b i)) *
                B (Real.pi / r))
          else 0 := by
  have hNe : a + b + (c + d) + (s + t) = s + (a + b + (c + d)) + t := by omega
  let T' : ℝ → Module.End ℂ (ModelSpace ℂ) := fun θ =>
    T θ * bundleX ((aHalf θ : ℂˣ) : ℂ)⁻¹ (eA (aHalf θ)) 0 (a + b + (c + d)) s
  let B' : ℝ → Module.End ℂ (ModelSpace ℂ) := fun θ =>
    bundleX ((aHalf θ : ℂˣ) : ℂ) (eA (aHalf θ)) 0 s (a + b + (c + d)) * B θ
  have hT' : ∀ θ, IsTLWord (qE θ) (a + b + (c + d) + (s + t)) 0 (T' θ) := fun θ => by
    rw [hNe]; exact (hT θ).mul (isTLWord_bundleX_inv_aHalf θ (by omega) (by omega))
  have hB' : ∀ θ, IsTLWord (qE θ) 0 (a + b + (c + d) + (s + t)) (B' θ) := fun θ => by
    have hX := isTLWord_bundleX (aHalf θ) (s := 0) (m' := s) (n' := a + b + (c + d))
      (m := s + (a + b + (c + d)) + t) (by omega)
    rw [aHalf_sq] at hX
    rw [hNe]; exact hX.mul (hB θ)
  have hT'c : ∀ w, EntryCont (a + b + (c + d) + (s + t) + w) w T' (Real.pi / r) := fun w => by
    rw [hNe]; exact (hTc w).mul (entryCont_bundleX_aHalf_inv _ 0 _ s (by omega))
  have hB'c : ∀ w, EntryCont w (a + b + (c + d) + (s + t) + w) B' (Real.pi / r) := fun w => by
    rw [hNe]
    exact (entryCont_bundleX (N := s + (a + b + (c + d)) + t + w) _ 0 s (a + b + (c + d)) (by omega)).mul (hBc w)
  have key := closedVal_omega_four_root (t := s + t) hr ha hb hc hd ha' hb' hc' hd' hT' hB' hT'c hB'c
  have conj : ∀ {Z : Module.End ℂ (ModelSpace ℂ)}, IsTLWord (qE (Real.pi / r)) (a + b + (c + d)) (a + b + (c + d)) Z →
      T (Real.pi / r) * sh s Z * B (Real.pi / r) = T' (Real.pi / r) * Z * B' (Real.pi / r) := fun {Z} hZ => by
    have hZ' : IsTLWord (aHalf (Real.pi / r) ^ 2) (a + b + (c + d)) (a + b + (c + d)) Z := by rwa [aHalf_sq]
    rw [sh_eq_conj_front (aHalf (Real.pi / r)) s hZ']
    simp only [T', B', mul_assoc]
  have hZ0 : IsTLWord (qE (Real.pi / r)) (a + b + (c + d)) (a + b + (c + d))
      (omegaLoop r (a + b + (c + d)) (Real.pi / r) *
        (Qab (qE (Real.pi / r)) a b * sh (a + b) (Qab (qE (Real.pi / r)) c d))) := by
    have hcd := (isTLWord_Qab' (qE (Real.pi / r)) (a := c) (b := d) (N := c + d) le_rfl).sh (a + b)
    rw [show c + d + (a + b) = a + b + (c + d) by omega] at hcd
    exact (isTLWord_of_mem (omegaLoop_mem r (a + b + (c + d)) (Real.pi / r))).mul
      ((isTLWord_Qab' (qE (Real.pi / r)) (by omega)).mul hcd)
  rw [conj hZ0, key]
  refine Finset.sum_congr rfl fun j hj => congrArg ((kapRec (qE (Real.pi / r)) c d j)⁻¹ * ·)
    (Finset.sum_congr rfl fun i hi => congrArg ((kapRec (qE (Real.pi / r)) a b i)⁻¹ * ·) ?_)
  simp only [Finset.mem_filter, Finset.mem_range] at hi hj
  have hia : i ≤ a := by omega
  have hib : i ≤ b := by omega
  have hjc : j ≤ c := by omega
  have hjd : j ≤ d := by omega
  split_ifs with hef
  · have hA : IsTLWord (qE (Real.pi / r)) (a + b - 2 * i + (c + d - 2 * j)) (a + b + (c + d))
        (Vop (qE (Real.pi / r)) a b i * sh (a + b - 2 * i) (Vop (qE (Real.pi / r)) c d j)) := by
      have hVi := isTLWord_sh_Vop (qE (Real.pi / r)) (p := 0) (m := a + b - 2 * i + (c + d - 2 * j) + 2 * j)
        hia hib (by omega)
      rw [sh_zero_left, show a + b - 2 * i + (c + d - 2 * j) + 2 * j + 2 * i = a + b + (c + d) by omega] at hVi
      exact hVi.mul (isTLWord_sh_Vop (qE (Real.pi / r)) (p := a + b - 2 * i)
        (m := a + b - 2 * i + (c + d - 2 * j)) hjc hjd le_rfl)
    have hC : IsTLWord (qE (Real.pi / r)) (a + b - 2 * i + (c + d - 2 * j)) (a + b - 2 * i + (c + d - 2 * j))
        (Vop (qE (Real.pi / r)) (a + b - 2 * i) (c + d - 2 * j) (a + b - 2 * i) *
          Wop (qE (Real.pi / r)) (a + b - 2 * i) (c + d - 2 * j) (a + b - 2 * i)) := by
      have hV := isTLWord_sh_Vop (qE (Real.pi / r)) (p := 0) (m := 0) (x := a + b - 2 * i) (y := c + d - 2 * j)
        (f := a + b - 2 * i) le_rfl (by omega) (by omega)
      have hW := isTLWord_sh_Wop (qE (Real.pi / r)) (p := 0) (m := 0) (x := a + b - 2 * i) (y := c + d - 2 * j)
        (f := a + b - 2 * i) le_rfl (by omega) (by omega)
      rw [sh_zero_left, show 0 + 2 * (a + b - 2 * i) = a + b - 2 * i + (c + d - 2 * j) by omega] at hV hW
      exact hV.mul hW
    have hD : IsTLWord (qE (Real.pi / r)) (a + b + (c + d)) (a + b - 2 * i + (c + d - 2 * j))
        (sh (a + b - 2 * i) (Wop (qE (Real.pi / r)) c d j) * Wop (qE (Real.pi / r)) a b i) := by
      have hWi := isTLWord_sh_Wop (qE (Real.pi / r)) (p := 0) (m := a + b - 2 * i + (c + d - 2 * j) + 2 * j)
        hia hib (by omega)
      rw [sh_zero_left, show a + b - 2 * i + (c + d - 2 * j) + 2 * j + 2 * i = a + b + (c + d) by omega] at hWi
      exact (isTLWord_sh_Wop (qE (Real.pi / r)) (p := a + b - 2 * i) (m := a + b - 2 * i + (c + d - 2 * j))
        hjc hjd (by omega)).mul hWi
    rw [conj ((hA.mul hC).mul hD)]
    simp only [mul_assoc]
  all_goals rfl

end Lightlike.TV
