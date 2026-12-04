import Lightlike.TuraevViro.Star33BeforeJoinSum

/-!
# A channel of the face `012` with no colour of a slot vanishes

In the face sum of the glued host before the 3-3 move (`closedVal_star33Before_face_sum`), every colour `w` of the
face `012` admissible with `(g, e) = (c₁ {0, 2, 3}, c₁ {0, 1, 2, 3})` is a channel `i` of the dumbbell
`⟨T · sh_024 (V_i W_i) · B⟩` (`T = star33DumbT`, `B` the state `cut1RState0` of `01235`). If `w` has no admissible
colour of the slot `0125` or none of the slot `0124`, the colouring does not admit the glued host, and the channel
vanishes at `q = e^{-iπ/r}` (`closedVal_star33Dumb_slotless`), with no condition beyond the admissibility of the base
colouring.

* **Four legs** (`closedVal_four_legs_not_qAdm_root`): a closed network `⟨T · B⟩` on the bundles `a, b, c, d`, the
  costate absorbing `Q(a, b)` and `Q(c, d)`, vanishes when no colour is admissible with both pairs: fuse `(a, b)` at
  the root (`closedVal_mid_band_Qab_root_gen`), turn each channel into a trace on the band `a + b` (`mtr_mul_comm_word`,
  `mtr_add_nest`), bend the legs `(c, d)` down by a rainbow (`Qab_mul_bend`, the projectors carried round it by
  `jwAt_mul_nestCup_slide'`, from the cap version by adjointness) and close with `closedVal_word_cut_not_qAdm_root`.
* **A slot** (`closedVal_slot_not_qAdm_root`): `⟨T · sh_s (Q(c, d) X Q(a, b)) · B⟩ = 0` with no common channel
  (`closedVal_slot_glue_root_gen`, Schur off the diagonal).
* **Slot `0125`**: between `W_i` and `V_i` the strands are `025, w, 015, 125`; the costate absorbs `Q(025, w)` (its
  projector on the band `025` and the input projector of `V_i`) and `Q(015, 125)`, carried down from the slot `1̂` of
  the host (`cut01DumbT_mul_sh_Qab`).
* **Slot `0124`**: the vertex `V_i` carried up into the slot `0̂` of the host (`cut01DumbT_mul_sh_Vop`), where the
  mirrored guest `01234` with `V_i` is an operator `cut01SlotX` from `(024, w)` to `(124, 014)` between projectors.
* **The face sum without the slot hypothesis** (`star33Before_face_sum_gen`): for an admissible base colouring, the sum
  over all face colours of the gated glued hosts is the f-summed word; the hypothesis of `star33Before_join_of_full`
  reduces to its `0123`-level part (`star33Before_join_of_face`): every colour `e` of `0123` admissible with
  `(123, 013)` has some face colour admitting the glued host.
-/

open Finset Lightlike.TemperleyLieb

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

/-- **A projector slides through a rainbow of cups**, at any offset: the projector on the strands `u, …, u + n - 1`
after the centre of the rainbow `N(l, i)` is the projector on their mirrors before it. -/
theorem jwAt_mul_nestCup_slide' (q : kˣ) (l i u n : ℕ) (hu : u + n ≤ i)
    (hd : ∀ j, j < n → chebD (loopVal q) j ≠ 0) :
    (jwAt q (l + i + u) n : Module.End k (ModelSpace k)) * nestCup q l i =
      jwAt q (l + i - u - n) n * nestCup q l i := by
  refine eq_of_pairB fun x y => ?_
  simp only [Module.End.mul_apply]
  rw [← isSelfAdj_jwAt, ← isSelfAdj_jwAt, pairB_comm, pairB_nestCup, pairB_comm _ (nestCup q l i y),
    pairB_nestCup, ← Module.End.mul_apply, ← Module.End.mul_apply,
    nestCap_mul_jwAt_slide q l i u n hu hd]

end Lightlike.TemperleyLieb

namespace Lightlike.TV

variable {k : Type*} [Field k] {r : ℕ} {θ₀ : ℝ}

/-- The projectors of the second pair of legs of a costate, carried round the rainbow that bends them down:
if `T` (from `n + (c + d)` strands) absorbs `Q(c, d)` at `n`, the bent word `T · N(n, c + d)` absorbs `Q(d, c)`. -/
theorem Qab_mul_bend (q : kˣ) {n c d : ℕ} (hdc : ∀ j, j < max c d → chebD (loopVal q) j ≠ 0)
    {T : Module.End k (ModelSpace k)} (hT : IsTLWord q (n + (c + d)) 0 T)
    (hQ : T * sh n (Qab q c d) = T) :
    Qab q d c * (T * nestCup q n (c + d)) = T * nestCup q n (c + d) := by
  have hP := hT.passesAt
  have p1 : (jwAt q 0 d : Module.End k (ModelSpace k)) * T = T * jwAt q (n + (c + d)) d := by
    have := hP (jwAt q 0 d); rw [sh_zero_left, sh_jwAt, zero_add] at this; exact this.symm
  have p2 : (jwAt q d c : Module.End k (ModelSpace k)) * T = T * jwAt q (n + (c + d) + d) c := by
    have := hP (jwAt q d c); rw [sh_zero_left, sh_jwAt, add_comm d] at this; exact this.symm
  have s1 := jwAt_mul_nestCup_slide' (k := k) q n (c + d) d c (by omega)
    (fun j hj => hdc j (lt_max_of_lt_left hj))
  have s2 := jwAt_mul_nestCup_slide' (k := k) q n (c + d) 0 d (by omega)
    (fun j hj => hdc j (lt_max_of_lt_right hj))
  rw [add_zero, show n + (c + d) - 0 - d = n + c by omega] at s2
  rw [show n + (c + d) - d - c = n by omega] at s1
  have hc : (jwAt q (n + (c + d)) d : Module.End k (ModelSpace k)) * jwAt q n c =
      jwAt q n c * jwAt q (n + (c + d)) d := (jwAt_comm_far q (by omega)).symm
  have hQ' : sh n (Qab q c d) = (jwAt q n c * jwAt q (n + c) d : Module.End k (ModelSpace k)) := by
    rw [Qab, sh_mul, sh_jwAt, sh_jwAt, zero_add, add_comm c n]
  rw [Qab, mul_assoc, ← mul_assoc (jwAt q d c), p2, mul_assoc, s1, ← mul_assoc (jwAt q 0 d), p1]
  simp only [mul_assoc]
  rw [← mul_assoc (jwAt q (n + (c + d)) d), hc]
  simp only [mul_assoc]
  rw [s2, ← mul_assoc (jwAt q n c), ← hQ', ← mul_assoc, hQ]

lemma qAdm_channel {r a b j : ℕ} (hja : j ≤ a) (hjb : j ≤ b) (hx : a + b - j ≤ r - 2) :
    qAdm r a b (a + b - 2 * j) := by
  unfold qAdm Lightlike.Pentagon.Tri; refine ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩

/-- **Four legs with no common channel vanish at the root of unity.** A closed network `⟨T · B⟩` of a costate `T` and a
state `B` on the four bundles `a, b, c, d` (continuous families of words), the costate absorbing `Q(a, b)` and
`Q(c, d)` at `a + b`: at `q = e^{±iπ/r}`, if no colour `z` is admissible within the level with both `(a, b)` and
`(c, d)`, the closed value is `0`. The pair `(a, b)` is fused at the root (`closedVal_mid_band_Qab_root_gen`); each
channel `z` is a trace on the band `a + b` (`mtr_mul_comm_word`, `mtr_add_nest`) of `U · L · V_z W_z` with
`L = T · N(a + b, c + d)`, which absorbs `Q(d, c)` (`Qab_mul_bend`), and `(d, c, z)` is not admissible
(`closedVal_word_cut_not_qAdm_root`). -/
theorem closedVal_four_legs_not_qAdm_root (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {a b c d : ℕ}
    (ha : a ≤ r - 2) (hb : b ≤ r - 2) (hc : c ≤ r - 2) (hd' : d ≤ r - 2)
    {T B : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hT : ∀ θ, IsTLWord (qE θ) (a + b + (c + d)) 0 (T θ)) (hB : ∀ θ, IsTLWord (qE θ) 0 (a + b + (c + d)) (B θ))
    (hTc : ∀ w, EntryCont (a + b + (c + d) + w) w T θ₀) (hBc : ∀ w, EntryCont w (a + b + (c + d) + w) B θ₀)
    (hQ1 : T θ₀ * Qab (qE θ₀) a b = T θ₀) (hQ2 : T θ₀ * sh (a + b) (Qab (qE θ₀) c d) = T θ₀)
    (hno : ∀ z, qAdm r a b z → ¬ qAdm r c d z) :
    closedVal (T θ₀ * B θ₀) = 0 := by
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj => hθ₀.chebD_ne hr (by omega)
  set n := a + b with hn
  set t := c + d with ht
  have e0 : closedVal (T θ₀ * B θ₀) = closedVal (T θ₀ * sh 0 (Qab (qE θ₀) a b) * B θ₀) := by
    rw [sh_zero_left, hQ1]
  rw [e0, closedVal_mid_band_Qab_root_gen hθ₀ hr (s := 0) (t := t) ha hb
    (fun θ => by rw [zero_add]; exact hT θ) (fun θ => by rw [zero_add]; exact hB θ)
    (fun w => by rw [zero_add]; exact hTc w) (fun w => by rw [zero_add]; exact hBc w)]
  refine Finset.sum_eq_zero fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hj
  have hja : j ≤ a := le_trans (by omega) (min_le_left a b)
  have hjb : j ≤ b := le_trans (by omega) (min_le_right a b)
  have hout : ¬ qAdm r d c (a + b - 2 * j) := fun h =>
    hno _ (qAdm_channel hja hjb hj.2) (qAdm_swap12 h)
  rw [sh_zero_left]
  suffices h : closedVal (T θ₀ * (Vop (qE θ₀) a b j * Wop (qE θ₀) a b j) * B θ₀) = 0 by rw [h, mul_zero]
  set q₀ := qE θ₀
  set Z := Vop q₀ a b j * Wop q₀ a b j with hZ
  have hZw : IsTLWord q₀ n n Z := isTLWord_Vop_mul_Wop q₀ hja hjb
  have hZt : IsTLWord q₀ (n + t) (n + t) Z := hZw.widen t
  have hZc : Z * nestCup q₀ n t = nestCup q₀ n t * Z := by
    have := hZw.passesAt (nestCup q₀ 0 t); rwa [sh_nestCup, zero_add] at this
  have e1 : closedVal (T θ₀ * Z * B θ₀) =
      closedVal (nestCap q₀ 0 n * (fun θ => nestCap (qE θ) n t * B θ) θ₀ *
        (fun θ => T θ * nestCup (qE θ) n t) θ₀ * (Vop q₀ a b j * Wop q₀ a b j) * nestCup q₀ 0 n) := by
    have m0 : closedVal (T θ₀ * Z * B θ₀) = mtr q₀ 0 (T θ₀ * Z * B θ₀) := by simp [mtr, nestCap, nestCup]
    have m1 := mtr_mul_comm_word q₀ ((hT θ₀).mul hZt) (hB θ₀)
    have m2 := mtr_add_nest q₀ n t (B θ₀ * (T θ₀ * Z))
    rw [m0, m1, m2]
    unfold mtr
    simp only [mul_assoc]
    rw [← mul_assoc Z (nestCup q₀ n t), hZc]
    simp only [hZ, mul_assoc]
    rfl
  rw [e1]
  have hU : ∀ θ, IsTLWord (qE θ) (d + c) (a + b) (nestCap (qE θ) n t * B θ) := fun θ => by
    have h1 := ((hB θ).widen t).cast_counts (zero_add t) (show n + t + t = n + 2 * t by omega)
    have h2 := isTLWord_nestCap (qE θ) (l := n) (m := n) le_rfl t
    exact (h2.mul h1).cast_counts (by omega) rfl
  have hL : ∀ θ, IsTLWord (qE θ) (a + b) (d + c) (T θ * nestCup (qE θ) n t) := fun θ => by
    have h1 := ((hT θ).widen t).cast_counts (show n + t + t = n + 2 * t by omega) (zero_add t)
    have h2 := isTLWord_nestCup (qE θ) (l := n) (m := n) le_rfl t
    exact (h1.mul h2).cast_counts rfl (by omega)
  have hQ : Qab q₀ d c * (T θ₀ * nestCup q₀ n t) = T θ₀ * nestCup q₀ n t :=
    Qab_mul_bend q₀ (fun j' hj' => hd j' (by have := max_le hc hd'; omega)) (hT θ₀) hQ2
  have hVW : ∀ w, EntryCont (n + w) (n + w) (fun θ => Vop (qE θ) a b j * Wop (qE θ) a b j) θ₀ := fun w =>
    entryCont_Vop_mul_Wop (N := r - 1) θ₀ hja hjb (by omega) (by omega) (by omega) hd w
  have hY : ∀ w, EntryCont (t + w) (t + w)
      (fun θ => T θ * nestCup (qE θ) n t * (Vop (qE θ) a b j * Wop (qE θ) a b j) * (nestCap (qE θ) n t * B θ))
        θ₀ := fun w => by
    have u1 := (hBc (t + w)).cast_counts rfl (show n + t + (t + w) = n + w + 2 * t by omega)
    have u2 := entryCont_nestCap' (l := n) (m := n + w) (by omega) θ₀ t
    have l1 := entryCont_nestCup (l := n) (c := n + w) (by omega) θ₀ t
    have l2 := (hTc (t + w)).cast_counts (show n + t + (t + w) = n + w + 2 * t by omega) rfl
    exact ((l2.mul l1).mul (hVW w)).mul (u2.mul u1)
  have y0 := (hY 0).cast_counts (show t + 0 = d + c by omega) (show t + 0 = d + c by omega)
  have y2 := (hY t).cast_counts (show t + t = 2 * (d + c) by omega) (show t + t = 2 * (d + c) by omega)
  exact closedVal_word_cut_not_qAdm_root hθ₀ hr (a := a) (b := b) (c := d) (d := c) (i := j)
    (U := fun θ => nestCap (qE θ) n t * B θ) (L := fun θ => T θ * nestCup (qE θ) n t) hd' hc hja hjb
    hj.2 hout hU hL hQ y0 y2

/-- **A slot with no common channel vanishes at the root of unity**: `⟨T · sh_s (Q(c, d) X Q(a, b)) · B⟩ = 0` when no
colour is admissible within the level with both `(a, b)` and `(c, d)` (`closedVal_slot_glue_root_gen`; every term of
its double channel sum pairs two different channels). -/
theorem closedVal_slot_not_qAdm_root (hθ₀ : IsRootAngle r θ₀) (hr : 2 ≤ r) {s t a b c d : ℕ}
    (ha : a ≤ r - 2) (hb : b ≤ r - 2) (hc : c ≤ r - 2) (hd' : d ≤ r - 2) {T B X : ℝ → Module.End ℂ (ModelSpace ℂ)}
    (hT : ∀ θ, IsTLWord (qE θ) (s + (c + d) + t) 0 (T θ)) (hB : ∀ θ, IsTLWord (qE θ) 0 (s + (a + b) + t) (B θ))
    (hTc : ∀ w, EntryCont (s + (c + d) + t + w) w T θ₀) (hBc : ∀ w, EntryCont w (s + (a + b) + t + w) B θ₀)
    (hX : ∀ θ, IsTLWord (qE θ) (a + b) (c + d) (X θ)) (hXc : ∀ w, EntryCont (a + b + w) (c + d + w) X θ₀)
    (hno : ∀ z, qAdm r a b z → ¬ qAdm r c d z) :
    closedVal (T θ₀ * sh s (Qab (qE θ₀) c d * X θ₀ * Qab (qE θ₀) a b) * B θ₀) = 0 := by
  have hr3 : 3 ≤ r := by
    by_contra h
    have h0 : ∀ x, x ≤ r - 2 → x = 0 := fun x hx => by omega
    exact hno 0 (by rw [h0 a ha, h0 b hb]; unfold qAdm Lightlike.Pentagon.Tri; omega)
      (by rw [h0 c hc, h0 d hd']; unfold qAdm Lightlike.Pentagon.Tri; omega)
  have hδ : loopVal (qE θ₀) ≠ 0 := by simpa [chebD] using hθ₀.chebD_ne hr (n := 1) (by omega)
  have hne : ∀ i ∈ (Finset.range (min a b + 1)).filter (fun i => a + b - i ≤ r - 2),
      ∀ j ∈ (Finset.range (min c d + 1)).filter (fun j => c + d - j ≤ r - 2), a + b - 2 * i ≠ c + d - 2 * j := by
    intro i hi j hj heq
    simp only [Finset.mem_filter, Finset.mem_range] at hi hj
    have := min_le_left a b; have := min_le_right a b; have := min_le_left c d; have := min_le_right c d
    exact hno _ (qAdm_channel (by omega) (by omega) hi.2) (heq ▸ qAdm_channel (by omega) (by omega) hj.2)
  rw [closedVal_slot_glue_root_gen hθ₀ hr ha hb hc hd' hT hB hTc hBc hX hXc (fun _ => 0) (fun i hi j hj => by
    simp only [hne i hi j hj, ↓reduceIte]
    simp only [Finset.mem_filter, Finset.mem_range] at hi hj
    have := min_le_left a b; have := min_le_right a b; have := min_le_left c d; have := min_le_right c d
    exact Wop_mul_word_mul_Vop_ne (qE θ₀) hδ (by omega) (by omega) (by omega) (by omega) (hne i (by
      simp only [Finset.mem_filter, Finset.mem_range]; exact hi) j (by
      simp only [Finset.mem_filter, Finset.mem_range]; exact hj)) (hX θ₀)
      (fun t' ht' => hθ₀.chebD_ne hr (by omega)))]
  exact Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => by simp [hne i hi j hj]

section dumbCostate

variable {k : Type*} [Field k]

/-- **The costate of the dumbbell absorbs the projectors of the legs `034, 023`**: the band `(034, 023)` of the slot
`1̂` passes down through the mirrored guest and the base of the host to the bottom of `cut01DumbT`, where it sits after
the strands `024, g, e`. -/
theorem cut01DumbT_mul_sh_Qab (a q : kˣ) (c : k) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)
    (JC : Finset (Fin 5) → ℕ) (IC : Fin 5 → ℕ) (h3 : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3))
    (hTC : Net15jAdmissible JC IC) (e₁ : JC {0, 2, 4} = J {1, 2, 4}) (e₃ : JC {0, 2, 3} = J {1, 2, 3})
    (e₄ : JC {0, 3, 4} = J {1, 3, 4}) (hd : ∀ j, j < max (J {0, 3, 4}) (J {0, 2, 3}) → chebD (loopVal q) j ≠ 0) :
    cut01DumbT a q c J I JC IC * sh (J {0, 2, 4} + (JC {1, 2, 4} + IC 0)) (Qab q (J {0, 3, 4}) (J {0, 2, 3})) =
      cut01DumbT a q c J I JC IC := by
  have c1 := isCreation_host0E a J I h3
  have c2 := isCreation_reflectOp (isCreation_cut1RState0 JC IC q c hTC)
  rw [e₁, e₃, e₄] at c2
  unfold cut01DumbT
  set Y := Qab q (J {0, 3, 4}) (J {0, 2, 3}) with hY
  set P := J {0, 2, 4} + I 3 + J {0, 1, 4} with hP
  set V := J {1, 2, 4} + (JC {1, 2, 4} + IC 0) with hV
  set RS := reflectOp k (J {1, 2, 4} + JC {1, 2, 4} + IC 0 + (J {1, 3, 4} + J {1, 2, 3})) * cut1RState0 JC IC q c
    with hRS
  set A := sh (J {1, 2, 3} + J {1, 3, 4}) Y with hA
  set QQ := Qab q (J {1, 2, 3}) (J {1, 3, 4}) with hQQ
  set Nc := nestCap q (J {1, 3, 4} + J {1, 2, 3}) (IC 0 + JC {1, 2, 4} + J {1, 2, 4}) with hNc
  set jw := (jwAt q 0 (J {1, 2, 4}) : Module.End k (ModelSpace k)) with hjw
  have i1 : jw * sh V Y = sh V Y * jw := jwAt_comm_sh q (by omega) _
  have i2 : RS * sh V Y = sh (J {1, 2, 4} + JC {1, 2, 4} + IC 0 + (J {1, 3, 4} + J {1, 2, 3}) + V) Y * RS := by
    rw [c2 (sh V Y), sh_sh]
  have i3 : Nc * sh (J {1, 2, 4} + JC {1, 2, 4} + IC 0 + (J {1, 3, 4} + J {1, 2, 3}) + V) Y =
      sh (J {1, 2, 3} + J {1, 3, 4}) Y * Nc := by
    have := nestCap_comm_sh q (s := J {1, 2, 3} + J {1, 3, 4}) (l := J {1, 3, 4} + J {1, 2, 3}) (by omega) Y
      (IC 0 + JC {1, 2, 4} + J {1, 2, 4})
    rwa [show J {1, 2, 3} + J {1, 3, 4} + 2 * (IC 0 + JC {1, 2, 4} + J {1, 2, 4}) =
      J {1, 2, 4} + JC {1, 2, 4} + IC 0 + (J {1, 3, 4} + J {1, 2, 3}) + V by omega] at this
  have i4 : QQ * sh (J {1, 2, 3} + J {1, 3, 4}) Y = sh (J {1, 2, 3} + J {1, 3, 4}) Y * QQ :=
    Qab_comm_sh q le_rfl _
  have i5 : A * sh (J {1, 2, 3} + J {1, 3, 4}) Y = A := by rw [hA, ← sh_mul, Qab_idem q _ _ hd]
  have inner : A * (QQ * Nc * RS * jw) * sh V Y = A * (QQ * Nc * RS * jw) := by
    simp only [mul_assoc]
    rw [i1, ← mul_assoc RS, i2, mul_assoc, ← mul_assoc Nc, i3, mul_assoc, ← mul_assoc QQ, i4, mul_assoc,
      ← mul_assoc A, i5]
  have o1 : (jwAt q 0 (J {0, 2, 4}) : Module.End k (ModelSpace k)) * sh (J {0, 2, 4} + (JC {1, 2, 4} + IC 0)) Y =
      sh (J {0, 2, 4} + (JC {1, 2, 4} + IC 0)) Y * jwAt q 0 (J {0, 2, 4}) := jwAt_comm_sh q (by omega) _
  have o2 : sh (J {0, 2, 4}) (host0E a J I) * sh (J {0, 2, 4} + (JC {1, 2, 4} + IC 0)) Y =
      sh P (sh V Y) * sh (J {0, 2, 4}) (host0E a J I) := by
    have := congrArg (sh (J {0, 2, 4})) (c1 (sh (JC {1, 2, 4} + IC 0) Y))
    rw [sh_mul, sh_mul, sh_sh, sh_sh, sh_sh] at this
    rw [this, sh_sh]
    congr 2
    omega
  have o3 : sh P (A * (QQ * Nc * RS * jw)) * sh P (sh V Y) = sh P (A * (QQ * Nc * RS * jw)) := by
    rw [← sh_mul, inner]
  rw [mul_assoc _ (jwAt q 0 (J {0, 2, 4})), o1, ← mul_assoc, mul_assoc _ (sh (J {0, 2, 4}) (host0E a J I)), o2,
    ← mul_assoc, mul_assoc _ (sh P _) (sh P (sh V Y)), o3]

/-- The mirrored guest in the slot `0̂` of the dumbbell costate with the vertex `V(g, e; i)` of the channel below it:
an operator from the strands `(124, w)` of the host (`w = g + e - 2i`, the face `012`) to its strands `(123, 134)`. -/
noncomputable def cut01SlotX (q : kˣ) (c : k) (J JC : Finset (Fin 5) → ℕ) (IC : Fin 5 → ℕ) (i : ℕ) :
    Module.End k (ModelSpace k) :=
  nestCap q (J {1, 3, 4} + J {1, 2, 3}) (IC 0 + JC {1, 2, 4} + J {1, 2, 4}) *
    (reflectOp k (J {1, 2, 4} + JC {1, 2, 4} + IC 0 + (J {1, 3, 4} + J {1, 2, 3})) * cut1RState0 JC IC q c) *
    jwAt q 0 (J {1, 2, 4}) * sh (J {1, 2, 4}) (Vop q (JC {1, 2, 4}) (IC 0) i)

/-- **The slot `0̂` of the dumbbell costate with the vertex of the channel**: `cut01DumbT · sh_024 V(g, e; i)` is the
top of the host with the projectors of `(034, 023)`, the slot `0̂` holding `Q(123, 134) · X · Q(124, w)` with
`X = cut01SlotX` (the mirrored guest and the vertex), and the base of the host. The vertex is carried up past the
base (`isCreation_host0E`); its input projector is the projector of the leg `w`. -/
theorem cut01DumbT_mul_sh_Vop (a q : kˣ) (c : k) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)
    (JC : Finset (Fin 5) → ℕ) (IC : Fin 5 → ℕ) (h3 : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (I 3)) (i : ℕ)
    (hd124 : ∀ j, j < J {1, 2, 4} → chebD (loopVal q) j ≠ 0)
    (hdw : ∀ j, j < JC {1, 2, 4} + IC 0 - 2 * i → chebD (loopVal q) j ≠ 0) :
    cut01DumbT a q c J I JC IC * sh (J {0, 2, 4}) (Vop q (JC {1, 2, 4}) (IC 0) i) =
      net15jCutTop01 a J I * sh (J {0, 2, 4} + I 3 + J {0, 1, 4})
          (sh (J {1, 2, 3} + J {1, 3, 4}) (Qab q (J {0, 3, 4}) (J {0, 2, 3}))) *
        sh (J {0, 2, 4} + I 3 + J {0, 1, 4})
          (Qab q (J {1, 2, 3}) (J {1, 3, 4}) * cut01SlotX q c J JC IC i *
            Qab q (J {1, 2, 4}) (JC {1, 2, 4} + IC 0 - 2 * i)) *
        (sh (J {0, 2, 4}) (host0E a J I) * jwAt q 0 (J {0, 2, 4})) := by
  have c1 := isCreation_host0E a J I h3
  unfold cut01DumbT cut01SlotX
  set V := (Vop q (JC {1, 2, 4}) (IC 0) i : Module.End k (ModelSpace k)) with hV
  set P := J {0, 2, 4} + I 3 + J {0, 1, 4} with hP
  set RS := reflectOp k (J {1, 2, 4} + JC {1, 2, 4} + IC 0 + (J {1, 3, 4} + J {1, 2, 3})) * cut1RState0 JC IC q c
    with hRS
  set A := sh (J {1, 2, 3} + J {1, 3, 4}) (Qab q (J {0, 3, 4}) (J {0, 2, 3})) with hA
  set QQ := Qab q (J {1, 2, 3}) (J {1, 3, 4}) with hQQ
  set Nc := nestCap q (J {1, 3, 4} + J {1, 2, 3}) (IC 0 + JC {1, 2, 4} + J {1, 2, 4}) with hNc
  set jw := (jwAt q 0 (J {1, 2, 4}) : Module.End k (ModelSpace k)) with hjw
  set w := JC {1, 2, 4} + IC 0 - 2 * i with hw
  have o1 : (jwAt q 0 (J {0, 2, 4}) : Module.End k (ModelSpace k)) * sh (J {0, 2, 4}) V =
      sh (J {0, 2, 4}) V * jwAt q 0 (J {0, 2, 4}) := jwAt_comm_sh q (by omega) _
  have o2 : sh (J {0, 2, 4}) (host0E a J I) * sh (J {0, 2, 4}) V =
      sh P (sh (J {1, 2, 4}) V) * sh (J {0, 2, 4}) (host0E a J I) := by
    have := congrArg (sh (J {0, 2, 4})) (c1 V)
    rw [sh_mul, sh_mul, sh_sh] at this
    rw [this, sh_sh]
    congr 2
    omega
  have x1 : sh (J {1, 2, 4}) V * jw = jw * sh (J {1, 2, 4}) V := (jwAt_comm_sh q (by omega) _).symm
  have x2 : jw * jw = jw := jwAt_idem q le_rfl hd124
  have x3 : sh (J {1, 2, 4}) V * jwAt q (J {1, 2, 4}) w = sh (J {1, 2, 4}) V := by
    have hVw : V * jwAt q 0 w = V := by
      rw [hV, Vop, mul_assoc, jwAt_idem q le_rfl hdw]
    rw [show (jwAt q (J {1, 2, 4}) w : Module.End k (ModelSpace k)) = sh (J {1, 2, 4}) (jwAt q 0 w) by
      rw [sh_jwAt, zero_add], ← sh_mul, hVw]
  have inner : A * (QQ * Nc * RS * jw) * sh (J {1, 2, 4}) V =
      A * (QQ * (Nc * RS * jw * sh (J {1, 2, 4}) V) * Qab q (J {1, 2, 4}) w) := by
    rw [Qab]
    simp only [hRS, mul_assoc]
    rw [push_aux x1, ← mul_assoc jw jw, x2, x3]
  rw [mul_assoc _ (jwAt q 0 (J {0, 2, 4})), o1, ← mul_assoc, mul_assoc _ (sh (J {0, 2, 4}) (host0E a J I)), o2,
    ← mul_assoc, mul_assoc _ (sh P _) (sh P (sh (J {1, 2, 4}) V)), ← sh_mul, inner, sh_mul]
  simp only [mul_assoc]

end dumbCostate

section vanish

variable {r : ℕ}

/-- The colours of the slot legs of the host `01245` in the reversed labels. -/
lemma star33_rev_slots (c : Finset (Fin 6) → ℕ) :
    revJ (locCol v01245 c) {0, 2, 4} = c {0, 2, 5} ∧ revJ (locCol v01245 c) {0, 3, 4} = c {0, 1, 5} ∧
    revJ (locCol v01245 c) {0, 2, 3} = c {1, 2, 5} ∧ revJ (locCol v01245 c) {1, 2, 4} = c {0, 2, 4} ∧
    revJ (locCol v01245 c) {1, 2, 3} = c {1, 2, 4} ∧ revJ (locCol v01245 c) {1, 3, 4} = c {0, 1, 4} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [revJ, locCol] <;> congr 1 <;> decide

lemma cut01DumbT_mul_jw {k : Type*} [Field k] (a q : kˣ) (c : k) (J : Finset (Fin 5) → ℕ) (I : Fin 5 → ℕ)
    (JC : Finset (Fin 5) → ℕ) (IC : Fin 5 → ℕ) (hd : ∀ j, j < J {0, 2, 4} → chebD (loopVal q) j ≠ 0) :
    cut01DumbT a q c J I JC IC * jwAt q 0 (J {0, 2, 4}) = cut01DumbT a q c J I JC IC := by
  unfold cut01DumbT
  rw [mul_assoc _ (jwAt q 0 _), jwAt_idem q le_rfl hd]

/-- **A channel of the face `012` with no colour of a slot vanishes.** At `q = e^{-iπ/r}`, for an admissible base
colouring `c₁` and a channel `i` of the dumbbell `(g, e) = (c₁ {0, 2, 3}, c₁ {0, 1, 2, 3})` within the level, whose
face colour `w = g + e - 2i` has no admissible colour of the slot `0125` (`(w, 025)` and `(015, 125)`) or none of the
slot `0124` (`(024, w)` and `(124, 014)`), the dumbbell term `⟨T · sh_024 (V_i W_i) · B⟩` is `0`.
Slot `0125`: the four bands `025, w, 015, 125` between `W_i` and `V_i` (`closedVal_four_legs_not_qAdm_root`; the
costate absorbs `Q(015, 125)`, `cut01DumbT_mul_sh_Qab`). Slot `0124`: the vertex `V_i` carried into the slot `0̂` of
the host (`cut01DumbT_mul_sh_Vop`), the slot vanishes (`closedVal_slot_not_qAdm_root`). -/
theorem closedVal_star33Dumb_slotless (hr3 : 3 ≤ r) (c₁ : Finset (Fin 6) → ℕ) (hc₁ : ∀ F, c₁ F ≤ r - 2)
    (hA : star33BeforeAdm r c₁) {i : ℕ} (hig : i ≤ c₁ {0, 2, 3}) (hie : i ≤ c₁ {0, 1, 2, 3})
    (hle : c₁ {0, 2, 3} + c₁ {0, 1, 2, 3} - i ≤ r - 2)
    (hslot : (¬ ∃ z, qAdm r (c₁ {0, 2, 3} + c₁ {0, 1, 2, 3} - 2 * i) (c₁ {0, 2, 5}) z ∧
        qAdm r (c₁ {0, 1, 5}) (c₁ {1, 2, 5}) z) ∨
      ¬ ∃ y, qAdm r (c₁ {0, 2, 4}) (c₁ {0, 2, 3} + c₁ {0, 1, 2, 3} - 2 * i) y ∧
        qAdm r (c₁ {1, 2, 4}) (c₁ {0, 1, 4}) y) :
    closedVal (star33DumbT r c₁ *
        sh (revJ (locCol v01245 c₁) {0, 2, 4})
          (Vop (qE (-(Real.pi / r))) (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) i *
            Wop (qE (-(Real.pi / r))) (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) i) *
        cut1RState0 (revJ (locCol v01235 c₁)) (revI (locTet v01235 c₁)) (qE (-(Real.pi / r)))
          ((aHalf (-(Real.pi / r)) : ℂ))⁻¹) = 0 := by
  obtain ⟨oA, oB, oC, ⟨z0, hz0⟩, ⟨y0, hy0⟩⟩ := hA
  have hz0' : z0 ≤ r - 2 := by have := hz0.1; unfold qAdm Lightlike.Pentagon.Tri at this; omega
  have hy0' : y0 ≤ r - 2 := by have := hy0.1; unfold qAdm Lightlike.Pentagon.Tri at this; omega
  have hNA : Net15jQAdm r (locCol v01245 c₁) (locTet v01245 (star33ColB c₁ z0 y0)) := by
    rw [locTet_A_colB]; exact (star33B_adm_A c₁ z0 y0).2 ⟨oA, hz0, hy0⟩
  have hNB : Net15jQAdm r (locCol v01235 c₁) (locTet v01235 (star33ColB c₁ z0 y0)) := by
    rw [locTet_B_colB]; exact (star33B_adm_B c₁ z0).2 ⟨oB, hz0⟩
  have hNC : Net15jQAdm r (locCol v01234 c₁) (locTet v01234 (star33ColB c₁ z0 y0)) := by
    rw [locTet_C_colB]; exact (star33B_adm_C c₁ y0).2 ⟨oC, hy0⟩
  have hIA : revI (locTet v01245 (star33ColB c₁ z0 y0)) =
      Function.update (Function.update (revI (locTet v01245 c₁)) 0 y0) 1 z0 := by
    rw [locTet_A_colB, revI_update_three, revI_update_four]
  have hIB : revI (locTet v01235 (star33ColB c₁ z0 y0)) = Function.update (revI (locTet v01235 c₁)) 1 z0 := by
    rw [locTet_B_colB, revI_update_three]
  have hIC : revI (locTet v01234 (star33ColB c₁ z0 y0)) = Function.update (revI (locTet v01234 c₁)) 1 y0 := by
    rw [locTet_C_colB, revI_update_three]
  have hTA := net15jAdmissible_of_qAdm (net15jQAdm_rev hNA)
  have hTB := net15jAdmissible_of_qAdm (net15jQAdm_rev hNB)
  have hTC := net15jAdmissible_of_qAdm (net15jQAdm_rev hNC)
  rw [hIA] at hTA
  rw [hIB] at hTB
  rw [hIC] at hTC
  have hd : ∀ j, j < r - 1 → chebD (loopVal (qE (-(Real.pi / r)))) j ≠ 0 := fun j hj =>
    IsRootAngle.chebD_ne (r := r) (θ₀ := -(Real.pi / r)) (Or.inr rfl) (by omega) (by omega)
  have hJ : ∀ v : Fin 5 → Fin 6, ∀ s, revJ (locCol v c₁) s ≤ r - 1 := fun v s => le_trans (hc₁ _) (by omega)
  have hIv : ∀ v : Fin 5 → Fin 6, ∀ m, revI (locTet v c₁) m ≤ r - 1 := fun v m => le_trans (hc₁ _) (by omega)
  have hIA' : ∀ m, Function.update (Function.update (revI (locTet v01245 c₁)) 0 y0) 1 z0 m ≤ r - 1 := by
    intro m; simp only [Function.update_apply]; split_ifs
    · omega
    · omega
    · exact hIv _ m
  have hIB' : ∀ m, Function.update (revI (locTet v01235 c₁)) 1 z0 m ≤ r - 1 := by
    intro m; simp only [Function.update_apply]; split_ifs
    · omega
    · exact hIv _ m
  have hIC' : ∀ m, Function.update (revI (locTet v01234 c₁)) 1 y0 m ≤ r - 1 := by
    intro m; simp only [Function.update_apply]; split_ifs
    · omega
    · exact hIv _ m
  obtain ⟨e₁, e₂, e₃, e₄, f₁, f₂, f₃, f₄⟩ := revJ_locCol_star33_shared c₁
  obtain ⟨s1, s2, s3, s4, -, -, -⟩ := star33_I0_shared c₁
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := star33_rev_slots c₁
  set J := revJ (locCol v01245 c₁)
  set IA := Function.update (Function.update (revI (locTet v01245 c₁)) 0 y0) 1 z0
  set JC := revJ (locCol v01234 c₁)
  set IC := Function.update (revI (locTet v01234 c₁)) 1 y0
  set JB := revJ (locCol v01235 c₁)
  set IB := Function.update (revI (locTet v01235 c₁)) 1 z0
  have hIC0 : IC 0 = c₁ {0, 1, 2, 3} := by
    simp only [IC, Function.update_of_ne (by decide : (0 : Fin 5) ≠ 1)]; exact s2
  have hIB0 : IB 0 = c₁ {0, 1, 2, 3} := by
    simp only [IB, Function.update_of_ne (by decide : (0 : Fin 5) ≠ 1)]; exact s1
  have hTθ : ∀ θ, IsTLWord (qE θ) (J {0, 2, 4} + (c₁ {0, 2, 3} + c₁ {0, 1, 2, 3}) + (J {0, 3, 4} + J {0, 2, 3})) 0
      (cut01DumbT (aHalf θ) (qE θ) (aHalf θ : ℂ) J IA JC IC) := fun θ => by
    have := isTLWord_cut01DumbT θ J IA JC IC hTA hTC e₁ e₃ e₄
    rwa [s4, hIC0] at this
  have hBθ : ∀ θ, IsTLWord (qE θ) 0 (J {0, 2, 4} + (c₁ {0, 2, 3} + c₁ {0, 1, 2, 3}) + (J {0, 3, 4} + J {0, 2, 3}))
      (cut1RState0 JB IB (qE θ) (((aHalf θ)⁻¹ : ℂˣ) : ℂ)) := fun θ => by
    have := isTLWord_cut1RState0 JB IB (qE θ) (((aHalf θ)⁻¹ : ℂˣ) : ℂ) hTB 0
    rw [f₂, f₃, f₄, s3, hIB0] at this
    exact this.cast_counts rfl (by omega)
  have hTc : ∀ w, EntryCont (J {0, 2, 4} + (c₁ {0, 2, 3} + c₁ {0, 1, 2, 3}) + (J {0, 3, 4} + J {0, 2, 3}) + w) w
      (fun θ => cut01DumbT (aHalf θ) (qE θ) (aHalf θ : ℂ) J IA JC IC) (-(Real.pi / r)) := fun w => by
    have := entryCont_cut01DumbT (-(Real.pi / r)) J IA JC IC hTA hTC e₁ e₃ e₄ hd (hJ _) hIA' (hJ _) hIC' w
    rwa [s4, hIC0] at this
  have hBc : ∀ w, EntryCont w (J {0, 2, 4} + (c₁ {0, 2, 3} + c₁ {0, 1, 2, 3}) + (J {0, 3, 4} + J {0, 2, 3}) + w)
      (fun θ => cut1RState0 JB IB (qE θ) (((aHalf θ)⁻¹ : ℂˣ) : ℂ)) (-(Real.pi / r)) := fun w => by
    have := entryCont_cut1RState0 JB IB (-(Real.pi / r)) (fun θ => (((aHalf θ)⁻¹ : ℂˣ) : ℂ))
      (fun s m n M h => entryCont_bundleX_inv (-(Real.pi / r)) s m n h) hd (hJ _) hIB' hTB w
    rw [f₂, f₃, f₄, s3, hIB0] at this
    exact this.cast_counts rfl (by omega)
  have h3A : IsTriad (J {1, 2, 4}) (J {0, 1, 4}) (IA 3) := hTA.2.2.2.2.2.2.2.2.2
  have hJ2 : ∀ s, J s ≤ r - 2 := fun s => hc₁ _
  have hθ : IsRootAngle r (-(Real.pi / r)) := Or.inr rfl
  set θ₀ : ℝ := -(Real.pi / r) with hθ₀
  set g := c₁ {0, 2, 3} with hgdef
  set e := c₁ {0, 1, 2, 3} with hedef
  set w := g + e - 2 * i with hw
  set t := J {0, 3, 4} + J {0, 2, 3} with ht
  have hg2 := hc₁ {0, 2, 3}
  have he2 := hc₁ {0, 1, 2, 3}
  have hconv : star33DumbT r c₁ * sh (J {0, 2, 4}) (Vop (qE θ₀) g e i * Wop (qE θ₀) g e i) *
      cut1RState0 JB (revI (locTet v01235 c₁)) (qE θ₀) ((aHalf θ₀ : ℂ))⁻¹ =
      (cut01DumbT (aHalf θ₀) (qE θ₀) (aHalf θ₀ : ℂ) J IA JC IC * sh (J {0, 2, 4}) (Vop (qE θ₀) g e i)) *
        (sh (J {0, 2, 4}) (Wop (qE θ₀) g e i) * cut1RState0 JB IB (qE θ₀) (((aHalf θ₀)⁻¹ : ℂˣ) : ℂ)) := by
    rw [sh_mul, Units.val_inv_eq_inv_val]
    simp only [mul_assoc]
    rfl
  rw [hconv]
  rcases hslot with hs | hs
  · -- the slot `0125`: four legs below the dumbbell
    have hdmax : ∀ j, j < max (J {0, 3, 4}) (J {0, 2, 3}) → chebD (loopVal (qE θ₀)) j ≠ 0 := fun j hj =>
      hd j (by have := max_le (hJ2 {0, 3, 4}) (hJ2 {0, 2, 3}); omega)
    have t1 := cut01DumbT_mul_jw (aHalf θ₀) (qE θ₀) (aHalf θ₀ : ℂ) J IA JC IC
      (fun j hj => hd j (by have := hJ2 {0, 2, 4}; omega))
    have t2 := cut01DumbT_mul_sh_Qab (aHalf θ₀) (qE θ₀) (aHalf θ₀ : ℂ) J IA JC IC h3A hTC e₁ e₃ e₄ hdmax
    rw [s4, hIC0] at t2
    have v1 : sh (J {0, 2, 4}) (Vop (qE θ₀) g e i) * jwAt (qE θ₀) 0 (J {0, 2, 4}) =
        jwAt (qE θ₀) 0 (J {0, 2, 4}) * sh (J {0, 2, 4}) (Vop (qE θ₀) g e i) := (jwAt_comm_sh _ (by omega) _).symm
    have v2 : sh (J {0, 2, 4}) (Vop (qE θ₀) g e i) * jwAt (qE θ₀) (J {0, 2, 4}) w =
        sh (J {0, 2, 4}) (Vop (qE θ₀) g e i) := by
      have hVw : Vop (qE θ₀) g e i * jwAt (qE θ₀) 0 w = Vop (qE θ₀) g e i := by
        rw [Vop, mul_assoc, jwAt_idem (qE θ₀) le_rfl (fun j hj => hd j (by omega))]
      rw [show (jwAt (qE θ₀) (J {0, 2, 4}) w : Module.End ℂ (ModelSpace ℂ)) = sh (J {0, 2, 4}) (jwAt (qE θ₀) 0 w)
        by rw [sh_jwAt, zero_add], ← sh_mul, hVw]
    have v3 : sh (J {0, 2, 4}) (Vop (qE θ₀) g e i) *
        sh (J {0, 2, 4} + w) (Qab (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3})) =
        sh (J {0, 2, 4} + (g + e)) (Qab (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3})) *
          sh (J {0, 2, 4}) (Vop (qE θ₀) g e i) := by
      have := pass_Vop (qE θ₀) (p := J {0, 2, 4}) (x := g) (y := e) (f := i) (s := J {0, 2, 4} + w) hig hie
        (by omega) (Qab (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3})) 1
      rwa [mul_one, mul_one, show J {0, 2, 4} + w + 2 * i = J {0, 2, 4} + (g + e) by omega] at this
    have key := closedVal_four_legs_not_qAdm_root (θ₀ := θ₀) hθ (by omega) (a := J {0, 2, 4}) (b := w)
      (c := J {0, 3, 4}) (d := J {0, 2, 3})
      (T := fun θ => cut01DumbT (aHalf θ) (qE θ) (aHalf θ : ℂ) J IA JC IC * sh (J {0, 2, 4}) (Vop (qE θ) g e i))
      (B := fun θ => sh (J {0, 2, 4}) (Wop (qE θ) g e i) * cut1RState0 JB IB (qE θ) (((aHalf θ)⁻¹ : ℂˣ) : ℂ))
      (hJ2 _) (by omega) (hJ2 _) (hJ2 _)
      (fun θ => (hTθ θ).mul ((isTLWord_sh_Vop (qE θ) (p := J {0, 2, 4}) (x := g) (y := e) (f := i)
        (m := J {0, 2, 4} + w + t) hig hie (by omega)).cast_counts rfl (by omega)))
      (fun θ => ((isTLWord_sh_Wop (qE θ) (p := J {0, 2, 4}) (x := g) (y := e) (f := i)
        (m := J {0, 2, 4} + w + t) hig hie (by omega)).cast_counts (by omega) rfl).mul (hBθ θ))
      (fun w' => (hTc w').mul ((entryCont_sh_Vop (p := J {0, 2, 4}) (x := g) (y := e) (f := i)
        (m := J {0, 2, 4} + w + t + w') (N := r - 1) θ₀ hig hie (by omega) (by omega) (by omega) (by omega)
        hd).cast_counts rfl (by omega)))
      (fun w' => ((entryCont_sh_Wop (p := J {0, 2, 4}) (x := g) (y := e) (f := i)
        (m := J {0, 2, 4} + w + t + w') (N := r - 1) θ₀ hig hie (by omega) (by omega) (by omega) (by omega)
        hd).cast_counts (by omega) rfl).mul (hBc w'))
      (by
        show cut01DumbT (aHalf θ₀) (qE θ₀) (aHalf θ₀ : ℂ) J IA JC IC * sh (J {0, 2, 4}) (Vop (qE θ₀) g e i) *
          Qab (qE θ₀) (J {0, 2, 4}) w =
          cut01DumbT (aHalf θ₀) (qE θ₀) (aHalf θ₀ : ℂ) J IA JC IC * sh (J {0, 2, 4}) (Vop (qE θ₀) g e i)
        rw [Qab, ← mul_assoc, mul_assoc (cut01DumbT _ _ _ _ _ _ _), v1, ← mul_assoc, t1, mul_assoc, v2])
      (by
        show cut01DumbT (aHalf θ₀) (qE θ₀) (aHalf θ₀ : ℂ) J IA JC IC * sh (J {0, 2, 4}) (Vop (qE θ₀) g e i) *
          sh (J {0, 2, 4} + w) (Qab (qE θ₀) (J {0, 3, 4}) (J {0, 2, 3})) =
          cut01DumbT (aHalf θ₀) (qE θ₀) (aHalf θ₀ : ℂ) J IA JC IC * sh (J {0, 2, 4}) (Vop (qE θ₀) g e i)
        rw [mul_assoc, v3, ← mul_assoc, t2])
      (fun z h1 h2 => hs ⟨z, qAdm_swap12 (by rwa [u1] at h1), by rwa [u2, u3] at h2⟩)
    exact key
  · -- the slot `0124`: the slot `0̂` of the host
    have hig' : i ≤ JC {1, 2, 4} := by omega
    have hie' : i ≤ IC 0 := by omega
    have kV := cut01DumbT_mul_sh_Vop (aHalf θ₀) (qE θ₀) (aHalf θ₀ : ℂ) J IA JC IC h3A i
      (fun j hj => hd j (by have := hJ2 {1, 2, 4}; omega)) (fun j hj => hd j (by omega))
    rw [s4, hIC0] at kV
    rw [kV]
    have key := closedVal_slot_not_qAdm_root (θ₀ := θ₀) hθ (by omega) (s := J {0, 2, 4} + IA 3 + J {0, 1, 4})
      (t := t) (a := J {1, 2, 4}) (b := w) (c := J {1, 2, 3}) (d := J {1, 3, 4})
      (T := fun θ => net15jCutTop01 (aHalf θ) J IA * sh (J {0, 2, 4} + IA 3 + J {0, 1, 4})
        (sh (J {1, 2, 3} + J {1, 3, 4}) (Qab (qE θ) (J {0, 3, 4}) (J {0, 2, 3}))))
      (B := fun θ => sh (J {0, 2, 4}) (host0E (aHalf θ) J IA) * jwAt (qE θ) 0 (J {0, 2, 4}) *
        (sh (J {0, 2, 4}) (Wop (qE θ) g e i) * cut1RState0 JB IB (qE θ) (((aHalf θ)⁻¹ : ℂˣ) : ℂ)))
      (X := fun θ => cut01SlotX (qE θ) (aHalf θ : ℂ) J JC IC i)
      (hJ2 _) (by omega) (hJ2 _) (hJ2 _)
      (fun θ => by
        have f4 := isTLWord_net15jCutTop01 (k := ℂ) (aHalf θ) J IA hTA
        rw [aHalf_sq] at f4
        have f3 := ((isTLWord_Qab_le (k := ℂ) (qE θ) (x := J {0, 3, 4}) (y := J {0, 2, 3}) (m := t) le_rfl).sh
          (J {1, 2, 3} + J {1, 3, 4})).sh (J {0, 2, 4} + IA 3 + J {0, 1, 4})
        exact (f4.mul (f3.cast_counts
          (show _ = J {0, 2, 4} + IA 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + J {0, 3, 4} + J {0, 2, 3} by omega)
          (show _ = J {0, 2, 4} + IA 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + J {0, 3, 4} + J {0, 2, 3} by
            omega))).cast_counts
          (show _ = J {0, 2, 4} + IA 3 + J {0, 1, 4} + (J {1, 2, 3} + J {1, 3, 4}) + t by omega) rfl)
      (fun θ => by
        have b2 := isTLWord_sh_Wop (qE θ) (p := J {0, 2, 4}) (x := g) (y := e) (f := i)
          (m := J {0, 2, 4} + w + t) hig hie (by omega)
        have b3 := isTLWord_jwAt (qE θ) (s := 0) (n := J {0, 2, 4}) (m := J {0, 2, 4} + w + t) (by omega)
        have b4 := (isTLWord_host0E (k := ℂ) (aHalf θ) J IA h3A (w + t)).sh (J {0, 2, 4})
        rw [aHalf_sq] at b4
        exact ((b4.cast_counts (by omega) (by omega)).mul b3).mul
          ((b2.cast_counts (by omega) rfl).mul (hBθ θ)))
      (fun w' => by
        have f4 := entryCont_net15jCutTop01 J IA θ₀ hd (hJ _) hIA' hTA w'
        have f3 := entryCont_sh_Qab θ₀ (u := J {0, 2, 4} + IA 3 + J {0, 1, 4} + (J {1, 2, 3} + J {1, 3, 4}))
          (x := J {0, 3, 4}) (y := J {0, 2, 3})
          (m := J {0, 2, 4} + IA 3 + J {0, 1, 4} + (J {1, 2, 3} + J {1, 3, 4}) + t + w') (by omega)
          (fun j hj => hd j (by have := hJ2 {0, 3, 4}; omega)) (fun j hj => hd j (by have := hJ2 {0, 2, 3}; omega))
        exact (f4.mul ((f3.congr fun θ => (sh_sh _ _ _).symm).cast_counts
          (show _ = J {0, 2, 4} + IA 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + J {0, 3, 4} + J {0, 2, 3} + w' by
            omega)
          (show _ = J {0, 2, 4} + IA 3 + J {0, 1, 4} + J {1, 2, 3} + J {1, 3, 4} + J {0, 3, 4} + J {0, 2, 3} + w' by
            omega))).cast_counts
          (show _ = J {0, 2, 4} + IA 3 + J {0, 1, 4} + (J {1, 2, 3} + J {1, 3, 4}) + t + w' by omega) rfl)
      (fun w' => by
        have b2 := entryCont_sh_Wop (p := J {0, 2, 4}) (x := g) (y := e) (f := i)
          (m := J {0, 2, 4} + w + t + w') (N := r - 1) θ₀ hig hie (by omega) (by omega) (by omega) (by omega) hd
        have b3 := entryCont_jwAt (n := J {0, 2, 4} + w + t + w') (s := 0) θ₀ (J {0, 2, 4}) (by omega)
          (fun j hj => hd j (by have := hJ2 {0, 2, 4}; omega))
        have b4 := (entryCont_host0E θ₀ J IA h3A hd (hJ _) hIA' (w + t + w')).sh (J {0, 2, 4})
        exact ((b4.cast_counts (by omega) (by omega)).mul b3).mul
          ((b2.cast_counts (by omega) rfl).mul (hBc w')))
      (fun θ => by
        have hS := isTLWord_cut1RState0 JC IC (qE θ) (aHalf θ : ℂ) hTC 0
        rw [e₁, e₃, e₄] at hS
        have hR := (hS.cast_counts rfl (add_zero _)).reflect
        rw [reflectOp_zero, mul_one] at hR
        have x1 := isTLWord_jwAt (qE θ) (s := 0) (n := J {1, 2, 4}) (m := J {1, 2, 4} + JC {1, 2, 4} + IC 0)
          (by omega)
        have x2 := (hR.widen (J {1, 2, 4} + JC {1, 2, 4} + IC 0)).cast_counts (zero_add _)
          (show _ = J {1, 3, 4} + J {1, 2, 3} + 2 * (IC 0 + JC {1, 2, 4} + J {1, 2, 4}) by omega)
        have x3 := isTLWord_nestCap (qE θ) (l := J {1, 3, 4} + J {1, 2, 3}) (m := J {1, 3, 4} + J {1, 2, 3}) le_rfl
          (IC 0 + JC {1, 2, 4} + J {1, 2, 4})
        have x0 := isTLWord_sh_Vop (qE θ) (p := J {1, 2, 4}) (x := JC {1, 2, 4}) (y := IC 0) (f := i)
          (m := J {1, 2, 4} + w) hig' hie' (by omega)
        exact (((x3.mul x2).mul x1).mul (x0.cast_counts rfl (by omega))).cast_counts rfl (by omega))
      (fun w' => by
        have x1 := entryCont_jwAt (n := J {1, 2, 4} + JC {1, 2, 4} + IC 0 + w') (s := 0) θ₀ (J {1, 2, 4})
          (by omega) (fun j hj => hd j (by have := hJ2 {1, 2, 4}; omega))
        have x2 := (entryCont_reflectOp _ (J {1, 2, 4} + JC {1, 2, 4} + IC 0 + w') θ₀).mul
          (entryCont_cut1RState0 JC IC θ₀ (fun θ => ((aHalf θ : ℂˣ) : ℂ)) (entryCont_bundleX_aHalf θ₀) hd (hJ _)
            hIC' hTC (J {1, 2, 4} + JC {1, 2, 4} + IC 0 + w'))
        rw [e₁, e₃, e₄] at x2
        have x3 := entryCont_nestCap' (l := J {1, 3, 4} + J {1, 2, 3}) (m := J {1, 3, 4} + J {1, 2, 3} + w')
          (by omega) θ₀ (IC 0 + JC {1, 2, 4} + J {1, 2, 4})
        have x0 := entryCont_sh_Vop (p := J {1, 2, 4}) (x := JC {1, 2, 4}) (y := IC 0) (f := i)
          (m := J {1, 2, 4} + w + w') (N := r - 1) θ₀ hig' hie' (by omega) (by omega) (by omega) (by omega) hd
        refine ((((x3.cast_counts (show _ = J {1, 2, 4} + JC {1, 2, 4} + IC 0 + (J {1, 3, 4} + J {1, 2, 3}) +
          (J {1, 2, 4} + JC {1, 2, 4} + IC 0 + w') by omega) rfl).mul x2).mul x1).mul
            (x0.cast_counts rfl (by omega))).cast_counts rfl (by omega) |>.congr fun θ => ?_
        rfl)
      (fun z h1 h2 => hs ⟨z, by rwa [u4] at h1, by rwa [u5, u6] at h2⟩)
    refine Eq.trans ?_ key
    simp only [mul_assoc]
    rfl

/-- **The face sum of the glued host before the move, with no condition on the other face colours**: for an
admissible colouring `c₁` (with `(x, y, e)` admissible), the sum over the colours `w` of `012` admissible with
`(g, e)` of `Δ_w / θ(g, e, w)` times the gated glued host recoloured at `012` is the closed value of the f-summed word.
A colour `w` that does not admit the glued host has no colour of a slot (`star33BeforeAdm_colB1`), so both its term
and its dumbbell channel vanish (`closedVal_star33Dumb_slotless`). -/
theorem star33Before_face_sum_gen (hr3 : 3 ≤ r) (c₁ : Finset (Fin 6) → ℕ) (hc₁ : ∀ F, c₁ F ≤ r - 2)
    (hA : star33BeforeAdm r c₁) (hxy : qAdm r (c₁ {1, 2, 3}) (c₁ {0, 1, 3}) (c₁ {0, 1, 2, 3})) :
    ∑ w ∈ range (r - 1), (if qAdm r (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) w then
        (tlDelta r w : ℂ) / (tlTheta r (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) w : ℂ) *
          star33GBefore r (Function.update c₁ {0, 1, 2} w) else 0) =
      closedVal (star33DumbT r c₁ *
        sh (revJ (locCol v01245 c₁) {0, 2, 4}) (Qab (qE (-(Real.pi / r))) (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3})) *
        cut1RState0 (revJ (locCol v01235 c₁)) (revI (locTet v01235 c₁)) (qE (-(Real.pi / r)))
          ((aHalf (-(Real.pi / r)) : ℂ))⁻¹) := by
  have hg := hc₁ {0, 2, 3}
  have he := hc₁ {0, 1, 2, 3}
  rw [← sum_channels_eq (r := r) (by omega) hg he (fun w => (tlDelta r w : ℂ) /
    (tlTheta r (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) w : ℂ) * star33GBefore r (Function.update c₁ {0, 1, 2} w))]
  have hR : closedVal (star33DumbT r c₁ *
      sh (revJ (locCol v01245 c₁) {0, 2, 4}) (Qab (qE (-(Real.pi / r))) (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3})) *
      cut1RState0 (revJ (locCol v01235 c₁)) (revI (locTet v01235 c₁)) (qE (-(Real.pi / r)))
        ((aHalf (-(Real.pi / r)) : ℂ))⁻¹) =
      ∑ i ∈ (Finset.range (min (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) + 1)).filter
          (fun i => c₁ {0, 2, 3} + c₁ {0, 1, 2, 3} - i ≤ r - 2),
        (kapRec (qE (-(Real.pi / r))) (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) i)⁻¹ *
          closedVal (star33DumbT r c₁ *
            sh (revJ (locCol v01245 c₁) {0, 2, 4})
              (Vop (qE (-(Real.pi / r))) (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) i *
                Wop (qE (-(Real.pi / r))) (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3}) i) *
            cut1RState0 (revJ (locCol v01235 c₁)) (revI (locTet v01235 c₁)) (qE (-(Real.pi / r)))
              ((aHalf (-(Real.pi / r)) : ℂ))⁻¹) := by
    by_cases h0 : c₁ {0, 2, 3} = 0 ∨ c₁ {0, 1, 2, 3} = 0
    · exact closedVal_mid_band_Qab_zero_leg (θ₀ := -(Real.pi / r)) (Or.inr rfl) (by omega) h0 hg he
    · exact closedVal_star33Dumb_Qab hr3 c₁ hc₁ hA (by omega) (by omega)
  rw [hR]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  have := min_le_left (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3})
  have := min_le_right (c₁ {0, 2, 3}) (c₁ {0, 1, 2, 3})
  have hig : i ≤ c₁ {0, 2, 3} := by omega
  have hie : i ≤ c₁ {0, 1, 2, 3} := by omega
  have hq := qAdm_channel hig hie hi.2
  rw [kapRec_root (θ₀ := -(Real.pi / r)) (Or.inr rfl) (by omega) hig hie hq, inv_div, deltaKL_root_tl,
    thetaKL_root_tl hq]
  congr 1
  unfold star33GBefore
  split_ifs with hAi
  · exact (closedVal_star33Dumb_term hr3 c₁ hc₁ hig hie hi.2 hAi).symm
  · refine (closedVal_star33Dumb_slotless hr3 c₁ hc₁ hA hig hie hi.2 ?_).symm
    by_contra hcon
    obtain ⟨h1, h2⟩ := not_or.mp hcon
    obtain ⟨z, hz1, hz2⟩ := not_not.mp h1
    obtain ⟨y, hy1, hy2⟩ := not_not.mp h2
    apply hAi
    set w := c₁ {0, 2, 3} + c₁ {0, 1, 2, 3} - 2 * i
    have hself : star33ColB1 c₁ (c₁ {0, 1, 2, 3}) (c₁ {0, 1, 2}) = c₁ := by simp [star33ColB1]
    have hupd : star33ColB1 c₁ (c₁ {0, 1, 2, 3}) w = Function.update c₁ {0, 1, 2} w := by simp [star33ColB1]
    have f : ∀ F : Finset (Fin 6), F ≠ {0, 1, 2, 3} → F ≠ {0, 1, 2} →
        star33ColB1 c₁ (c₁ {0, 1, 2, 3}) w F = c₁ F := fun F h1 h2 => by
      simp only [star33ColB1, Function.update_of_ne h1, Function.update_of_ne h2]
    have hfw := (star33ColB1_faces c₁ (c₁ {0, 1, 2, 3}) w).2.2.2.2
    rw [← hupd]
    refine star33BeforeAdm_colB1 (by rw [hself]; exact hA) hxy hq ⟨z, ?_, ?_⟩ ⟨y, ?_, ?_⟩
    · rw [hfw, f _ (by decide) (by decide)]; exact hz1
    · rw [f _ (by decide) (by decide), f _ (by decide) (by decide)]; exact hz2
    · rw [hfw, f _ (by decide) (by decide)]; exact hy1
    · rw [f _ (by decide) (by decide), f _ (by decide) (by decide)]; exact hy2

/-- **The sum over `0123` and `012` of the glued hosts before the 3-3 move is the joined word, with the face level
discharged**: the hypothesis of `star33Before_join_of_full` (every colouring of `0123` and `012` admissible at the
dumbbells admits the glued host) is replaced by its `0123`-level part alone: every colour `e` of `0123` admissible with
`(123, 013)` has some colour `w` of `012` for which the colouring admits the glued host. The face colours `w` without
a slot colour are handled by `star33Before_face_sum_gen`. -/
theorem star33Before_join_of_face (r : ℕ) (c : Finset (Fin 6) → ℕ) (hc : ∀ F, c F ≤ r - 2)
    (h0123 : star33JoinAdm r c → ∀ e, qAdm r (c {1, 2, 3}) (c {0, 1, 3}) e →
      ∃ w, qAdm r (c {0, 2, 3}) e w ∧ star33BeforeAdm r (star33ColB1 c e w)) :
    ∑ x ∈ range (r - 1), ∑ w ∈ range (r - 1),
        (tlDelta r w : ℂ) * (cyTetWeight r (star33ColB1 c x w) {0, 1, 2, 3} : ℂ) * star33GBefore r (star33ColB1 c x w) =
      star33JoinBefore r c := by
  unfold star33JoinBefore
  by_cases hr3 : 3 ≤ r
  swap
  · by_cases hr : 2 ≤ r
    swap
    · rw [ite_eq_right (fun h => hr h.1), show r - 1 = 0 by omega, Finset.sum_range_zero]
    have hr2 : r = 2 := by omega
    subst hr2
    have h0 : c = fun _ => 0 := funext fun F => by have := hc F; omega
    subst h0
    have hcol : star33ColB1 (fun _ => 0) 0 0 = fun _ => 0 := by
      funext F; simp [star33ColB1, Function.update_apply]
    have hadm : star33BeforeAdm 2 (fun _ => 0) := by
      have q : qAdm 2 0 0 0 := by unfold qAdm Lightlike.Pentagon.Tri; omega
      exact ⟨⟨q, q, q, q, q, q⟩, ⟨q, q, q, q, q, q, q, q⟩, ⟨q, q, q, q, q, q, q, q⟩, ⟨0, q, q⟩, ⟨0, q, q⟩⟩
    have hJ : star33JoinAdm 2 (fun _ => 0) := ⟨0, le_rfl, 0, le_rfl, by rw [hcol]; exact hadm⟩
    rw [ite_eq_left ⟨le_rfl, hJ⟩, show 2 - 1 = 1 from rfl, Finset.sum_range_one, Finset.sum_range_one, hcol,
      cyTetWeight_zero le_rfl (by decide), tlDelta_zero le_rfl, star33GBefore, ite_eq_left hadm, star33BeforeWord_zero,
      star33DumbTW_zero, star33DumbBW_zero]
    simp [Qab, jwAt, jw_zero, sh_one]
  by_cases hJA : star33JoinAdm r c
  swap
  · rw [ite_eq_right (fun h => hJA h.2)]
    refine Finset.sum_eq_zero fun e he => Finset.sum_eq_zero fun w hw => ?_
    simp only [mem_range] at he hw
    simp only [star33GBefore, ite_eq_right (fun h => hJA ⟨e, by omega, w, by omega, h⟩), mul_zero]
  rw [ite_eq_left ⟨by omega, hJA⟩]
  have hF := h0123 hJA
  have hr : 2 ≤ r := by omega
  set q := qE (-(Real.pi / r)) with hq
  set x := c {1, 2, 3} with hx
  set y := c {0, 1, 3} with hy
  set g := c {0, 2, 3} with hg
  set s := revJ (locCol v01245 c) {0, 2, 4} + g with hs
  have hxr := hc {1, 2, 3}; have hyr := hc {0, 1, 3}; have hgr := hc {0, 2, 3}
  -- the inner sum over the face `012`, at a colour `e` of `0123`
  have inner : ∀ e ∈ range (r - 1), ∑ w ∈ range (r - 1),
      (tlDelta r w : ℂ) * (cyTetWeight r (star33ColB1 c e w) {0, 1, 2, 3} : ℂ) * star33GBefore r (star33ColB1 c e w) =
      if qAdm r x y e then (tlDelta r e : ℂ) / (tlTheta r x y e : ℂ) *
        closedVal (star33DumbTW r c * sh s (Vop q x y ((x + y - e) / 2) * Wop q x y ((x + y - e) / 2)) *
          star33DumbBW r c) else 0 := by
    intro e he
    have he' : e ≤ r - 2 := by simp only [mem_range] at he; omega
    have hwt : ∀ w, cyTetWeight r (star33ColB1 c e w) {0, 1, 2, 3} =
        tlDelta r e / (tlTheta r x y e * tlTheta r g e w) := fun w => by
      obtain ⟨f1, f2, f3, f4, f5⟩ := star33ColB1_faces c e w
      rw [cyTetWeight_0123, f1, f2, f3, f4, f5, tlTheta_swap12 r g e w, tlTheta_swap12 r x e y,
        tlTheta_swap23 r x y e]
    simp only [hwt]
    by_cases hxy : qAdm r x y e
    · rw [ite_eq_left hxy]
      obtain ⟨w1, hq1, hA1⟩ := hF e hxy
      have hw1 : w1 ≤ r - 2 := by unfold qAdm Lightlike.Pentagon.Tri at hq1; omega
      have hc1 := star33ColB1_le hc he' hw1
      obtain ⟨f1, f2, f3, f4, -⟩ := star33ColB1_faces c e w1
      have face := star33Before_face_sum_gen hr3 (star33ColB1 c e w1) hc1 hA1 (by rw [f1, f3, f4]; exact hxy)
      rw [star33Dumb_I0_vertex hr3 _ hc1 hA1] at face
      obtain ⟨t1, b1, p1⟩ := star33DumbW_colB1 r c e w1
      have p1' : revJ (locCol v01245 (star33ColB1 c e w1)) {0, 2, 4} = revJ (locCol v01245 c) {0, 2, 4} := by
        rw [f2] at p1; omega
      simp only [f1, f2, f3, f4, star33ColB1_update012, t1, b1, p1'] at face
      rw [← face, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hgw : qAdm r g e w
      · rw [ite_eq_left hgw]
        push_cast
        ring
      · rw [ite_eq_right hgw]
        have h0 : tlTheta r g e w = 0 := by unfold tlTheta; rw [ite_eq_right hgw]
        rw [h0]
        simp
    · rw [ite_eq_right hxy]
      have h0 : tlTheta r x y e = 0 := by unfold tlTheta; rw [ite_eq_right hxy]
      refine Finset.sum_eq_zero fun w _ => ?_
      rw [h0]
      simp
  rw [Finset.sum_congr rfl inner, ← sum_channels_eq hr hxr hyr (fun e => (tlDelta r e : ℂ) / (tlTheta r x y e : ℂ) *
    closedVal (star33DumbTW r c * sh s (Vop q x y ((x + y - e) / 2) * Wop q x y ((x + y - e) / 2)) *
      star33DumbBW r c))]
  obtain ⟨e0, he0, w0, hw0, hA0⟩ := hJA
  have key := closedVal_star33DumbW_Qab hr3 (star33ColB1 c e0 w0) (star33ColB1_le hc he0 hw0) hA0
  obtain ⟨t0, b0, p0⟩ := star33DumbW_colB1 r c e0 w0
  obtain ⟨-, -, f3, f4, -⟩ := star33ColB1_faces c e0 w0
  rw [t0, b0, p0, f3, f4] at key
  rw [key]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hj
  have := min_le_left x y; have := min_le_right x y
  have hqj : qAdm r x y (x + y - 2 * j) := by
    unfold qAdm Lightlike.Pentagon.Tri; refine ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩
  rw [show (x + y - (x + y - 2 * j)) / 2 = j by omega,
    kapRec_root (θ₀ := -(Real.pi / r)) (Or.inr rfl) hr (by omega) (by omega) hqj, inv_div,
    deltaKL_root_tl, thetaKL_root_tl hqj]

end vanish

end Lightlike.TV
