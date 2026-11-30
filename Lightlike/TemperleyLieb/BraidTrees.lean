import Mathlib
import Lightlike.TemperleyLieb.Naturality
import Lightlike.TemperleyLieb.Pentagon

/-!
# The braiding on the tree bases

The bundle crossing of the third block over the first two acts on the two tree bases of the three-block space
(`UL`, `UR`) through the twist eigenvalue of a vertex, `twistEig` (`twist_Vop'`, shifted: `twist_Vop_sh`, with
`sh_bundleX`):

* `braid_UL`: on `U_L(x, y, c; e, d)` it is `λ(x + y - 2e, c; d)` times `U_R(c, x, y; e, d)` (naturality through the
  vertex of the crossed block, then the twist of the second vertex);
* `braid_UR`: on `U_R(x, y, c; f, g)` it is `λ(y, c; f)` times the expansion `Σ F(x, c, y; h, l; f, g) λ(x, c; h)
  U_L(c, x, y; h, l)` (the split bundle, the shifted twist, the expansion of `U_R(x, c, y)`, the twist of the first
  vertex).

Comparing the coefficients of the two with the dual tree vectors (`ULd_mul_sum`) gives **the hexagon identity of the
recoupling coefficients** (`hexagon_Fc`):
`Σ_{e,d} F(x,y,c; e,d; f,g) λ(x+y-2e, c; d) F(c,x,y; h,l; e,d) = λ(y, c; f) λ(x, c; h) F(x,c,y; h,l; f,g)` at generic
`q = a²`.
-/

namespace Lightlike.TemperleyLieb

variable {k : Type*} [Field k]

theorem sh_crossA (a : kˣ) (s j : ℕ) : sh s (crossA a j) = crossA a (j + s) := by
  unfold crossA cross eA
  rw [sh_add, sh_smul, sh_smul, sh_one, sh_modelE]

theorem sh_strandT (a : kˣ) (s t : ℕ) :
    ∀ n, sh s (strandT (a : k) (eA a) t n) = strandT (a : k) (eA a) (t + s) n
  | 0 => by simp [strandT, sh_one]
  | n + 1 => by
    simp only [strandT]
    rw [sh_mul, sh_strandT a s t n, sh_crossA, show t + n + s = t + s + n by ring]

theorem sh_bundleX (a : kˣ) (s m : ℕ) :
    ∀ n, sh s (bundleX (a : k) (eA a) 0 m n) = bundleX (a : k) (eA a) s m n
  | 0 => by simp [bundleX, sh_one]
  | n + 1 => by
    simp only [bundleX]
    rw [sh_mul, sh_bundleX a s m n, sh_strandT, zero_add, add_comm n s]

/-- **The twist eigenvalue** of the vertex `V(m, b; i)` (for `i ≤ b`, `i ≤ m`):
`(-a^{-(m+2)})^i (a^{m-i} a^{-i})^{b-i} = (-1)^i a^{(c(c+2) - m(m+2) - b(b+2))/2}`, `c = m + b - 2i`. -/
noncomputable def twistEig (a : kˣ) (m b i : ℕ) : k :=
  (-((a : k)⁻¹ ^ (m + 2))) ^ i * ((a : k) ^ (m - i) * (a : k)⁻¹ ^ i) ^ (b - i)

theorem twist_Vop' (a : kˣ) {m b i : ℕ} (him : i ≤ m) (hib : i ≤ b) {N : ℕ} (hd : ∀ j, j < N → chebD (loopVal (a ^ 2)) j ≠ 0) (hN : m + b + 2 ≤ N) :
    bundleX (a : k) (eA a) 0 m b * Vop (a ^ 2) m b i = twistEig a m b i • Vop (a ^ 2) b m i := by
  obtain ⟨n, rfl⟩ : ∃ n, b = i + n := ⟨b - i, by omega⟩
  rw [twist_Vop a him hd n (by omega), twistEig, show i + n - i = n by omega]

/-- The shifted twist. -/
theorem twist_Vop_sh (a : kˣ) (s : ℕ) {m b i : ℕ} (him : i ≤ m) (hib : i ≤ b)
    {N : ℕ} (hd : ∀ j, j < N → chebD (loopVal (a ^ 2)) j ≠ 0) (hN : m + b + 2 ≤ N) :
    bundleX (a : k) (eA a) s m b * sh s (Vop (a ^ 2) m b i) = twistEig a m b i • sh s (Vop (a ^ 2) b m i) := by
  rw [← sh_bundleX, ← sh_mul, twist_Vop' a him hib hd hN, sh_smul]

/-- **The braiding of the third block over the first two, on the first tree basis**:
`X(0; x + y, c) U_L(x, y, c; e, d) = λ(x + y - 2e, c; d) U_R(c, x, y; e, d)`. -/
theorem braid_UL (a : kˣ) {N : ℕ} (hd : ∀ j, j < N → chebD (loopVal (a ^ 2)) j ≠ 0) {x y c e d : ℕ} (hN : x + y + c + 2 ≤ N) (hex : e ≤ x)
    (hey : e ≤ y) (hdX : d ≤ x + y - 2 * e) (hdc : d ≤ c) :
    bundleX (a : k) (eA a) 0 (x + y) c * UL (a ^ 2) x y c e d =
      twistEig a (x + y - 2 * e) c d • UR (a ^ 2) c x y e d := by
  unfold UL UR
  rw [← mul_assoc, bundleX_Vop_crossed a hex hey, mul_assoc, twist_Vop' a hdX hdc hd (by omega), mul_smul_comm]

/-- **The same on the second tree basis**: `X(0; x + y, c) U_R(x, y, c; f, g) = λ(y, c; f) Σ_{h,l} F(x, c, y; h, l; f, g)
λ(x, c; h) U_L(c, x, y; h, l)`. -/
theorem braid_UR [CharZero k] (a : kˣ) {N : ℕ} (hd : ∀ j, j < N → chebD (loopVal (a ^ 2)) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ N → (((a ^ 2 : kˣ) : k)) ^ (2 * j) ≠ 1) {x y c f g : ℕ} (hN : x + y + c + 2 ≤ N) (hxc : 1 ≤ x + c)
    (hfy : f ≤ y) (hfc : f ≤ c) (hgx : g ≤ x) (hgY : g ≤ y + c - 2 * f) :
    bundleX (a : k) (eA a) 0 (x + y) c * UR (a ^ 2) x y c f g =
      twistEig a y c f • ∑ h ∈ Finset.range (x + 1), ∑ l ∈ Finset.range (y + 1),
        (Fc (a ^ 2) x c y h l f g * twistEig a x c h) • UL (a ^ 2) c x y h l := by
  have hδ : loopVal (a ^ 2) ≠ 0 := by simpa [chebD] using hd 1 (by omega)
  unfold UR
  rw [bundleX_split, mul_assoc, ← mul_assoc (bundleX _ _ x y c), twist_Vop_sh a x hfy hfc hd (by omega), smul_mul_assoc,
    mul_smul_comm]
  congr 1
  have hUR : sh x (Vop (a ^ 2) c y f) * Vop (a ^ 2) x (y + c - 2 * f) g = UR (a ^ 2) x c y f g := by
    unfold UR; rw [show c + y - 2 * f = y + c - 2 * f by ring]
  rw [hUR, expansion_range (a ^ 2) hδ x c y f g hxc (fun j hj => hd j (by omega)) (fun j h1 h2 => hq2 j h1 (by omega))
    hfc hfy hgx
    (by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [mul_smul_comm, mul_smul]
  by_cases h0 : Fc (a ^ 2) x c y h l f g = 0
  · simp [h0]
  obtain ⟨hh', hl'⟩ := Fc_guard h0
  simp only [le_min_iff] at hh' hl'
  congr 1
  unfold UL
  rw [← mul_assoc, twist_Vop' a hh'.1 hh'.2 hd (by omega), smul_mul_assoc, show x + c - 2 * h = c + x - 2 * h by ring]

/-- **Extracting a coefficient in the first tree basis** with the dual tree vector. -/
theorem ULd_mul_sum [CharZero k] (q : kˣ) {a b c : ℕ} (hd : ∀ j, j ≤ a + b + c → chebD (loopVal q) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ a + b + c + 1 → (q : k) ^ (2 * j) ≠ 1) {h0 l0 N M : ℕ} (hh0 : h0 ≤ min a b)
    (hl0 : l0 ≤ min (a + b - 2 * h0) c) (hN : h0 < N) (hM : l0 < M) (C : ℕ → ℕ → k)
    (hC : ∀ h l, C h l ≠ 0 → h ≤ min a b ∧ l ≤ min (a + b - 2 * h) c) :
    ULd q a b c h0 l0 * ∑ h ∈ Finset.range N, ∑ l ∈ Finset.range M, C h l • UL q a b c h l =
      C h0 l0 • ((kapRec q a b h0 * kapRec q (a + b - 2 * h0) c l0) •
        jwAt q 0 (a + b - 2 * h0 + c - 2 * l0)) := by
  simp only [le_min_iff] at hh0 hl0
  rw [Finset.mul_sum, Finset.sum_eq_single h0, Finset.mul_sum, Finset.sum_eq_single l0]
  · rw [mul_smul_comm, ULd_mul_UL q a b c hd hq2 hh0.1 hh0.2 hh0.1 hh0.2 hl0.1 hl0.2 hl0.1 hl0.2, if_pos ⟨rfl, rfl⟩]
  · intro l _ hl
    rw [mul_smul_comm]
    by_cases h0' : C h0 l = 0
    · rw [h0', zero_smul]
    obtain ⟨-, hl'⟩ := hC h0 l h0'
    simp only [le_min_iff] at hl'
    rw [ULd_mul_UL q a b c hd hq2 hh0.1 hh0.2 hh0.1 hh0.2 hl0.1 hl0.2 hl'.1 hl'.2, if_neg (fun h => hl h.2.symm),
      smul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr hM) h
  · intro h _ hh
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [mul_smul_comm]
    by_cases h0' : C h l = 0
    · rw [h0', zero_smul]
    obtain ⟨hh', hl'⟩ := hC h l h0'
    simp only [le_min_iff] at hh' hl'
    rw [ULd_mul_UL q a b c hd hq2 hh0.1 hh0.2 hh'.1 hh'.2 hl0.1 hl0.2 hl'.1 hl'.2, if_neg (fun h' => hh h'.1.symm),
      smul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr hN) h

/-- **The hexagon identity of the recoupling coefficients** (generic `q = a²`):
`Σ_{e,d} F(x,y,c; e,d; f,g) λ(x+y-2e, c; d) F(c,x,y; h,l; e,d) = λ(y, c; f) λ(x, c; h) F(x,c,y; h,l; f,g)`. -/
theorem hexagon_Fc [CharZero k] (a : kˣ) {N : ℕ} (hd : ∀ j, j < N → chebD (loopVal (a ^ 2)) j ≠ 0)
    (hq2 : ∀ j, 1 ≤ j → j ≤ N → (((a ^ 2 : kˣ) : k)) ^ (2 * j) ≠ 1) {x y c f g h l : ℕ} (hN : x + y + c + 2 ≤ N) (hxy : 1 ≤ x + y) (hxc : 1 ≤ x + c)
    (hfy : f ≤ y) (hfc : f ≤ c) (hgx : g ≤ x) (hgY : g ≤ y + c - 2 * f)
    (hhc : h ≤ c) (hhx : h ≤ x) (hlZ : l ≤ c + x - 2 * h) (hly : l ≤ y) :
    ∑ e ∈ Finset.range (x + 1), ∑ d ∈ Finset.range (c + 1),
        Fc (a ^ 2) x y c e d f g * twistEig a (x + y - 2 * e) c d * Fc (a ^ 2) c x y h l e d =
      twistEig a y c f * twistEig a x c h * Fc (a ^ 2) x c y h l f g := by
  have hδ : loopVal (a ^ 2) ≠ 0 := by simpa [chebD] using hd 1 (by omega)
  set q := a ^ 2
  have hd' : ∀ j, j ≤ c + x + y → chebD (loopVal q) j ≠ 0 := fun j hj => hd j (by omega)
  have hq2' : ∀ j, 1 ≤ j → j ≤ c + x + y + 1 → (q : k) ^ (2 * j) ≠ 1 := fun j h1 h2 => hq2 j h1 (by omega)
  -- the braiding on `U_R(x, y, c; f, g)`, computed through the first basis
  have hA : bundleX (a : k) (eA a) 0 (x + y) c * UR q x y c f g =
      ∑ e ∈ Finset.range (x + 1), ∑ d ∈ Finset.range (c + 1),
        (Fc q x y c e d f g * twistEig a (x + y - 2 * e) c d) • UR q c x y e d := by
    rw [expansion_range q hδ x y c f g hxy (fun j hj => hd j (by omega)) (fun j h1 h2 => hq2 j h1 (by omega)) hfy hfc
      hgx hgY, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h0 : Fc q x y c e d f g = 0
    · simp [h0]
    obtain ⟨he, hdd⟩ := Fc_guard h0
    simp only [le_min_iff] at he hdd
    rw [mul_smul_comm, braid_UL a hd hN he.1 he.2 hdd.1 hdd.2, smul_smul]
  -- each `U_R(c, x, y; e, d)` in the first basis
  have hA' : bundleX (a : k) (eA a) 0 (x + y) c * UR q x y c f g =
      ∑ e ∈ Finset.range (x + 1), ∑ d ∈ Finset.range (c + 1), ∑ h' ∈ Finset.range (c + 1),
        ∑ l' ∈ Finset.range (y + 1),
          (Fc q x y c e d f g * twistEig a (x + y - 2 * e) c d * Fc q c x y h' l' e d) • UL q c x y h' l' := by
    rw [hA]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => ?_
    by_cases h0 : Fc q x y c e d f g = 0
    · simp [h0]
    obtain ⟨he, hdd⟩ := Fc_guard h0
    simp only [le_min_iff] at he hdd
    rw [expansion_range q hδ c x y e d (by omega) (fun j hj => hd j (by omega)) (fun j h1 h2 => hq2 j h1 (by omega))
      he.1 he.2 hdd.2
      (by omega), Finset.smul_sum]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [smul_smul]
  have hB := braid_UR a hd hq2 hN hxc hfy hfc hgx hgY
  have heq := congrArg (fun T => ULd q c x y h l * T) (hA'.symm.trans hB)
  have hh0 : h ≤ min c x := le_min hhc hhx
  have hl0 : l ≤ min (c + x - 2 * h) y := le_min hlZ hly
  rw [Finset.mul_sum] at heq
  have hL : ∀ e ∈ Finset.range (x + 1), ULd q c x y h l * ∑ d ∈ Finset.range (c + 1), ∑ h' ∈ Finset.range (c + 1),
      ∑ l' ∈ Finset.range (y + 1),
        (Fc q x y c e d f g * twistEig a (x + y - 2 * e) c d * Fc q c x y h' l' e d) • UL q c x y h' l' =
      ∑ d ∈ Finset.range (c + 1), (Fc q x y c e d f g * twistEig a (x + y - 2 * e) c d * Fc q c x y h l e d) •
        ((kapRec q c x h * kapRec q (c + x - 2 * h) y l) • jwAt q 0 (c + x - 2 * h + y - 2 * l)) := by
    intro e _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    refine ULd_mul_sum q hd' hq2' hh0 hl0 (Nat.lt_succ_of_le hhc) (Nat.lt_succ_of_le hly) _ fun h' l' hne => ?_
    have : Fc q c x y h' l' e d ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
    exact Fc_guard this
  rw [Finset.sum_congr rfl hL, mul_smul_comm,
    ULd_mul_sum q hd' hq2' hh0 hl0 (Nat.lt_succ_of_le hhx) (Nat.lt_succ_of_le hly) _ fun h' l' hne => by
      have : Fc q x c y h' l' f g ≠ 0 := fun h0 => hne (by rw [h0, zero_mul])
      obtain ⟨g1, g2⟩ := Fc_guard this
      exact ⟨by rwa [min_comm], by rwa [show c + x - 2 * h' = x + c - 2 * h' by ring]⟩] at heq
  simp only [← Finset.sum_smul, smul_smul] at heq
  have hK : kapRec q c x h * kapRec q (c + x - 2 * h) y l ≠ 0 :=
    mul_ne_zero (kapRec_ne q h c x hhc hhx fun j h1 h2 => hq2 j h1 (by omega))
      (kapRec_ne q l (c + x - 2 * h) y hlZ hly fun j h1 h2 => hq2 j h1 (by omega))
  have hJ := jwAt_ne_zero (k := k) q (c + x - 2 * h + y - 2 * l)
  have h3 := (sub_smul _ _ (jwAt q 0 (c + x - 2 * h + y - 2 * l) : Module.End k (ModelSpace k))).trans
    (sub_eq_zero.mpr heq)
  have := sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right hJ)
  have h4 : (∑ e ∈ Finset.range (x + 1), ∑ d ∈ Finset.range (c + 1),
        Fc q x y c e d f g * twistEig a (x + y - 2 * e) c d * Fc q c x y h l e d) *
        (kapRec q c x h * kapRec q (c + x - 2 * h) y l) =
      (twistEig a y c f * twistEig a x c h * Fc q x c y h l f g) * (kapRec q c x h * kapRec q (c + x - 2 * h) y l) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.sum_mul]
    rw [this]
    ring
  exact mul_right_cancel₀ hK h4

end Lightlike.TemperleyLieb
