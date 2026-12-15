import Lightlike.Regge.Lorentzian.Angle

/-!
# The oriented wedge angle, null edges and slivers included

Sorkin's complex angle (arXiv:1908.10022) of an **oriented wedge** of a Minkowski plane: the region
swept counterclockwise from a nonzero vector `a` to a nonzero vector `c`. Vectors are given in null
coordinates `(u, v) = (x + t, x − t)`, so that `η(a, b) = (u_a v_b + u_b v_a) / 2` (`etaN`) and
`η(a, a) = u_a v_a` (spacelike positive). The sweep from `a` to `c` is convex when
`u_a v_c < u_c v_a`.

Gram data alone (`sorkinAngle`) do not see the two cases Sorkin treats in §6-7: the half-space
between antiparallel null edges, eq. (24), and the zero-width "sliver" between parallel null edges,
eq. (25). In both the answer depends on the ratio of the two edges and on how the wedge lies in the
plane, which is what `wedgeAngle` records.

## Main definitions

* `etaN`, `tiltCW`, `tiltCCW`: the Minkowski product in null coordinates and the first-order
  rotations of a vector.
* `FacesSpacelikeCW n`, `FacesSpacelikeCCW n`: Sorkin's facing rule (§7): the edge `n` faces the
  spacelike quadrant adjacent to it, on its clockwise resp. counterclockwise side. The same Props
  say that `n` would become spacelike if it moved into the adjacent wedge on that side (§6, after
  (24)).
* `wedgeAngle a c`: convex sweep — Sorkin's angle of the Gram data; zero-width sweep (`c = λa`,
  `λ > 0`) — the boost `log` of the ratio, signed by the facing rule; half-space (`c = −λa`) — the
  same boost minus `iπ`; reflex sweep — the half-space from `a` to `−a` plus the convex rest (§8).

## Main results

* `wedgeAngle_of_convex` (W1): on convex wedges `wedgeAngle` is Sorkin's angle of the Gram data,
  null edges included (eqs. (18), (19), (22), (23): `sorkinAngleL_null_space` …), and
  `wedgeAngle_convex_null_frame` is its null-frame form.
* `wedgeAngle_sliver_of_facesCW`, `wedgeAngle_sliver_of_facesCCW` (W25): Sorkin (25),
  `θ(n₁, n₂) = log(n₂ : n₁)` with `n₁` the edge facing the spacelike quadrant.
* `wedgeAngle_halfSpace_of_facesCCW`, `wedgeAngle_halfSpace_of_facesCW` (W24): Sorkin (24),
  `θ(a, b) = log(−a : b) − iπ` with `a` the edge that would become spacelike moving into the wedge.
* Trust check (§7, the two gluings of figure 10): `wedgeAngle_glue_sliver` (additivity when a
  sliver is sewn to a convex wedge along either of its edges) and `wedgeAngle_sliver_flip` (flipping
  the sliver flips the sign of its angle).
-/

open Real

namespace Lightlike.ReggeLor

/-- The Minkowski product in null coordinates `(u, v) = (x + t, x − t)`. -/
noncomputable def etaN (a b : ℝ × ℝ) : ℝ := (a.1 * b.2 + b.1 * a.2) / 2

/-- `η(a, a) = u v`. -/
theorem etaN_self (a : ℝ × ℝ) : etaN a a = a.1 * a.2 := by unfold etaN; ring

/-- `a` is null: one of its null coordinates vanishes. -/
def IsNullN (a : ℝ × ℝ) : Prop := a.1 * a.2 = 0

/-- The rotation of `a` by the small angle `ε` clockwise, to first order, in null coordinates
(`x ↦ x + ε t`, `t ↦ t − ε x`). -/
def tiltCW (ε : ℝ) (a : ℝ × ℝ) : ℝ × ℝ := (a.1 - ε * a.2, a.2 + ε * a.1)

/-- The rotation of `a` by the small angle `ε` counterclockwise, to first order. -/
def tiltCCW (ε : ℝ) (a : ℝ × ℝ) : ℝ × ℝ := (a.1 + ε * a.2, a.2 - ε * a.1)

/-- **Sorkin's facing rule, clockwise side** (arXiv:1908.10022, §7: "facing toward the spacelike
quadrant of the plane adjacent to N"; §6 after (24): the edge "would become spacelike if it were to
move into W"): the edge `n` faces a spacelike quadrant on its clockwise side, i.e. `n` turned
slightly clockwise is spacelike. -/
def FacesSpacelikeCW (n : ℝ × ℝ) : Prop :=
  ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → 0 < etaN (tiltCW ε n) (tiltCW ε n)

/-- **Sorkin's facing rule, counterclockwise side**: `n` turned slightly counterclockwise is
spacelike. -/
def FacesSpacelikeCCW (n : ℝ × ℝ) : Prop :=
  ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → 0 < etaN (tiltCCW ε n) (tiltCCW ε n)

/-- A nonzero null vector faces a spacelike quadrant on its clockwise side iff it is `u`-null
(`v = 0`). -/
theorem facesSpacelikeCW_iff {n : ℝ × ℝ} (hn : n ≠ 0) (hnull : IsNullN n) :
    FacesSpacelikeCW n ↔ n.2 = 0 := by
  have e : ∀ ε, etaN (tiltCW ε n) (tiltCW ε n) = ε * (n.1 ^ 2 - n.2 ^ 2) := fun ε => by
    rw [etaN_self]; simp only [tiltCW]; unfold IsNullN at hnull; linear_combination (1 - ε ^ 2) * hnull
  constructor
  · rintro ⟨ε₀, hε₀, h⟩
    by_contra hv
    have hu : n.1 = 0 := by
      rcases mul_eq_zero.1 hnull with h' | h'
      · exact h'
      · exact absurd h' hv
    have := h (ε₀ / 2) (by positivity) (by linarith)
    rw [e, hu] at this
    nlinarith [sq_nonneg n.2]
  · intro hv
    have hu : n.1 ≠ 0 := fun hu => hn (Prod.ext hu hv)
    refine ⟨1, one_pos, fun ε hε _ => ?_⟩
    rw [e, hv]
    have := sq_pos_of_ne_zero hu
    nlinarith

/-- A nonzero null vector faces a spacelike quadrant on its counterclockwise side iff it is
`v`-null (`u = 0`). -/
theorem facesSpacelikeCCW_iff {n : ℝ × ℝ} (hn : n ≠ 0) (hnull : IsNullN n) :
    FacesSpacelikeCCW n ↔ n.1 = 0 := by
  have e : ∀ ε, etaN (tiltCCW ε n) (tiltCCW ε n) = ε * (n.2 ^ 2 - n.1 ^ 2) := fun ε => by
    rw [etaN_self]; simp only [tiltCCW]; unfold IsNullN at hnull; linear_combination (1 - ε ^ 2) * hnull
  constructor
  · rintro ⟨ε₀, hε₀, h⟩
    by_contra hu
    have hv : n.2 = 0 := by
      rcases mul_eq_zero.1 hnull with h' | h'
      · exact absurd h' hu
      · exact h'
    have := h (ε₀ / 2) (by positivity) (by linarith)
    rw [e, hv] at this
    nlinarith [sq_nonneg n.1]
  · intro hu
    have hv : n.2 ≠ 0 := fun hv => hn (Prod.ext hu hv)
    refine ⟨1, one_pos, fun ε hε _ => ?_⟩
    rw [e, hu]
    have := sq_pos_of_ne_zero hv
    nlinarith

/-- **Sorkin's angle of the oriented wedge** swept counterclockwise from `a` to `c` (nonzero
vectors in null coordinates):
* convex (`u_a v_c < u_c v_a`): `sorkinAngle` of the Gram data;
* zero width (`c` a positive multiple of `a`): the difference of the rapidities `nrap`, which is
  `± log` of the ratio for a null sliver and `0` otherwise;
* half-space (`c` a negative multiple of `a`): the same minus `iπ`;
* reflex: the half-space from `a` to `−a` plus the convex wedge from `−a` to `c`. -/
noncomputable def wedgeAngle (a c : ℝ × ℝ) : ℂ :=
  if a.1 * c.2 < c.1 * a.2 then sorkinAngle (etaN a a) (etaN c c) (etaN a c)
  else if a.1 * c.2 = c.1 * a.2 then
    if 0 < a.1 * c.1 + a.2 * c.2 then ((nrap c.1 c.2 - nrap a.1 a.2 : ℝ) : ℂ)
    else ((nrap c.1 c.2 - nrap a.1 a.2 : ℝ) : ℂ) - π * Complex.I
  else sorkinAngle (etaN a a) (etaN c c) (-etaN a c) - π * Complex.I

/-- **(W1)** On a convex wedge, `wedgeAngle` is Sorkin's angle of the Gram data. -/
theorem wedgeAngle_of_convex {a c : ℝ × ℝ} (h : a.1 * c.2 < c.1 * a.2) :
    wedgeAngle a c = sorkinAngle (etaN a a) (etaN c c) (etaN a c) := by
  rw [wedgeAngle, if_pos h]

/-- The null-frame form of a convex wedge angle: the difference of the rapidities minus `iπ/2` per
light ray crossed, a null edge counting `½` (`sorkinAngle_null'`). -/
theorem wedgeAngle_convex_null_frame {a c : ℝ × ℝ} (h : a.1 * c.2 < c.1 * a.2) :
    wedgeAngle a c = ((nrap c.1 c.2 - nrap a.1 a.2 : ℝ) : ℂ) -
      ((π / 2 * (halfFlip a.1 c.1 + halfFlip a.2 c.2) : ℝ) : ℂ) * Complex.I := by
  rw [wedgeAngle_of_convex h, etaN_self, etaN_self, show etaN a c = (a.1 * c.2 + c.1 * a.2) / 2 from rfl]
  exact sorkinAngle_null' h

/-- The rapidity `nrap` of a positive multiple: `+ log λ` for a `u`-null vector, `− log λ` for a
`v`-null vector, unchanged otherwise. -/
theorem nrap_smul {u v l : ℝ} (hl : 0 < l) (h : u ≠ 0 ∨ v ≠ 0) :
    nrap (l * u) (l * v) = nrap u v +
      (if v = 0 then Real.log l else if u = 0 then -Real.log l else 0) := by
  have hl' := hl.ne'
  unfold nrap
  by_cases hv : v = 0
  · have hu : u ≠ 0 := by tauto
    simp only [hv, mul_zero, ↓reduceIte, abs_mul, abs_of_pos hl,
      Real.log_mul hl' (abs_ne_zero.2 hu)]
    ring
  · by_cases hu : u = 0
    · simp only [hu, hv, mul_zero, ↓reduceIte, mul_eq_zero, hl', false_or, abs_mul, abs_of_pos hl,
        Real.log_mul hl' (abs_ne_zero.2 hv)]
      ring
    · simp only [hu, hv, mul_eq_zero, hl', false_or, ↓reduceIte, abs_mul, abs_of_pos hl,
        Real.log_mul hl' (abs_ne_zero.2 hu), Real.log_mul hl' (abs_ne_zero.2 hv)]
      ring

/-- The angle of a zero-width wedge from `a` to `l • a`, `l > 0`: `+ log l` if `a` is `u`-null,
`− log l` if `a` is `v`-null, `0` if `a` is not null. -/
theorem wedgeAngle_smul_pos {a : ℝ × ℝ} (ha : a ≠ 0) {l : ℝ} (hl : 0 < l) :
    wedgeAngle a (l • a) =
      (((if a.2 = 0 then Real.log l else if a.1 = 0 then -Real.log l else 0) : ℝ) : ℂ) := by
  have hne : a.1 ≠ 0 ∨ a.2 ≠ 0 := by
    by_contra h; push_neg at h; exact ha (Prod.ext h.1 h.2)
  have hsq : 0 < a.1 ^ 2 + a.2 ^ 2 := by
    rcases hne with h | h
    · have := sq_pos_of_ne_zero h; positivity
    · have := sq_pos_of_ne_zero h; positivity
  simp only [wedgeAngle, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [if_neg (by nlinarith), if_pos (by ring), if_pos (by nlinarith), nrap_smul hl hne]
  push_cast
  ring

/-- The angle of a half-space wedge from `a` to `−l • a`, `l > 0`: `± log l − iπ` for a null `a`
(as in `wedgeAngle_smul_pos`), `−iπ` for a non-null `a`. -/
theorem wedgeAngle_smul_neg {a : ℝ × ℝ} (ha : a ≠ 0) {l : ℝ} (hl : 0 < l) :
    wedgeAngle a (-l • a) =
      (((if a.2 = 0 then Real.log l else if a.1 = 0 then -Real.log l else 0) : ℝ) : ℂ) -
        π * Complex.I := by
  have hne : a.1 ≠ 0 ∨ a.2 ≠ 0 := by
    by_contra h; push_neg at h; exact ha (Prod.ext h.1 h.2)
  have hsq : 0 < a.1 ^ 2 + a.2 ^ 2 := by
    rcases hne with h | h
    · have := sq_pos_of_ne_zero h; positivity
    · have := sq_pos_of_ne_zero h; positivity
  have hn : ∀ x y : ℝ, nrap (-l * x) (-l * y) = nrap (l * x) (l * y) := fun x y => by
    simp only [nrap, neg_mul, neg_eq_zero, mul_eq_zero, abs_neg]
  simp only [wedgeAngle, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [if_neg (by nlinarith), if_pos (by ring), if_neg (by nlinarith), hn, nrap_smul hl hne]
  push_cast
  ring

/-- **(W25) Sorkin (25), the sliver** (arXiv:1908.10022, §7): for a null sliver with edges `n₁`,
`n₂ = λ n₁`, `θ(n₁, n₂) = log(n₂ : n₁)` when the `n₁` edge faces the spacelike quadrant adjacent
to the sliver. Here the sliver is swept from `n` to `λ n`; `n` faces its clockwise side, and the
rule makes `n₁ = n`. -/
theorem wedgeAngle_sliver_of_facesCW {n : ℝ × ℝ} (hn : n ≠ 0) (hnull : IsNullN n) {l : ℝ}
    (hl : 0 < l) (hface : FacesSpacelikeCW n) :
    wedgeAngle n (l • n) = (Real.log l : ℂ) := by
  rw [wedgeAngle_smul_pos hn hl, if_pos ((facesSpacelikeCW_iff hn hnull).1 hface)]

/-- **(W25) Sorkin (25), the sliver, other side**: if instead the edge `λ n` faces the spacelike
quadrant (on the counterclockwise side of the sliver), `n₁ = λ n`, `n₂ = n` and
`θ = log(n : λ n) = log(1/λ)`. -/
theorem wedgeAngle_sliver_of_facesCCW {n : ℝ × ℝ} (hn : n ≠ 0) (hnull : IsNullN n) {l : ℝ}
    (hl : 0 < l) (hface : FacesSpacelikeCCW (l • n)) :
    wedgeAngle n (l • n) = (Real.log (1 / l) : ℂ) := by
  have hln : l • n ≠ 0 := smul_ne_zero hl.ne' hn
  have hlnull : IsNullN (l • n) := by
    unfold IsNullN at hnull ⊢; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination l ^ 2 * hnull
  have hu := (facesSpacelikeCCW_iff hln hlnull).1 hface
  simp only [Prod.smul_fst, smul_eq_mul, mul_eq_zero, hl.ne', false_or] at hu
  have hv : n.2 ≠ 0 := fun hv => hn (Prod.ext hu hv)
  rw [wedgeAngle_smul_pos hn hl, if_neg hv, if_pos hu, one_div, Real.log_inv]

/-- **(W24) Sorkin (24), the half-space** (arXiv:1908.10022, §6): for antiparallel null edges `a`,
`b` of a half-space wedge `W`, `θ(a, b) = log(−a : b) − iπ`, where `a` is the edge that "would
become spacelike if it were to move into `W`". Here `W` is swept from `n` to `−λ n`; `n` moves into
`W` counterclockwise, and the rule makes `a = n`, `b = −λ n`, `−a : b = 1/λ`. -/
theorem wedgeAngle_halfSpace_of_facesCCW {n : ℝ × ℝ} (hn : n ≠ 0) (hnull : IsNullN n) {l : ℝ}
    (hl : 0 < l) (hface : FacesSpacelikeCCW n) :
    wedgeAngle n (-l • n) = (Real.log (1 / l) : ℂ) - π * Complex.I := by
  have hu := (facesSpacelikeCCW_iff hn hnull).1 hface
  have hv : n.2 ≠ 0 := fun hv => hn (Prod.ext hu hv)
  rw [wedgeAngle_smul_neg hn hl, if_neg hv, if_pos hu, one_div, Real.log_inv]

/-- **(W24) Sorkin (24), the half-space, other edge**: if instead the edge `−λ n` would become
spacelike moving into `W` (clockwise), Sorkin's `a` is `−λ n`, `b = n`, and
`θ = log(λ n : n) − iπ = log λ − iπ`. -/
theorem wedgeAngle_halfSpace_of_facesCW {n : ℝ × ℝ} (hn : n ≠ 0) (hnull : IsNullN n) {l : ℝ}
    (hl : 0 < l) (hface : FacesSpacelikeCW (-l • n)) :
    wedgeAngle n (-l • n) = (Real.log l : ℂ) - π * Complex.I := by
  have hln : -l • n ≠ 0 := smul_ne_zero (neg_ne_zero.2 hl.ne') hn
  have hlnull : IsNullN (-l • n) := by
    unfold IsNullN at hnull ⊢; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination l ^ 2 * hnull
  have hv := (facesSpacelikeCW_iff hln hlnull).1 hface
  simp only [Prod.smul_snd, smul_eq_mul, mul_eq_zero, neg_eq_zero, hl.ne', false_or] at hv
  rw [wedgeAngle_smul_neg hn hl, if_pos hv]

/-- **Trust check, §7 (figure 10): sewing a sliver to a wedge.** Let the convex wedge `W` be swept
from `a` to `n` and let the sliver from `n` to `λ n` be sewn on along `n`. Then the angles add:
`θ(a, λn) = θ(a, n) + θ(n, λn)`. Sewing the sliver on along its other edge is the same statement
for `λ n` and `1/λ`; with `wedgeAngle_sliver_flip`, the two gluings give opposite signs to the
sliver, as in Sorkin's discussion of (25). -/
theorem wedgeAngle_glue_sliver {a n : ℝ × ℝ} (hn : n ≠ 0) (h : a.1 * n.2 < n.1 * a.2) {l : ℝ}
    (hl : 0 < l) : wedgeAngle a (l • n) = wedgeAngle a n + wedgeAngle n (l • n) := by
  have hne : n.1 ≠ 0 ∨ n.2 ≠ 0 := by
    by_contra h'; push_neg at h'; exact hn (Prod.ext h'.1 h'.2)
  have h' : a.1 * (l • n).2 < (l • n).1 * a.2 := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; nlinarith
  have hf : ∀ x y : ℝ, halfFlip x (l * y) = halfFlip x y := fun x y => by
    rw [← halfFlip_mul_pos one_pos hl x y, one_mul]
  rw [wedgeAngle_convex_null_frame h', wedgeAngle_convex_null_frame h]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hf]
  rw [wedgeAngle_smul_pos hn hl, nrap_smul hl hne]
  push_cast
  ring

/-- **Trust check, §7: flipping a sliver flips the sign of its angle**: the sliver swept from
`λ n` back to `n` has the opposite angle. -/
theorem wedgeAngle_sliver_flip {n : ℝ × ℝ} (hn : n ≠ 0) {l : ℝ} (hl : 0 < l) :
    wedgeAngle (l • n) n = -wedgeAngle n (l • n) := by
  have hln : l • n ≠ 0 := smul_ne_zero hl.ne' hn
  have h := wedgeAngle_smul_pos hln (inv_pos.2 hl)
  rw [smul_smul, inv_mul_cancel₀ hl.ne', one_smul] at h
  rw [h, wedgeAngle_smul_pos hn hl]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_eq_zero, hl.ne', false_or,
    Real.log_inv]
  split_ifs <;> push_cast <;> ring

end Lightlike.ReggeLor
