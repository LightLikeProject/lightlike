import Lightlike.TuraevViro.CraneYetterThreeModel

/-!
# The Crane–Yetter vertex at `r = 3` under a local edge move

On a 4-simplex in its sorted frame, a colouring by `{0, 1}` with the theta parities of its five tetrahedra is fixed by
its six bits through the vertex `0` (`simpBits`, the tables `vtx3Sg`, `vtx3E`). The edge move of a local edge
`ε = {a, b}` adds `1` (mod 2) to the three triangles through `ε`. In powers of `i` the vertex phase `vph3` changes by a
sum over the three tetrahedra through `ε` of a term `kK ι p d` that reads only the tetrahedron: its induced orientation
`ι` (`kIb`), the positions `p` of `ε` among its sorted vertices (`lpos`) and the colours `d` of its four faces in its
sorted order (`ldat`) (`vph3_gauge`, checked by kernel `decide` on the `2 · 10 · 64` cases). The two terms of the two
orientations and the change of the tetrahedron phase `tph3` add up to `2` (`kK_pair`).
-/

open Finset

namespace Lightlike.TV

/-- The phase of the vertex at `r = 3` in powers of `i`: `vtx3Sg n · (q^{1/2})^{±vtx3E n} = i^{vph3 o n}`. -/
def vph3 (o : ℤ) (n : ℕ) : ZMod 4 :=
  ((((if vtx3Sg n = 1 then 0 else 6) + (if o = 1 then 1 else -1) * vtx3E n) / 3 : ℤ) : ZMod 4)

/-- The phase of the tetrahedron factor at `r = 3` in powers of `i`, from the colours `d` of its faces in sorted
order, its own colour being `d₀ + d₂` (mod 2). -/
def tph3 (d : ℕ) : ZMod 4 :=
  let f0 := d % 2; let f1 := d / 2 % 2; let f2 := d / 4 % 2; let f3 := d / 8 % 2; let c := (f0 + f2) % 2
  if (-1 : ℤ) ^ c * theta3Z c f0 f2 * theta3Z c f1 f3 = 1 then 0 else 2

/-- The table of the tetrahedron terms, at the index `ib + 2 (p + 16 d)`. -/
def kTab3 : List ℕ := [0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 2, 2, 3, 1, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 3, 3, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 3, 0, 0, 0, 0, 3, 1, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 1, 1, 3, 3, 0, 0, 0, 0, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The tetrahedron term: induced orientation `ib` (`0` for `+1`, `1` for `-1`), edge positions `p`, face colours `d`. -/
def kK (ib p d : ℕ) : ZMod 4 := (kTab3.getD (ib + 2 * (p + 16 * d)) 0 : ℕ)

/-- The induced orientation index of the tetrahedron opposite the local vertex `m`: `0` iff `o (-1)^m = 1`. -/
def kIb (o : ℤ) (m : Fin 5) : ℕ := if o * (-1) ^ (m : ℕ) = 1 then 0 else 1

/-- The local edges of a 4-simplex, in lexicographic order. -/
def lpair : Fin 10 → Finset (Fin 5)
  | 0 => {0, 1}
  | 1 => {0, 2}
  | 2 => {0, 3}
  | 3 => {0, 4}
  | 4 => {1, 2}
  | 5 => {1, 3}
  | 6 => {1, 4}
  | 7 => {2, 3}
  | 8 => {2, 4}
  | 9 => {3, 4}

/-- The change (`0` or `1`) of the bit `k` (`simpBits` order) under the move of the local edge `e`. -/
def lflip (e : Fin 10) (k : Fin 6) : ℕ :=
  match e, k with
  | 0, 0 => 1
  | 0, 1 => 1
  | 0, 2 => 1
  | 0, 3 => 0
  | 0, 4 => 0
  | 0, 5 => 0
  | 1, 0 => 1
  | 1, 1 => 0
  | 1, 2 => 0
  | 1, 3 => 1
  | 1, 4 => 1
  | 1, 5 => 0
  | 2, 0 => 0
  | 2, 1 => 1
  | 2, 2 => 0
  | 2, 3 => 1
  | 2, 4 => 0
  | 2, 5 => 1
  | 3, 0 => 0
  | 3, 1 => 0
  | 3, 2 => 1
  | 3, 3 => 0
  | 3, 4 => 1
  | 3, 5 => 1
  | 4, 0 => 1
  | 4, 1 => 0
  | 4, 2 => 0
  | 4, 3 => 0
  | 4, 4 => 0
  | 4, 5 => 0
  | 5, 0 => 0
  | 5, 1 => 1
  | 5, 2 => 0
  | 5, 3 => 0
  | 5, 4 => 0
  | 5, 5 => 0
  | 6, 0 => 0
  | 6, 1 => 0
  | 6, 2 => 1
  | 6, 3 => 0
  | 6, 4 => 0
  | 6, 5 => 0
  | 7, 0 => 0
  | 7, 1 => 0
  | 7, 2 => 0
  | 7, 3 => 1
  | 7, 4 => 0
  | 7, 5 => 0
  | 8, 0 => 0
  | 8, 1 => 0
  | 8, 2 => 0
  | 8, 3 => 0
  | 8, 4 => 1
  | 8, 5 => 0
  | 9, 0 => 0
  | 9, 1 => 0
  | 9, 2 => 0
  | 9, 3 => 0
  | 9, 4 => 0
  | 9, 5 => 1

/-- The positions of the local edge `e` among the sorted vertices of the tetrahedron opposite `m`, as a bit mask. -/
def lpos (e : Fin 10) (m : Fin 5) : ℕ :=
  match e, m with
  | 0, 0 => 1
  | 0, 1 => 1
  | 0, 2 => 3
  | 0, 3 => 3
  | 0, 4 => 3
  | 1, 0 => 2
  | 1, 1 => 3
  | 1, 2 => 1
  | 1, 3 => 5
  | 1, 4 => 5
  | 2, 0 => 4
  | 2, 1 => 5
  | 2, 2 => 5
  | 2, 3 => 1
  | 2, 4 => 9
  | 3, 0 => 8
  | 3, 1 => 9
  | 3, 2 => 9
  | 3, 3 => 9
  | 3, 4 => 1
  | 4, 0 => 3
  | 4, 1 => 2
  | 4, 2 => 2
  | 4, 3 => 6
  | 4, 4 => 6
  | 5, 0 => 5
  | 5, 1 => 4
  | 5, 2 => 6
  | 5, 3 => 2
  | 5, 4 => 10
  | 6, 0 => 9
  | 6, 1 => 8
  | 6, 2 => 10
  | 6, 3 => 10
  | 6, 4 => 2
  | 7, 0 => 6
  | 7, 1 => 6
  | 7, 2 => 4
  | 7, 3 => 4
  | 7, 4 => 12
  | 8, 0 => 10
  | 8, 1 => 10
  | 8, 2 => 8
  | 8, 3 => 12
  | 8, 4 => 4
  | 9, 0 => 12
  | 9, 1 => 12
  | 9, 2 => 12
  | 9, 3 => 8
  | 9, 4 => 8

/-- The colours of the faces of the tetrahedron opposite `m`, in its sorted order, as a bit mask, from the six bits. -/
def ldat (m : Fin 5) (x0 x1 x2 x3 x4 x5 : ℕ) : ℕ :=
  match m with
  | 0 => 1 * ((x3 + x4 + x5) % 2) + 2 * ((x1 + x2 + x5) % 2) + 4 * ((x0 + x2 + x4) % 2) + 8 * ((x0 + x1 + x3) % 2)
  | 1 => 1 * ((x3 + x4 + x5) % 2) + 2 * (x5) + 4 * (x4) + 8 * (x3)
  | 2 => 1 * ((x1 + x2 + x5) % 2) + 2 * (x5) + 4 * (x2) + 8 * (x1)
  | 3 => 1 * ((x0 + x2 + x4) % 2) + 2 * (x4) + 4 * (x2) + 8 * (x0)
  | 4 => 1 * ((x0 + x1 + x3) % 2) + 2 * (x3) + 4 * (x1) + 8 * (x0)

/-- The term of the tetrahedron opposite `m` for the local edge `e`, or `0` if `m` is an end of `e`. -/
def lterm (e : Fin 10) (o : ℤ) (m : Fin 5) (x0 x1 x2 x3 x4 x5 : ℕ) : ZMod 4 :=
  if m ∈ lpair e then 0 else kK (kIb o m) (lpos e m) (ldat m x0 x1 x2 x3 x4 x5)

/-- The edge move on the code `n` of six bits, for both orientations (kernel `decide` on `2 · 10 · 64` cases). -/
theorem vph3_gauge_code : ∀ e : Fin 10, ∀ b : Bool, ∀ n : Fin 64,
    vph3 (if b then 1 else -1) (bitIdx (((n : ℕ) / 1 % 2 + lflip e 0) % 2) (((n : ℕ) / 2 % 2 + lflip e 1) % 2) (((n : ℕ) / 4 % 2 + lflip e 2) % 2) (((n : ℕ) / 8 % 2 + lflip e 3) % 2) (((n : ℕ) / 16 % 2 + lflip e 4) % 2) (((n : ℕ) / 32 % 2 + lflip e 5) % 2)) - vph3 (if b then 1 else -1) (n : ℕ) =
      ∑ m : Fin 5, lterm e (if b then 1 else -1) m ((n : ℕ) / 1 % 2) ((n : ℕ) / 2 % 2) ((n : ℕ) / 4 % 2) ((n : ℕ) / 8 % 2) ((n : ℕ) / 16 % 2) ((n : ℕ) / 32 % 2) := by
  decide +kernel

/-- **The vertex at `r = 3` under a local edge move**: the change of `vph3` is the sum of the tetrahedron terms of the three
tetrahedra through the edge, for both orientations and every local cocycle. -/
theorem vph3_gauge (e : Fin 10) {o : ℤ} (ho : o = 1 ∨ o = -1) {x0 x1 x2 x3 x4 x5 : ℕ} (h0 : x0 < 2) (h1 : x1 < 2) (h2 : x2 < 2)
    (h3 : x3 < 2) (h4 : x4 < 2) (h5 : x5 < 2) :
    vph3 o (bitIdx ((x0 + lflip e 0) % 2) ((x1 + lflip e 1) % 2) ((x2 + lflip e 2) % 2) ((x3 + lflip e 3) % 2) ((x4 + lflip e 4) % 2) ((x5 + lflip e 5) % 2)) - vph3 o (bitIdx x0 x1 x2 x3 x4 x5) = ∑ m : Fin 5, lterm e o m x0 x1 x2 x3 x4 x5 := by
  have hn : bitIdx x0 x1 x2 x3 x4 x5 < 64 := by unfold bitIdx; omega
  have key := vph3_gauge_code e (decide (o = 1)) ⟨bitIdx x0 x1 x2 x3 x4 x5, hn⟩
  have hb : (if decide (o = 1) then (1 : ℤ) else -1) = o := by rcases ho with rfl | rfl <;> rfl
  rw [hb] at key
  simp only at key
  have e0 : bitIdx x0 x1 x2 x3 x4 x5 / 1 % 2 = x0 := by unfold bitIdx; omega
  have e1 : bitIdx x0 x1 x2 x3 x4 x5 / 2 % 2 = x1 := by unfold bitIdx; omega
  have e2 : bitIdx x0 x1 x2 x3 x4 x5 / 4 % 2 = x2 := by unfold bitIdx; omega
  have e3 : bitIdx x0 x1 x2 x3 x4 x5 / 8 % 2 = x3 := by unfold bitIdx; omega
  have e4 : bitIdx x0 x1 x2 x3 x4 x5 / 16 % 2 = x4 := by unfold bitIdx; omega
  have e5 : bitIdx x0 x1 x2 x3 x4 x5 / 32 % 2 = x5 := by unfold bitIdx; omega
  rw [e0, e1, e2, e3, e4, e5] at key
  exact key

/-- The face mask `d` with the bits off the mask `p` changed: the faces of a tetrahedron through an edge at the positions
`p` are those opposite the other two vertices. -/
def flipCode (p d : ℕ) : ℕ :=
  (d % 2 + (1 - p % 2)) % 2 + 2 * ((d / 2 % 2 + (1 - p / 2 % 2)) % 2) + 4 * ((d / 4 % 2 + (1 - p / 4 % 2)) % 2) +
    8 * ((d / 8 % 2 + (1 - p / 8 % 2)) % 2)

/-- **The two orientations of a tetrahedron**: for an edge at the positions `p` (two of the four) and face colours `d` with
even sum, the two tetrahedron terms and the change of the tetrahedron phase (the faces through the edge are those
opposite the other two vertices) add up to `2`. -/
theorem kK_pair : ∀ p ∈ ({3, 5, 6, 9, 10, 12} : Finset ℕ), ∀ d < 16, (d % 2 + d / 2 % 2 + d / 4 % 2 + d / 8 % 2) % 2 = 0 →
    kK 0 p d + kK 1 p d + (tph3 (flipCode p d) - tph3 d) = 2 := by
  decide +kernel

end Lightlike.TV
