# Statement card: the q-Biedenharn–Elliott identity and Turaev–Viro invariance at every level r ≥ 2 (LL-0592, LL-0593)

| | |
|---|---|
| Result | `Lightlike.TV.qBiedenharnElliott_all` (LL-0592); `Lightlike.TV.turaevViro_move23_all`, `Lightlike.TV.turaevViro_move14_all` (LL-0593) |
| Files | `Lightlike/TuraevViro/QBiedenharnElliott.lean`, `Lightlike/TuraevViro/TuraevViroMoves.lean`; the model in `Lightlike/TuraevViro/Model.lean` and `TuraevViro.lean` |
| Source | V. G. Turaev, *Quantum Invariants of Knots and 3-Manifolds*, de Gruyter (1994), chapter VI ("6j-symbols") and chapter VII ("Simplicial state sums on 3-manifolds") |
| Card written | 2 Dec 2026, from the Lean files (read). Turaev's book was not read (no open copy), so the comparison with the source is pending |

## 1. The source

Not read. The claims are Turaev–Viro's: at q = e^{iπ/r}, the quantum 6j symbols satisfy the Biedenharn–Elliott (pentagon)
identity and orthogonality, and the normalised state sum of a triangulated closed 3-manifold is invariant under the
Pachner moves.

## 2. The Lean statements on `main`, verbatim

```lean
theorem qBiedenharnElliott_all {r : ℕ} (hr : 2 ≤ r) : qBiedenharnElliott hr

theorem turaevViro_move23_all {V : Type*} [DecidableEq V] (K : Complex3 V) {A B C D E : V}
    (h : IsMove23 K A B C D E) : turaevViro hr (move23 K h) = turaevViro hr K

theorem turaevViro_move14_all {V : Type*} [DecidableEq V] (K : Complex3 V) {A B C D E : V}
    (h : IsMove14 K A B C D E) : turaevViro hr (move14 K h) = turaevViro hr K
```

with `qBiedenharnElliott hr := (tvModel r hr).BE`, where for the model M (Model.lean:187)

```lean
def BE : Prop :=
  ∀ a b c d e f p q r : ℕ, ∑ x ∈ range M.N,
    (-1 : ℝ) ^ ((a + b + c + d + e + f + p + q + r + x) / 2) * M.dim x *
      (M.f a b x c d p * M.f c d x e f q * M.f e f x b a r) =
    M.f p q r e a d * M.f p q r f b c
```

and `turaevViro hr K = (tvModel r hr).Z K`, the sum W^{−#vertices} Σ_colourings ∏ (−1)^J [J+1] ∏ signs ∏ {6j}_q.

## 3. Dictionary and differences

| Turaev | Lean | Remark |
|---|---|---|
| 6j-symbols of U_q(sl₂) at q = e^{iπ/r}, colours 0, …, r − 2 | `tvModel r hr`, doubled colours `range M.N` | Normalisation and sign conventions are in `TuraevViro.lean`; the comparison with chapter VI is pending. |
| invariance under all Pachner moves | the 2-3 and 1-4 moves (their inverses follow by symmetry of equality) | On `Complex3`, the library's 3D complexes. |

A stale docstring was found on the way: `qOrthogonality` in `Lightlike/TuraevViro/TuraevViro.lean:76` still says
"(**hypothesis**; checked numerically)", although `qOrthogonality_proved` (LL-0075) now proves it.

## 4. Conjecture check

Not a conjecture: Turaev–Viro (1992) and Turaev's book, chapters VI–VII (not read), and proven here.
