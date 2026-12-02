# Statement card: the q-Biedenharn–Elliott identity and the q-orthogonality of the 6j symbol at a root of unity (QU1)

| | |
|---|---|
| Result | `Lightlike.TV.qBiedenharnElliott_all` (LL-0592), `Lightlike.TV.Refl.qOrthogonality_proved` (LL-0075, LL-0104), `Lightlike.TV.Refl.qSixJ_orth_all` (the full orthogonality, diagonal and off-diagonal); with them the Turaev–Viro state sum is invariant under the 2-3 and 1-4 moves, `Lightlike.TV.turaevViro_move23_all` and `Lightlike.TV.turaevViro_move14_all` |
| Files | `Lightlike/TuraevViro/QSixJ.lean` (`qSixJ`), `Lightlike/TuraevViro/TuraevViro.lean` (`tvModel`, `qBiedenharnElliott`, `qOrthogonality`), `Lightlike/TuraevViro/Model.lean` (`Model.BE`, `Model.Orth`), `Lightlike/TuraevViro/QBiedenharnElliott.lean`, `Lightlike/TuraevViro/Reflect/QDougallAll.lean`, `Lightlike/TuraevViro/Reflect/OrthFull.lean`, `Lightlike/TuraevViro/TuraevViroMoves.lean` |
| Source | Q. Chen, T. Yang, *Volume conjectures for the Reshetikhin–Turaev and the Turaev–Viro invariants*, arXiv:1503.02547v3, §2.2: the quantum 6j-symbol, the Orthogonality identity (2.1) and the Biedenharn–Elliot identity (2.2). For the state sum: R. Detcherry, E. Kalfagianni, T. Yang, *Turaev–Viro invariants, colored Jones polynomials and volume*, arXiv:1701.07818v3, §2.2, Definition 2.7. The original construction is V. G. Turaev, O. Y. Viro, *Topology* 31 (1992) 865 (not read for this card). |
| Card written | from the arXiv PDFs of Chen–Yang and Detcherry–Kalfagianni–Yang (text extracted; the passages quoted below read) and the Lean files named above (read) |

## 1. The source, word for word

Chen–Yang, §2.2:

> "Through out this subsection, we will fix an integer r ⩾ 3, and let I_r = {0, 1/2, …, (r − 2)/2} be the set of half-integers less than or equal to (r − 2)/2. Let q be a root of unity of degree 2r such that q² is a primitive root of unity of degree r. For an integer n, the quantum number [n] is the real number defined by [n] = (qⁿ − q⁻ⁿ)/(q − q⁻¹). In particular, when q = e^{kπ√−1/r}, [n] = sin(nkπ/r)/sin(kπ/r). The quantum factorial is defined by [n]! = [n][n − 1] … [1], and as a convention, [0]! = 1."

> "A triple (i, j, k) of elements of I_r is called admissible if (i) i + j ⩾ k, j + k ⩾ i and k + i ⩾ j, (2) i + j + k is an integer, and (3) i + j + k ⩽ r − 2. For an admissible triple (i, j, k), define ∆(i, j, k) = √( [i + j − k]! [j + k − i]! [k + i − j]! / [i + j + k + 1]! )."

> "Quantum 6j-symbols. Let (i, j, k, l, m, n) be a 6-tuple of elements of I_r such that the triples (i, j, k), (j, l, n), (i, m, n) and (k, l, m) are admissible. Let T₁ = i + j + k, T₂ = j + l + n, T₃ = i + m + n and T₄ = k + l + m, and let Q₁ = i + j + l + m, Q₂ = i + k + l + n and Q₃ = j + k + m + n. Then the quantum 6j-symbol for the 6-tuple (i, j, k, l, m, n) is defined by
> {i j k; l m n} = (√−1)^{−2(i+j+k+l+m+n)} ∆(i, j, k)∆(j, l, n)∆(i, m, n)∆(k, l, m) × Σ_{z = max{T₁,T₂,T₃,T₄}}^{min{Q₁,Q₂,Q₃}} (−1)^z [z + 1]! / ([z − T₁]! [z − T₂]! [z − T₃]! [z − T₄]! [Q₁ − z]! [Q₂ − z]! [Q₃ − z]!)."

> "The quantum 6j-symbols satisfy the follow two important identities, which are the key properties for defining our invariants. For i ∈ I_r, define w_i = (−1)^{2i} [2i + 1]."

> "Orthogonality. For any i, j, k, l, m, n ∈ I_r such that (i, j, m), (i, j, n), (k, l, m) and (k, l, n) are admissible (see the figure below), we have
> Σ_s w_s w_m {i j m; k l s} {i j n; k l s} = δ_{mn}, (2.1)
> where δ is the Kronecker symbol, and the sum is over s ∈ I_r such that the 6-tuples involved in the sum are admissible."

> "Biedenharn-Elliot identity. For any i, j, k, l, m, n, o, p, q ∈ I_r such that (o, p, q, i, j, k) and (o, p, q, l, m, n) are admissible (see the figure below), we have
> Σ_s w_s {i j q; m l s} {j k o; n m s} {k i p; l n s} = {o p q; i j k} {o p q; l m n}, (2.2)
> where the sum is over s ∈ I_r such that the 6-tuple involved in the sum are admissible."

(The 6j symbols are displayed as 2 × 3 arrays; `{a b c; d e f}` writes the top row, then the bottom row.)

Detcherry–Kalfagianni–Yang, §2.2, for the state sum that the two identities are used for: "For an integer r ⩾ 3, let I_r = {0, 1, …, r − 2} be the set of non-negative integers less than or equal to r − 2. Let q be a 2r-th root of unity such that q² is a primitive r-th root." A triple is admissible if "(1) i + j ⩾ k, j + k ⩾ i and k + i ⩾ j, (2) i + j + k is an even, and (3) i + j + k ⩽ 2(r − 2)", and Definition 2.7 is the state sum TV_r(M) = η_r^{2|V|} Σ_{c ∈ A_r} ∏_{e} |e|_c ∏_{∆} |∆|_c / ∏_{f} |f|_c over the admissible colourings, in the Kauffman–Lins normalisation (loop, theta and tetrahedral coefficients).

## 2. The Lean statements, verbatim

```lean
-- Lightlike/TuraevViro/QNumber.lean
noncomputable def qnum (r n : ℕ) : ℝ := sin (n * π / r) / sin (π / r)
def qAdm (r a b c : ℕ) : Prop := Tri a b c ∧ a + b + c ≤ 2 * (r - 2)

-- Lightlike/TuraevViro/QSixJ.lean
/-- **The quantum 6j symbol** `{j₁ j₂ j₃; j₄ j₅ j₆}_q` at `q = e^{iπ/r}` (doubled spins). -/
noncomputable def qSixJ (r j₁ j₂ j₃ j₄ j₅ j₆ : ℕ) : ℝ :=
  if qAdm r j₁ j₂ j₃ ∧ qAdm r j₁ j₅ j₆ ∧ qAdm r j₄ j₂ j₆ ∧ qAdm r j₄ j₅ j₃ then
    qDelta r j₁ j₂ j₃ * qDelta r j₁ j₅ j₆ * qDelta r j₄ j₂ j₆ * qDelta r j₄ j₅ j₃ *
      qRacahSum r j₁ j₂ j₃ j₄ j₅ j₆
  else 0

-- Lightlike/TuraevViro/Model.lean, for tvModel r hr: N = r - 1, f = qSixJ r, dim J = qnum r (J + 1), ok = qAdm r
def BE : Prop :=
  ∀ a b c d e f p q r : ℕ, ∑ x ∈ range M.N,
    (-1 : ℝ) ^ ((a + b + c + d + e + f + p + q + r + x) / 2) * M.dim x *
      (M.f a b x c d p * M.f c d x e f q * M.f e f x b a r) =
    M.f p q r e a d * M.f p q r f b c

def Orth : Prop :=
  ∀ B A E F q : ℕ, ∑ x ∈ range M.N, M.dim x * (M.f B A x E F q) ^ 2 =
    if M.ok A E q ∧ M.ok B q F then 1 / M.dim q else 0

-- Lightlike/TuraevViro/QBiedenharnElliott.lean
theorem qBiedenharnElliott_all {r : ℕ} (hr : 2 ≤ r) : qBiedenharnElliott hr

-- Lightlike/TuraevViro/Reflect/QDougallAll.lean
theorem qOrthogonality_proved {r : ℕ} (hr : 2 ≤ r) : qOrthogonality hr

-- Lightlike/TuraevViro/Reflect/OrthFull.lean
theorem qSixJ_orth_all {r : ℕ} (hr : 2 ≤ r) (B A E F q q' : ℕ) :
    ∑ x ∈ range (r - 1), qnum r (x + 1) * qnum r (q + 1) *
        (qSixJ r B A x E F q * qSixJ r B A x E F q') =
      if q = q' ∧ qAdm r A E q ∧ qAdm r B q F then 1 else 0

-- Lightlike/TuraevViro/TuraevViroMoves.lean
theorem turaevViro_move23_all {V : Type*} [DecidableEq V] (K : Complex3 V) {A B C D E : V}
    (h : IsMove23 K A B C D E) : turaevViro hr (move23 K h) = turaevViro hr K
theorem turaevViro_move14_all {V : Type*} [DecidableEq V] (K : Complex3 V) {A B C D E : V}
    (h : IsMove14 K A B C D E) : turaevViro hr (move14 K h) = turaevViro hr K
```

`qBiedenharnElliott hr` is `(tvModel r hr).BE` and `qOrthogonality hr` is `(tvModel r hr).Orth`; the hypothesis of every theorem is `2 ≤ r` and nothing else.

## 3. Dictionary and differences

| Source | Lean | Remark |
|---|---|---|
| colours i ∈ I_r = {0, 1/2, …, (r − 2)/2} (Chen–Yang) | doubled spins `j = 2i ∈ {0, …, r − 2}` (`range (r - 1)`) | Detcherry–Kalfagianni–Yang already use the doubled labels. |
| q of degree 2r with q² primitive, q = e^{kπ√−1/r} | `q = e^{iπ/r}` only, through `qnum r n = sin(nπ/r)/sin(π/r)` | The library proves the identities for k = 1. Other primitive roots (k ≠ 1) are not formalized. |
| r ⩾ 3 | `2 ≤ r` | At r = 2 the only colour is 0; the statements hold there too. |
| admissible triple, i + j + k ⩽ r − 2 | `qAdm r a b c`: triangle inequalities, even sum, `a + b + c ≤ 2 * (r - 2)` | The same condition in doubled spins. |
| ∆(i, j, k), the four triads (i, j, k), (j, l, n), (i, m, n), (k, l, m), the sums T₁…T₄ and Q₁…Q₃ | `qDelta`, the four `qAdm` conditions of `qSixJ`, `qRacahSum` | The same triads and the same alternating sum (the triads of `{j₁ j₂ j₃; j₄ j₅ j₆}` are (j₁ j₂ j₃), (j₂ j₄ j₆), (j₁ j₅ j₆), (j₃ j₄ j₅)). |
| the prefactor (√−1)^{−2(i+j+k+l+m+n)} | none | Sign convention: the library's symbol has no prefactor, and its identities carry their own signs instead (`(-1) ^ ((a + … + r + x) / 2)` in `BE`, no sign in `Orth`). The signs of (2.1) and (2.2) are not compared with the library's term by term in this card. |
| a 6j symbol of a non-admissible 6-tuple: not defined | `qSixJ = 0` | Sums over all `x < r - 1` are the source's sums over the admissible s. |
| (2.2), the Biedenharn–Elliot identity | `Model.BE` for `tvModel`, proved by `qBiedenharnElliott_all` | Under i ↦ a, j ↦ d, k ↦ e, l ↦ b, m ↦ c, n ↦ f, o ↦ q, p ↦ r, q ↦ p (source letters on the left, `BE`'s on the right; s ↦ x) each 6j symbol of (2.2) is one of `BE`'s up to the tetrahedral symmetries of the symbol (`qSixJ_swap12`, `qSixJ_swap23`, `qSixJ_flip12`), on both sides. The weight w_s = (−1)^{2s}[2s + 1] is `(-1) ^ x * dim x` in doubled spins; `BE` has the sign `(-1) ^ ((a + … + r + x) / 2)` (see the row on the prefactor). `BE` is stated for all nine colours, not only admissible ones. |
| (2.1), Orthogonality, m and n admissible with i, j and with k, l | `qSixJ_orth_all` (m ≠ n and m = n) and `qOrthogonality_proved` (m = n) | Swapping the top and bottom entries of the second and third columns, {i j m; k l s} is `{i l s; k j m}`, so (2.1) is `qSixJ_orth_all` with B = i, A = l, E = k, F = j, x = s, q = m, q' = n. The library weight is `[x+1][q+1]` against w_s w_m = (−1)^{2s+2m}[2s+1][2m+1]. `qSixJ_orth_all` holds for all q, q', with value 0 when q is not admissible; the source states (2.1) for admissible m, n only. |
| the state sum TV_r(M) of Definition 2.7 | `turaevViro hr K = (tvModel r hr).Z K`, `W^{−#vertices} Σ_colourings ∏ (−1)^J [J+1] ∏ signs ∏ {6j}_q` | Detcherry–Kalfagianni–Yang use the Kauffman–Lins coefficients; the library uses the unitary symbol above with signs on the triangles. The two normalisations are not compared in Lean. |
| invariance of TV_r(M) under the choice of triangulation | `turaevViro_move23_all`, `turaevViro_move14_all` | The library proves invariance under each 2-3 and 1-4 move of a combinatorial complex. Invariance under the inverse moves follows by symmetry of the equation; that any two triangulations of a 3-manifold are joined by such moves (Pachner's theorem) is not proved here, so the library does not state TV as a topological invariant at general r. |

## 4. What is not claimed

- Only q = e^{iπ/r}: the identities at the other primitive 2r-th roots q = e^{kπi/r} are not formalized.
- The signs of the library's identities are its own convention; this card does not prove that the source's prefactor (√−1)^{−2Σ} turns (2.1) and (2.2) into the library's statements sign for sign.
- The Turaev–Viro state sum is shown invariant under 2-3 and 1-4 moves; topological invariance at every r needs Pachner's theorem, which is not in the library. The library proves invariance up to PL homeomorphism at r = 3 only.
- No asymptotics (volume conjecture) and no relation to the Reshetikhin–Turaev invariants are claimed.
