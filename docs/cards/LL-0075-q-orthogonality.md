# Statement card: q-orthogonality of the 6j symbol at every level r ≥ 2 (LL-0075)

| | |
|---|---|
| Result | `Lightlike.TV.Refl.qOrthogonality_proved` (LL-0075), from `qDougallAll_proved` (LL-0104) |
| Files | `Lightlike/TuraevViro/Reflect/QDougallAll.lean`; the definition `qOrthogonality` in `Lightlike/TuraevViro/TuraevViro.lean`, `Orth` in `Model.lean` |
| Source | R. Koekoek, R. F. Swarttouw, *The Askey-scheme of hypergeometric orthogonal polynomials and its q-analogue*, arXiv:math/9602214, §3.2, eqs. (3.2.1) and (3.2.2) |
| Card written | 2 Dec 2026, from the arXiv PDF (page 52 rendered and read; the text layer drops the Greek letters) and the Lean files (read) |

## 1. The source, word for word

(3.2.1): R_n(μ(x); α, β, γ, δ | q) = ₄φ₃(q^{−n}, αβq^{n+1}, q^{−x}, γδq^{x+1}; αq, βδq, γq; q, q), n = 0, 1, …, N, with
μ(x) := q^{−x} + γδq^{x+1}, and αq = q^{−N} or βδq = q^{−N} or γq = q^{−N}, N a nonnegative integer.

(3.2.2), orthogonality: Σ_{x=0}^{N} [(γδq, αq, βδq, γq; q)_x / (q, α^{−1}γδq, β^{−1}γq, δq; q)_x] ·
[(1 − γδq^{2x+1}) / ((αβq)^x (1 − γδq))] · R_m(μ(x)) R_n(μ(x)) = h_n δ_{mn}, with h_n given there.

## 2. The Lean statement on `main`, verbatim

```lean
theorem qOrthogonality_proved {r : ℕ} (hr : 2 ≤ r) : qOrthogonality hr
```

with `qOrthogonality hr := (tvModel r hr).Orth`, where (Model.lean:533)

```lean
def Orth : Prop :=
  ∀ B A E F q : ℕ, ∑ x ∈ range M.N, M.dim x * (M.f B A x E F q) ^ 2 =
    if M.ok A E q ∧ M.ok B q F then 1 / M.dim q else 0
```

## 3. Dictionary and differences

| Source | Lean | Remark |
|---|---|---|
| the weighted orthogonality (3.2.2) of q-Racah polynomials | the diagonal orthogonality Σ_x [x+1] {6j}² = δ/[q+1] of the quantum 6j symbols at q = e^{iπ/r} | The quantum 6j symbol is a q-Racah polynomial times normalising factors. The source's relation is the off-diagonal one too; the Lean statement is the diagonal case that the 1-4 move needs (the name says "diagonal"). The library proves it through the boundary evaluation QDougallAll, not by specialising (3.2.2). |
| q generic, \|q\| < 1 implicit in the scheme | q = e^{iπ/r}, a root of unity, colours below r − 1 | At a root of unity the q-Pochhammer factors can vanish; the library's admissibility `M.ok` and the truncation to `range M.N` handle it. |

## 4. Conjecture check

Not a conjecture: the q-Racah orthogonality (3.2.2), read, and the quantum 6j orthogonality of Kirillov–Reshetikhin
and Turaev (not read); proven here at every r ≥ 2.
