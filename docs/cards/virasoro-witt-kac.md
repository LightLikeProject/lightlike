# Statement card: the Virasoro algebra as the universal central extension of the Witt algebra, and the Kac determinant (CF1)

| | |
|---|---|
| Result | not written yet: the milestone CF1 (v2.0); its checklist is to be written |
| Files | to be chosen by the stream |
| Source | P. Ginsparg, *Applied conformal field theory*, arXiv:hep-th/9108028, §3.3 and §4.2, eq. (4.4b); M. Schottenloher, *A Mathematical Introduction to Conformal Field Theory*, Springer (2008), chapter "The Virasoro Algebra"; M. Rosellen, *A Course in Vertex Algebra*, arXiv:math/0607270, §2.1.5, Lemma and Proposition (registered 2 Dec 2026, for universality) |
| Card written | 2 Dec 2026, from the arXiv PDF of Ginsparg (text extracted; §4.2 read). Universality is compared with Rosellen §2.1.5 (read, section 3a). Schottenloher is still not read (no open copy). No Lean statement exists yet; §2 is the intended form |

## 1. The source, word for word

Ginsparg §4.2, the level-2 Gram matrix of a highest-weight state |h⟩ in the basis L₋₂|h⟩, L₋₁²|h⟩:
⟨h|L₂L₋₂|h⟩ = 4h + c/2, ⟨h|L₂L₋₁²|h⟩ = ⟨h|L₁²L₋₂|h⟩ = 6h, ⟨h|L₁²L₋₁²|h⟩ = 4h(1 + 2h), and its determinant

> "2(16h³ − 10h² + 2h²c + hc) = 32 (h − h₁,₁(c))(h − h₁,₂(c))(h − h₂,₁(c))"   (4.4b)

The universality of the central extension is not stated in the part of Ginsparg read. It is the
standard theorem that H²(Witt, ℂ) is one-dimensional, spanned by the cocycle (m³ − m)/12 · δ_{m+n,0},
stated and proved in Rosellen §2.1.5 (Lemma and Proposition, read; section 3a). Schottenloher's chapter, also
registered, is still not read.

## 2. The intended Lean statements

- m1 (universality): for the Witt algebra W over ℂ (basis Lₙ, [Lₘ, Lₙ] = (m − n)L_{m+n}), every central
  extension 0 → ℂ → E → W → 0 is the pull-back of the Virasoro extension along a unique map. Equivalently,
  H²(W, ℂ) = ℂ · ω with ω(Lₘ, Lₙ) = (m³ − m)/12 · δ_{m+n,0}, on Mathlib's `LieAlgebra.Extension`.
- m2: for the Verma module of highest weight (c, h), the Gram determinant at level 1 is 2h, and at level 2
  it is 2h(16h² + 2(c − 5)h + c).

## 3. Dictionary and differences

| Source | Milestone | Remark |
|---|---|---|
| (4.4b), 2(16h³ − 10h² + 2h²c + hc) | the trust check 2h(16h² + 2(c−5)h + c) | Equal: 16h³ − 10h² + 2h²c + hc = h(16h² + 2(c − 5)h + c). |
| the Gram matrix in the basis L₋₂, L₋₁² | "the Kac determinant at levels 1 and 2 at least" | The determinant depends on the basis only through a nonzero constant; the statement fixes this basis. |
| (m³ − m)/12 | the central term of Virasoro | The cocycle m/12 · δ is a coboundary; that is the milestone's trust check. |

## 3a. Open-copy statement for universality (Rosellen), matches and differences

- M. Rosellen, *A Course in Vertex Algebra*, arXiv:math/0607270, §2.1.5 "Virasoro Algebra", Lemma (read): "Let h be a trivial
  Witt-module. (i) Any Chevalley-Eilenberg 2-cocycle ε : Λ² Witt → h is cohomologous to a cocycle of the form
  ℓn ∧ ℓm ↦ cn δn+m for some cn ∈ h. (ii) … ε is a cocycle iff cn = n³a + nb for some a, b ∈ h. Moreover, ε is a coboundary
  iff a = 0." Rosellen defines Vir as the universal central extension of Witt ("Witt is perfect").
- Matches the universality claim: H²(Witt; K) is one-dimensional, spanned by the n³ cocycle, so every central extension by
  K is a multiple of the Virasoro one. The proof is elementary (cocycle conditions at n = 0 and n = 1).
- Differs: none in content. The Virasoro normalisation c/12 (n³ − n) differs from Rosellen's n³ a + n b by a coboundary
  (the n b term), which is exactly part (ii).
- The universality comparison is done against Rosellen, a registered source of CF1 m1 since 2 Dec 2026. The comparison with
  Schottenloher (also registered) is not done: it is still unread.

## 3b. Open-copy statements for the normalisations (Ginsparg, Rosellen), matches and differences

- Ginsparg, arXiv:hep-th/9108028, (3.19), read on the rendered page (p. 37): "⟨h|L_n L_{−n}|h⟩ = ⟨h|[L_n, L_{−n}]|h⟩ =
  2n⟨h|L₀|h⟩ + (c/12)(n³ − n)⟨h|h⟩". The central term (c/12)(m³ − m)δ_{m+n,0} of (3.8a) is read through (3.19); the
  extracted text of (3.8a) itself is garbled.
- Rosellen, arXiv:math/0607270, §2.1.4: the Witt algebra as Der K[z^{±1}], "ℓ_n := −z^{n+1}∂_z. Then [ℓ_n, ℓ_m] = (n − m)ℓ_{n+m}".
- Matches m1's basis and sign, [L_m, L_n] = (m − n)L_{m+n} (ℓ_n ↦ L_n), and the cocycle ω(L_m, L_n) = (m³ − m)/12 · δ_{m+n,0}
  of §2, which is Ginsparg's central term divided by c.
- Differs: Rosellen defines the Witt algebra as derivations of K[z^{±1}], the milestone by a basis; the two are isomorphic by
  ℓ_n ↦ L_n. Neither side is narrower.

## 3c. Review of the level-1 and level-2 determinants against Ginsparg (first half of CF1 r1)

Independent review by the plan agent (a separate session from the author), 2 Dec 2026, of the CF1 work in
`Lightlike/CFT/KacDeterminant.lean` and `Lightlike/CFT/Verma.lean` (not yet on `main`), against Ginsparg,
arXiv:hep-th/9108028, read in the arXiv PDF:

- Ginsparg §4.2, (4.4a): the Gram matrix in the basis L₋₂|h⟩, L₋₁²|h⟩ has the entries ⟨h|L₂L₋₂|h⟩ = 4h + c/2,
  ⟨h|L₁²L₋₂|h⟩ = ⟨h|L₂L₋₁²|h⟩ = 6h and ⟨h|L₁²L₋₁²|h⟩ = 4h(1 + 2h); (4.4b): its determinant is
  2(16h³ − 10h² + 2h²c + hc). Level 1: (3.19) at n = 1 gives ⟨h|L₁L₋₁|h⟩ = 2h⟨h|h⟩.
- Lean: `gram_level_one` gives B(L₋₁v, L₋₁v) = 2h B(v, v), and `gram_level_two` gives the four entries 4h + c/2, 6h, 6h and
  4h(1 + 2h), times B(v, v), for any contravariant form B and highest-weight vector v of central charge c and weight h;
  `det_gram_level_two` gives the determinant 2(16h³ − 10h² + 2h²c + hc) B(v, v)². On the Verma module, with the Shapovalov
  form and B(v, v) = 1 (`vermaShap_vac`), `verma_det_gram_level_two` is 2(16h³ − 10h² + 2h²c + hc), over any field of
  characteristic zero, and `verma_level_two_linearIndependent` shows the two states are independent, so the matrix is the
  Gram matrix of a basis of level 2.
- Result: match, entry by entry and for the determinant, with ⟨h|h⟩ = 1 on both sides. The milestone's form
  2h(16h² + 2(c − 5)h + c) is the same polynomial. The Lean is over any field of characteristic zero, wider than Ginsparg's
  complex numbers.
- The second half of CF1 r1 (universality, against Schottenloher chapter 5) is not done: Schottenloher is still unread.
  Universality has been compared with Rosellen (section 3a); r1 names Schottenloher, so this review does not tick r1, and
  its `review_evidence` stays empty until both halves are done.

## 4. Conjecture check

Not a conjecture: both claims are published theorems (the Kac determinant at level 2, Ginsparg (4.4b),
read; universality, Rosellen §2.1.5, read; Schottenloher's chapter, not read).
