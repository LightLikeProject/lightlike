# Statement card: Shale's criterion for the CCR (LL-0453)

| | |
|---|---|
| Result | `Lightlike.OperatorAlgebras.shale_criterion` and `Lightlike.OperatorAlgebras.shale_sufficiency_of_hilbertSchmidt` (LL-0453, OP2 item m1) |
| Files | `Lightlike/OperatorAlgebras/ShaleSufficiency.lean`, lines 221 and 140; definitions in `Lightlike/OperatorAlgebras/Weyl.lean` |
| Source | J. Dereziński, *Introduction to representations of the canonical commutation and anticommutation relations*, arXiv:math-ph/0511030, Theorem 23 and Theorem 24 (Shale Theorem), §6.3–6.4 (pp. 27–28). The catalogue entry's source is `pending` |
| Card written | 2 Dec 2026, from a text extraction of the arXiv PDF (Theorems 23 and 24 with the paragraphs before them) and the Lean files (statements and definitions read, not the proofs) |

## 1. The source, word for word

Theorem 23: "Let r ∈ Sp(Y). The following conditions are equivalent: 0) j − rjr⁻¹ ∈ B²(Y), 1) rj − jr ∈ B²(Y),
2) Tr q*q < ∞, 3) Tr(pp* − 1) < ∞, 4) d ∈ B²(Z, Z), 5) c ∈ B²(Z, Z). Define Sp₂(Y) to be the set of r ∈ Sp(Y) satisfying the
above conditions."

Theorem 24 (Shale Theorem): "1) Let r ∈ Sp(Y). Then the following conditions are equivalent: a) There exists
U ∈ U(Γs(Z)) such that U W(y) U* = W(ry), y ∈ Y. (45) b) r ∈ Sp₂(Y). 2) If the above conditions are satisfied, then U is
defined uniquely up to a phase factor."

Here Y is a real symplectic space with a Kähler structure j, Z the complex one-particle space, W the Fock representation
(40) on the bosonic Fock space Γs(Z), and r = p + q is split into its linear part p and its antilinear part q.

## 2. The Lean statements on `main`, verbatim

```lean
theorem shale_criterion [CompleteSpace h] (R : FockRep h K) (T : Bogoliubov h) :
    Implements R.toCCRRep T ↔ IsHilbertSchmidt T.betaPart

theorem shale_sufficiency_of_hilbertSchmidt [CompleteSpace h] (R : FockRep h K) (T : Bogoliubov h)
    (hβ : IsHilbertSchmidt T.betaPart) : Implements R.toCCRRep T
```

with

```lean
structure Bogoliubov where
  toEquiv : h ≃L[ℝ] h
  symp_map : ∀ f g, symp h (toEquiv f) (toEquiv g) = symp h f g
def Implements (R : CCRRep h K) (T : Bogoliubov h) : Prop :=
  ∃ U : K ≃ₗᵢ[ℂ] K, ∀ f ψ, U (R.W f ψ) = R.W (T.toEquiv f) (U ψ)
```

`FockRep h K` is a representation of the Weyl relations on a Hilbert space K with a cyclic unit vacuum Ω. `T.betaPart` is the antilinear part f ↦ ½(T f + i T(i f)) of T (`Weyl.lean`, line 53); the vacuum expectation is ⟨Ω, W(f) Ω⟩ = e^{−‖f‖²/4}.

## 3. Dictionary

| Dereziński | Lean | Remark |
|---|---|---|
| r ∈ Sp(Y), Y = Z as a real space with Im⟨·,·⟩ | `T : Bogoliubov h`, a continuous real-linear bijection preserving `symp h` | The same class, with continuity of the inverse built in (`≃L[ℝ]`). |
| the antilinear part q of r | `T.betaPart` | Condition 2 of Theorem 23 is "q Hilbert–Schmidt". |
| U W(y) U* = W(ry) | `Implements`: U (W f ψ) = W (T f) (U ψ) | The same intertwining. |
| the Fock representation (40) on Γs(Z) | any `FockRep h K` | Lean states it for every Fock representation, so for the standard one and its unitary copies. |

## 4. Differences from the source

None in the statement: `shale_criterion` is Theorem 24 1), with b) read as condition 2) of Theorem 23. Part 2) of Theorem 24
(uniqueness of U up to a phase) is not in this entry. The fermionic analogue is LL-0390 (`implementer_unique`).

The catalogue entry's own note says its comparison is pending. This card records it as done against Dereziński Theorem 24;
updating the entry's source is a separate catalogue change.

## 5. Conjecture check

Not a conjecture: Shale (1962), read in Dereziński's Theorem 24.
