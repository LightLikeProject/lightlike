# Statement card: the Penrose transform by contour integrals (TW2 m1)

| | |
|---|---|
| Result | on `main`: `Lightlike.Spinor.penroseNeg_isZrmNeg`, `penroseScalar_isZrmScalar`, `penrosePos_isZrmPos` (LL-0249); the milestone TW2 (v2.0), item m1 |
| Files | `Lightlike/GR/PenroseTransform.lean`, `Lightlike/GR/ZeroRestMass.lean` |
| Source | S. A. Huggett, K. P. Tod, *An Introduction to Twistor Theory*, Cambridge (1994), chapter "Solving the zero rest mass equations I" (cited; not read: no open copy). The Lean docstrings cite Adamo (3.27), (3.39)–(3.41), and Atiyah–Dunajski–Mason §2.3 |
| Card written | 2 Dec 2026, from the Lean file (read). Huggett–Tod not read, so the comparison with the cited source is pending. Updated the same day with an open-copy statement from T. Adamo, *Lectures on twistor theory*, arXiv:1712.02196, §3.2, eqs. (3.27) and (3.39)–(3.41) (read) |

## 1. The source

Not read. The claim is the classical Penrose transform: for f(Z) holomorphic and homogeneous of degree −2h − 2 in
Penrose's helicity convention, the contour integral over the twistor line of x of f, restricted by the incidence
relation and multiplied by the appropriate spinors, is a zero-rest-mass field of helicity h.

## 2. The Lean statement on `main` (helicity 0), verbatim

```lean
theorem penroseScalar_isZrmScalar {F : TwistorPair → ℂ} {W : Set TwistorPair} (hW : IsOpen W)
    (hF : ContDiffOn ℂ 2 F W) {l : ℂ → Fin 2 → ℂ} (hl : ContDiff ℂ 1 l) (c : ℂ) (R : ℝ)
    {U : Set SpinorCoord} (hU : IsOpen U) (hUW : ∀ x ∈ U, ∀ z ∈ sphere c |R|, twistorPt l x z ∈ W) :
    IsZrmScalar U (penroseScalar F l c R)
```

`penroseNeg_isZrmNeg n` and `penrosePos_isZrmPos n` are the helicity −(n+1)/2 and +(n+1)/2 analogues.

## 3. Dictionary and differences

| Huggett–Tod / Penrose | Lean (Adamo's convention) | Remark |
|---|---|---|
| homogeneity −2h − 2 for helicity h | homogeneity 2h − 2 (Adamo (3.15); the file's docstring, line 47) | **Convention**: the helicity sign is opposite. The review item of TW2 names it; it is not a difference in content. |
| "solves the zero-rest-mass equations" for every homogeneous f | the field equations hold for any C² F on an open set containing the contour; the integral's independence of the section holds exactly for the right homogeneity (the `rescale` lemmas) | The Lean theorem is stated for the integral over a fixed section, with the homogeneity entering through the independence of the section. The trust check "a wrong degree fails" is still missing. |

## 3a. Open-copy statement (Adamo, the Lean docstrings' citation), matches and differences

- (3.39): "The result is an isomorphism, known as the Penrose transform: {helicity h z.r.m. fields on M_C} ≅
  H^{0,1}(PT, O(2h − 2)), for h any integer or half-integer."
- (3.40)–(3.41): the integral formulae ∮_X ⟨λ dλ⟩ ∧ λ_{α1} ⋯ λ_{α2|h|} f|_X for h < 0, ∮_X ⟨λ dλ⟩ ∧ f|_X for h = 0, and the
  formula with 2h derivatives ∂/∂µ^{α̇} for h > 0.
- (3.27): f is a (0,1)-form on PT of projective weight −2s − 2 (the negative-helicity case).
- Matches the Lean statements: the three helicity classes, the weight 2h − 2 (Adamo's convention, as the docstrings
  say), and the integral formulae. The Lean versions are contour integrals of holomorphic functions on a circle in the
  line X, the Čech form of (3.40)–(3.41).
- Differs:
  - Adamo works with Dolbeault (0,1)-forms. The Lean statement uses the Čech or contour representative. These are
    equivalent descriptions of H¹ (PROXY, standard).
  - The isomorphism (3.39) has two directions. TW2's main item, and the Lean statements, are the direction "the
    integral of a homogeneous function solves the z.r.m. equations". That every z.r.m. field arises this way is not
    claimed (Adamo refers to [17] for it).
- Matches or differs from Huggett–Tod: pending (not read).

## 4. Conjecture check

Not a conjecture: the classical Penrose transform, proven here. The comparison with the cited chapter is pending.
