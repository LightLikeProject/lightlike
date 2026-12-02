# Statement card: the extrinsic curvature, and the Gauss and Codazzi relations, of a non-null hypersurface (LL-0174)

| | |
|---|---|
| Result | `Lightlike.Hypersurface.secondFF_symm_fields`, `Lightlike.Hypersurface.gauss_relation`, `Lightlike.Hypersurface.codazzi_relation`, entry LL-0174 (area Spacetime, milestone GE13 items m1, m2, m3) |
| File | `Lightlike/Spacetime/Hypersurface.lean`, lines 105, 248 and 388; the definitions on lines 45–61 (`IsUnitNormal`, `secondFF`), 164 (`tanProj`), 241 (`gaussCurv`) and 365 (`covK`) |
| Source | É. Gourgoulhon, *3+1 Formalism and Bases of Numerical Relativity*, arXiv:gr-qc/0703035 (2007): eqs. (2.42)–(2.43) (p. 24), the Gauss relation (2.92) (p. 35), the Codazzi relation (2.101) and the remark after it (p. 36) |
| Card written | 2 Dec 2026, from the rendered pages 24, 35 and 36 of the arXiv PDF, and the Lean file named above (statements and definitions read, not the proofs) |

## 1. The source, word for word

(p. 24) "The self-adjointness of χ implies that the bilinear form defined on Σ's tangent space by

> K : T_p(Σ) × T_p(Σ) → ℝ, (u, v) ↦ −u · χ(v) (2.42)

is symmetric. It is called the *second fundamental form* of the hypersurface Σ. It is also called the *extrinsic curvature tensor* of Σ". Remark: "The minus sign in the definition (2.42) is chosen so that K agrees with the convention used in the numerical relativity community, as well as in the MTW book. Some other authors (e.g. Carroll, Poisson, Wald) choose the opposite convention." Then

> ∀(u, v) ∈ T_p(Σ) × T_p(Σ), K(u, v) = −u · ∇_v n. (2.43)

(p. 35)

> γ^μ_α γ^ν_β γ^γ_ρ γ^σ_δ ⁴R^ρ_σμν = R^γ_δαβ + K^γ_α K_δβ − K^γ_β K_αδ. (2.92)

"This is the Gauss relation."

(p. 36)

> γ^γ_ρ n^σ γ^μ_α γ^ν_β ⁴R^ρ_σμν = D_β K^γ_α − D_α K^γ_β. (2.101)

"This is the Codazzi relation, also called Codazzi-Mainardi relation". Remark: "changing the index contracted with n in Eq. (2.101) … would not give an independent relation: at most it would result in a change of sign of the right-hand side."

Throughout §2 Σ is a spacelike hypersurface of a Lorentzian spacetime, with timelike unit normal n, n · n = −1.

## 2. The Lean statement, verbatim

```lean
theorem secondFF_symm_fields {cov : Connection 𝓘(ℝ, E) M} (h : cov.IsLeviCivita g)
    (hn : IsUnitNormal g φ n ε x₀) {X Y : Π y : M, TangentSpace 𝓘(ℝ, E) y}
    (hXs : SmoothNear X x₀) (hYs : SmoothNear Y x₀) (hX : IsTangentNear φ X x₀)
    (hY : IsTangentNear φ Y x₀) :
    secondFF cov g n x₀ (X x₀) (Y x₀) = secondFF cov g n x₀ (Y x₀) (X x₀)

theorem gauss_relation (hC : cov.IsMetricCompatible g) (hn : IsUnitNormal g φ n ε x₀)
    {X Y Z W : Π y : M, TangentSpace 𝓘(ℝ, E) y}
    (hXs : SmoothNear X x₀) (hYs : SmoothNear Y x₀) (hZs : SmoothNear Z x₀)
    (hX : IsTangentNear φ X x₀) (hY : IsTangentNear φ Y x₀) (hZ : IsTangentNear φ Z x₀)
    (hW : IsTangentNear φ W x₀) :
    g.g x₀ (cov.curvatureAt x₀ (X x₀) (Y x₀) (Z x₀)) (W x₀) =
      g.g x₀ (gaussCurv cov g n ε X Y Z x₀) (W x₀) -
        ε * (secondFF cov g n x₀ (Y x₀) (Z x₀) * secondFF cov g n x₀ (X x₀) (W x₀) -
          secondFF cov g n x₀ (X x₀) (Z x₀) * secondFF cov g n x₀ (Y x₀) (W x₀))

theorem codazzi_relation (h : cov.IsLeviCivita g) (hn : IsUnitNormal g φ n ε x₀)
    {X Y Z : Π y : M, TangentSpace 𝓘(ℝ, E) y}
    (hXs : SmoothNear X x₀) (hYs : SmoothNear Y x₀) (hZs : SmoothNear Z x₀)
    (hX : IsTangentNear φ X x₀) (hY : IsTangentNear φ Y x₀) (hZ : IsTangentNear φ Z x₀) :
    g.g x₀ (cov.curvatureAt x₀ (X x₀) (Y x₀) (Z x₀)) (n x₀) =
      -(covK cov g n ε X Y Z x₀ - covK cov g n ε Y X Z x₀)
```

with

- `secondFF cov g n x v w = g(∇_v n, w)`.
- `IsUnitNormal g φ n ε x₀`:
  - `ε = ±1`;
  - `φ` and `n` smooth near `x₀`;
  - `g(n, n) = ε` near `x₀`;
  - the kernel of `dφ` is the `g`-orthogonal of `n`.
- `IsTangentNear φ X x₀`: `X` is tangent to the level sets of `φ` near `x₀`.
- `tanProj v = v − ε g(v, n) n`, the tangential projection.
- `gaussCurv`: `R^D(X, Y)Z = D_X D_Y Z − D_Y D_X Z − D_[X,Y] Z`, with `D_u U = (∇_u U)^T`.
- `covK X Y Z`: `(D_X K)(Y, Z) = X(K(Y, Z)) − K(D_X Y, Z) − K(Y, D_X Z)`.

## 3. Dictionary

| Lean | Meaning | Gourgoulhon |
|---|---|---|
| the level sets of `φ` near `x₀` | the hypersurfaces | Σ (a leaf of the foliation) |
| `n`, `g(n, n) = ε` | unit normal | n, n · n = −1 (ε = −1) |
| `secondFF v w = g(∇_v n, w)` | `K_Lean(v, w)` | `−K(w, v)` by (2.43); `K` is symmetric (2.42) |
| `tanProj`, `D` | projection on the leaf, tangential connection | γ, and D, the Levi-Civita connection of γ on Σ |
| `gaussCurv` | the curvature of `D` | `R^γ_δαβ`, the curvature of (Σ, γ) |
| `gauss_relation` | `g(R(X, Y)Z, W) = g(R^D(X, Y)Z, W) − ε(K(Y,Z)K(X,W) − K(X,Z)K(Y,W))` | (2.92) with (γ, δ, α, β) ↔ (W, Z, X, Y) |
| `codazzi_relation` | `g(R(X, Y)Z, n) = −((D_X K)(Y, Z) − (D_Y K)(X, Z))` | (2.101) |

The Gauss relation at ε = −1 reads `R^D + K(X,W)K(Y,Z) − K(X,Z)K(Y,W)`. This is (2.92), whose quadratic term `K^γ_α K_δβ − K^γ_β K_αδ` is `K(W,X)K(Z,Y) − K(W,Y)K(X,Z)` under the dictionary. The term is quadratic in `K`, so the sign convention of (2.43) does not enter. PROXY: index computation.

The Codazzi relation contracts `n` into the first index of `R_ρσμν` (Lean's `g(R(X,Y)Z, n)`), Gourgoulhon into the second. By the antisymmetry in the first pair this is one sign, the "change of sign" of his remark after (2.101). Together with `K_Lean = −K` it gives Lean's right-hand side. PROXY: index computation.

## 4. Differences from the source

1. **Sign of the extrinsic curvature** (kind: convention, named in LL-0174's note). Lean: `K(v, w) = g(∇_v n, w)`. Gourgoulhon (2.43): `K(u, v) = −u · ∇_v n`, a minus sign he chooses for agreement with MTW and numerical relativity, noting that Carroll, Poisson and Wald take the opposite convention (p. 24). The Lean convention is that of the latter group. It changes the sign of the Codazzi right-hand side and not the Gauss term.
2. **Non-null hypersurfaces of either kind** (kind: scope, wider). Gourgoulhon treats spacelike Σ, `n · n = −1`. Lean allows `ε = ±1`: spacelike or timelike leaves, for a metric of any signature. The timelike case is not in Gourgoulhon. LL-0174's note records a comparison with Ammann's Lorentzian-geometry notes for it; that source is not registered.
3. **The leaves have no manifold structure** (kind: representation, named in the note). Gourgoulhon's `R^γ_δαβ` and `D` are the curvature and Levi-Civita connection of (Σ, γ) as a Riemannian manifold. Lean works on the ambient manifold: the leaves are the level sets of `φ`, `D` is the projected connection `(∇_u U)^T`, and `R^D` is its curvature. That `D` is the Levi-Civita connection of the induced metric is not stated.
4. **Hypotheses near a point** (kind: representation). Lean's statements hold at `x₀` for fields smooth and tangent near `x₀`, with the unit normal assumed (`IsUnitNormal`) rather than constructed. Gourgoulhon works with a global foliation by level sets of a time function.
5. **Weaker hypothesis for Gauss** (kind: scope, wider). `gauss_relation` needs only a metric-compatible connection (`hC`), not the Levi-Civita one. Gourgoulhon uses the Levi-Civita connection throughout. `secondFF_symm_fields` and `codazzi_relation` use torsion-freeness (`IsLeviCivita`).

## 5. Why each hypothesis is needed

- **`IsUnitNormal`, `ε = ±1`.** The tangential projection `v − ε g(v, n) n` needs `g(n, n) = ε ≠ 0`: a null hypersurface has no unit normal and no such projection.
- **`IsLeviCivita` for the symmetry and Codazzi.** `K(X, Y) − K(Y, X) = −g(n, [X, Y])` uses torsion-freeness, and `[X, Y]` is tangent when `X, Y` are. With torsion, `K` is not symmetric.
- **Tangent and smooth fields near `x₀`.** The curvature and `D` differentiate the fields, and the tangential parts of `∇_X Y` are only defined for fields tangent to the leaves.
