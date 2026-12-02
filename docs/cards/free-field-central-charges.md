# Statement card: central charges of the free boson, the bc system and the βγ system (CF2 m1, m2)

| | |
|---|---|
| Result | not written yet: the milestone CF2 (v2.0), items m1 and m2 of `docs/tasks/checklists.yaml` |
| Files | to be chosen by the stream; Tau Ceti `Algebra/Lie/Heisenberg/Fock.lean` and `Current/NormalOrder.lean` are the closest outside code (cite only) |
| Source | P. Di Francesco, P. Mathieu, D. Sénéchal, *Conformal Field Theory*, Springer (1997), chapter "The Operator Formalism" (cited); cross-check: P. Ginsparg, arXiv:hep-th/9108028, §3.1 |
| Card written | 2 Dec 2026. DMS was not read (no open copy); the comparison with the cited source is pending. Ginsparg §3.1 was read for the free boson only. Updated the same day: D. Tong, *Lectures on string theory*, arXiv:0908.0333, §5.2–5.3.1, read for the two ghost values |

## 1. The source, word for word

Ginsparg §3.1, after the free-boson T(z)T(w) operator product: "the leading term in (3.1) is normalized
so that a single free boson has c = 1."

The bc and βγ central charges c = ∓2(6λ² − 6λ + 1) (the sign − for the anticommuting bc system) are the
standard values. They are not in the part of Ginsparg read; DMS's chapter is the cited source, not read
(PROXY).

## 2. The intended Lean statements

- m1: the Heisenberg algebra [aₘ, aₙ] = m δ_{m+n,0} acts on its Fock module, and
  Lₙ = ½ Σₖ :a_{n−k} a_k: satisfies [Lₘ, Lₙ] = (m − n)L_{m+n} + (m³ − m)/12 · δ_{m+n,0}, so c = 1.
- m2: for the bc system of weight λ (anticommuting modes {bₘ, cₙ} = δ_{m+n,0}) and the βγ system of weight λ
  (commuting modes [βₘ, γₙ] = δ_{m+n,0}), the normal-ordered stress tensors satisfy the Virasoro relations
  with c = −2(6λ² − 6λ + 1) and c = +2(6λ² − 6λ + 1) respectively.

## 3. Dictionary and differences

| Source | Milestone | Remark |
|---|---|---|
| normalization of T so that one boson has c = 1 | m1 | The normal-ordering constant fixes c and L₀; the trust check t2 (a shifted constant) tests it. |
| ∓2(6λ² − 6λ + 1) | m2, with λ = 2 giving −26 and λ = 3/2 giving 11 | Arithmetic checked: 6·4 − 12 + 1 = 13, and 6·9/4 − 9 + 1 = 11/2. |

## 3a. Open-copy statement (Tong), matches and differences

- §5.2, after the T T OPE of the bc ghosts: "the most important, thing to notice is the central charge of the bc ghost
  system: it is c = −26". This is λ = 2 in m2's formula: −2(6·4 − 12 + 1) = −26.
- §5.3.1: "the so-called βγ system, which turns out to have central charge +11". This is λ = 3/2:
  +2(6·9/4 − 9 + 1) = 11.
- §5.3: "Each of these [free scalar fields] contributes c = 1", which is m1 for one boson.
- Matches: the trust-check values (t1: −26 and 11, and the 26 and 10 cancellations) and m1's c = 1.
- Differs: Tong gives the ghost systems only at the string-theory weights λ = 2 and λ = 3/2, not the general-λ formula of
  m2.
- **General λ (Nakayama):** Y. Nakayama, *Liouville field theory — a decade after the revolution*, arXiv:hep-th/0402009,
  Appendix A.1, eqs. (A.7)–(A.10) (read).
  - bc system: "Let us set the weight of b to be λ and that of c to be 1 − λ. Then the energy-momentum tensor is given by
    T = (∂b)c − λ∂(bc), (A.7) … and the central charge is written as c = −3(2λ − 1)² + 1." That equals −2(6λ² − 6λ + 1),
    m2's bc formula.
  - βγ system: "If we set the weight of β to be λ − ½ and that of γ to be 3/2 − λ … The central charge becomes
    c = 3(2λ − 2)² − 1." With μ := λ − ½ the weight of β, this is 3(2μ − 1)² − 1 = +2(6μ² − 6μ + 1), m2's βγ formula with
    μ in the role of m2's λ.
  - Nakayama notes that the βγ convention differs from Polchinski's.
  - So m2 matches an open source for every λ. The comparison with DMS (registered) stays pending.

## 4. Conjecture check

Not a conjecture: standard published values. The comparison with the cited DMS chapter is pending.
