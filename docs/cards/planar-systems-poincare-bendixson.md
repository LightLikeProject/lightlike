# Statement card: planar hyperbolic equilibria and the Poincaré–Bendixson theorem (DS2 m1, m2)

| | |
|---|---|
| Result | not written yet: the milestone DS2 (v2.0), items m1 and m2 of `docs/tasks/checklists.yaml`. On `main`: the Jordan curve theorem `Lightlike.PL.jordan_curve_theorem` (LL-0125); elsewhere (cite only): Tau Ceti `Flow.ClosedOrbit`, ω-limits; Isabelle/HOL Poincaré–Bendixson (Immler–Tan, CPP 2020) |
| Source | L. Perko, *Differential Equations and Dynamical Systems*, Springer (2001), chapter "Nonlinear Systems: Local Theory" (cited; not read: no open copy) |
| Card written | 2 Dec 2026. The source was not read, so the comparison is pending |

## 1. The source

Not read. The claims are classical:

- the trace–determinant classification of planar linear systems ẋ = Ax with det A ≠ 0: a saddle iff det < 0; a node
  iff det > 0 and tr² ≥ 4 det; a focus (spiral) iff det > 0 and tr² < 4 det; stable iff tr < 0;
- the Poincaré–Bendixson theorem: for a C¹ vector field on ℝ², if the forward orbit of p is bounded and its
  ω-limit set contains no equilibrium, then ω(p) is a periodic orbit, and the orbit of p tends to it.

## 2. The intended Lean statements

- m1: for A ∈ M₂(ℝ) with det A ≠ 0 and the hyperbolicity condition tr A ≠ 0 or det A < 0, the phase portrait type
  (saddle, node, focus) and its stability are determined by (tr A, det A) as above, with the types defined by the
  eigenvalues.
- p1: the ω-limit set of a bounded forward orbit is non-empty, compact, connected and invariant.
- m2: for f : ℝ² → ℝ² C¹ and p with a bounded forward orbit and ω(p) free of zeros of f, ω(p) is the image of a
  non-constant periodic solution, and dist(φ_t(p), ω(p)) → 0.

## 3. Differences

The done-when says "approaches a periodic orbit". The standard theorem gives that ω(p) is a periodic orbit (with p
on it or spiralling to it); the statement includes both. The cited location (the local-theory chapter) holds the
classification. Poincaré–Bendixson is in Perko's global-theory chapter (ASSUMPTION, from memory), so the location
of m2 has to be checked.

## 4. Conjecture check

Not a conjecture: textbook theorems. The comparison is pending until the source is read at its location.
