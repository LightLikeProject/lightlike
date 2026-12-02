# Statement card: the gauge-fixed Ooguri state sum is constant along 4D Pachner moves (LL-0068)

| | |
|---|---|
| Result | `Lightlike.SpinFoam.amplitudeGF_eqvGen4`, `amplitudeGF_congr_cut`, `GFStep4.isGauge`, `amplitudeGF_tendsto_one_of_forces` (LL-0068), on the move theorems LL-0049 to LL-0051 |
| Files | `Lightlike/SpinFoam/GaugeChain.lean` and the move files |
| Source | H. Ooguri, *Topological lattice models in four dimensions*, arXiv:hep-th/9205090 (Abstract); L. Freidel, D. Louapre, arXiv:gr-qc/0212001, Section IV (the 3D gauge fixing) |
| Card written | 2 Dec 2026, from the arXiv PDFs (Ooguri's abstract and the opening of Freidel–Louapre §IV read) and the Lean file (read for the statement below) |

## 1. The source, word for word

Ooguri, abstract: "We define a lattice statistical model on a triangulated manifold in four dimensions associated to a
group G. When G = SU(2), the statistical weight is constructed from the 15j-symbol as well as the 6j-symbol … We show
that the partition function of the model is invariant under the Alexander moves of the simplicial complex, thus it
depends only on the piecewise linear topology of the manifold."

Freidel–Louapre §IV: "In this part we complete the construction of the Ponzano-Regge model, taking into account the
infinite volume of the translational gauge symmetry … one has to divide the naive (non gauge fixed) discretized
partition function by the total gauge volume".

## 2. The Lean statement on `main` (the cutoff part), verbatim

```lean
theorem amplitudeGF_congr_cut (K : Complex4 V) (T : Finset (Finset V)) {cut cut' : Finset V → ℕ}
    (h : ∀ f ∈ colFaces K \ T, cut f = cut' f) : amplitudeGF K T cut = amplitudeGF K T cut'
```

`amplitudeGF_eqvGen4` carries the value along chains of the relation GFStep4 (the 3-3, 2-4 and 1-5 moves with their
hypotheses, and recuts on faces that are not summed).

## 3. Dictionary and differences

| Ooguri | Lean | Remark |
|---|---|---|
| the partition function, a formally divergent sum over spins | `amplitudeGF K T cut`: spins fixed (to 0) on a gauge set T of triangles, finite cutoffs elsewhere | **The regularisation is the library's own**: the 4D analogue of Freidel–Louapre's 3D gauge fixing. FL §IV treats 3D only. The invariance is proved for this regularised sum, under the gauge-rule and cutoff hypotheses of the move theorems. |
| invariance under the Alexander moves | constancy along GFStep4 chains of the three 4D Pachner moves and their inverses | Pachner moves are bistellar moves, which generate PL homeomorphism of closed combinatorial manifolds. |

## 4. Conjecture check

Ooguri's invariance is published (abstract read). The gauge-fixed, finite-cutoff form is the library's own
construction (no cited source states it: the conjecture audit of 2 Dec 2026 recorded the same for SF5d), and its
truth is established by the Lean proof on `main`. It is not marked a conjecture, since it is proven.
