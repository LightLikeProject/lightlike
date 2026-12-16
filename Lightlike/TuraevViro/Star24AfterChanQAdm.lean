import Lightlike.TuraevViro.Star24AfterQAdm

/-!
# Every channel of a join is admissible where the star of `45` is admissible

The joins `J1`, `J2`, `J3` sum the input word `chainIn k` of each of their six steps over the channels `n ∈ joinChans r x y`
of the run `e₀`, at the colour `x + y - 2 n`. This file proves that the input word is admissible and within the level at
every channel (`chainIn_chanOK_of_qAdm`), whenever the ten triads of each 4-simplex of the star of `45` are admissible at
the colouring `μ` of the star and the colouring `ν` of the step agrees with `μ` away from the labels the earlier joins have
summed (`zeroed k`, which contains the run `e₀`).

The proof is by reflection, with the machinery of `Star24AfterQAdm`: a kernel check (`chanCheck_ok`) shows that every
triple the input word reads is either the triad `(e₀, x, y)` of the channel, up to order, or a triad of a vertex of the star
that reads no label of `zeroed k`; every cap joins two bands of one face; and `e₀ ∈ zeroed k`, `x ≠ e₀`, `y ≠ e₀`. The
channel triad is admissible because `n ≤ min x y` and `x + y - n ≤ r - 2`; the other triads are triads of `μ`. The level
bound holds at every label, since `ν ≤ r - 2` and `x + y - 2 n ≤ x + y - n ≤ r - 2`.
-/

open Finset Lightlike.TemperleyLieb

namespace Lightlike.TV

/-- The tree tetrahedra `1245`, `1345`, `2345` of the star of `45`: `star45_core` sums them inside the glued word, which reads
none of them, so the colouring of the star is free there. -/
def treeLabs : List Lab := [{1, 2, 4, 5}, {1, 3, 4, 5}, {2, 3, 4, 5}]

/-- The labels at which the colouring of the step `k` may differ from the colouring of the star of `45`: the inner
triangles and cotree tetrahedra that the earlier joins have summed, the run `e₀` of the step (which the channel
overwrites), and the tree tetrahedra `treeLabs`. -/
def zeroed : Fin 6 → List Lab :=
  ![[{3, 4, 5}] ++ treeLabs,
    [{3, 4, 5}, {0, 3, 4, 5}] ++ treeLabs,
    [{3, 4, 5}, {0, 3, 4, 5}, {2, 4, 5}] ++ treeLabs,
    [{2, 4, 5}, {3, 4, 5}, {0, 2, 4, 5}, {0, 3, 4, 5}] ++ treeLabs,
    [{2, 4, 5}, {3, 4, 5}, {0, 2, 4, 5}, {0, 3, 4, 5}, {1, 4, 5}] ++ treeLabs,
    [{1, 4, 5}, {2, 4, 5}, {3, 4, 5}, {0, 1, 4, 5}, {0, 2, 4, 5}, {0, 3, 4, 5}] ++ treeLabs]

/-- The check of the step `k`, for the kernel: every cap of the input word joins two bands of one face; every triple the
input word reads is the channel triad `(e₀, x, y)` up to order, or a triad of a vertex of the star of `45` that reads no
label of `zeroed k`; the run is in `zeroed k` and differs from both legs. -/
def chanCheck (k : Fin 6) : Bool :=
  ((scan [] (chainIn k)).2.1.all fun p => decide (p.1 = p.2)) &&
    ((scan [] (chainIn k)).2.2.all fun t =>
      permB t ((chainData k).e₀, (chainData k).x, (chainData k).y) ||
        srcTris.any fun s => permB t s && !((zeroed k).any fun ℓ => memB ℓ s)) &&
    decide ((chainData k).e₀ ∈ zeroed k) && decide ((chainData k).x ≠ (chainData k).e₀) &&
    decide ((chainData k).y ≠ (chainData k).e₀)

/-- The six checks hold. -/
lemma chanCheck_ok : ∀ k, chanCheck k = true := by decide +kernel

/-- **Every channel of a join is admissible where the star of `45` is admissible**: if the ten triads of each 4-simplex of
the star of `45` are admissible within the level `r` at the colouring `μ`, the colouring `ν` of the step `k` agrees with `μ`
away from `zeroed k` and is at most `r - 2`, then at every channel `n ∈ joinChans r x y` the input word `chainIn k`, with the
run `e₀` at the colour `x + y - 2 n`, is admissible and within the level. The triads of the vertices enter through
`srcTris_qAdm_of_net`, which derives the admissibility of every triple of `srcTris` from `Net15jQAdm` at the four vertices,
so the kernel check `chanCheck_ok` is an inclusion in a list tied to the hypothesis `hQ`. -/
theorem chainIn_chanOK_of_qAdm {r : ℕ} (k : Fin 6) (μ ν : Lab → ℕ)
    (hQ : ∀ s (hs : s ∈ star45), Net15jQAdm r (vertJ μ s (star45_card s hs)) (vertI μ s (star45_card s hs)))
    (hagree : ∀ ℓ, ℓ ∉ zeroed k → ν ℓ = μ ℓ) (hlev : ∀ F, ν F ≤ r - 2) {n : ℕ}
    (hn : n ∈ joinChans r (ν (chainData k).x) (ν (chainData k).y)) :
    ChanOK r (Function.update ν (chainData k).e₀ (ν (chainData k).x + ν (chainData k).y - 2 * n)) (chainIn k) := by
  have hc := chanCheck_ok k
  simp only [chanCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hcaps, htris⟩, he0⟩, hx⟩, hy⟩ := hc
  have hsrc := srcTris_qAdm_of_net μ hQ
  simp only [joinChans, Finset.mem_filter, Finset.mem_range] at hn
  have hn1 : n ≤ ν (chainData k).x := by have := hn.1; omega
  have hn2 : n ≤ ν (chainData k).y := by have := hn.1; omega
  have hn3 := hn.2
  -- off `zeroed k` the updated colouring is `μ`
  have hoff : ∀ ℓ, ℓ ∉ zeroed k →
      Function.update ν (chainData k).e₀ (ν (chainData k).x + ν (chainData k).y - 2 * n) ℓ = μ ℓ := by
    intro ℓ hℓ
    have hne : ℓ ≠ (chainData k).e₀ := fun h => hℓ (h ▸ he0)
    rw [Function.update_of_ne hne]
    exact hagree ℓ hℓ
  refine ⟨admFrom_of_scan _ [] (chainIn k) (fun p hp => ?_) (fun t ht => ?_),
    boundFrom_of_names _ (r - 2) [] (fun ℓ hℓ => absurd hℓ (by simp)) (chainIn k) fun ℓ _ => ?_⟩
  · rw [of_decide_eq_true (List.all_eq_true.mp hcaps p hp)]
  · have h := List.all_eq_true.mp htris t ht
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with hch | ⟨s, hs, hperm, hz⟩
    · -- the channel triad
      refine triCond_of_qAdm (r := r) (qAdm_of_permTri (permB_spec hch) ?_)
      simp only [Function.update_self, Function.update_of_ne hx, Function.update_of_ne hy]
      unfold qAdm Lightlike.Pentagon.Tri
      omega
    · -- a triad of a vertex of the star, away from `zeroed k`
      have hm : ∀ ℓ, MemTri ℓ s → ℓ ∉ zeroed k := by
        intro ℓ hℓ hz'
        have h1 : memB ℓ s = true := by
          rcases hℓ with h | h | h <;> simp [memB, h]
        have h2 := List.any_eq_false.mp hz ℓ hz'
        exact h2 h1
      refine triCond_of_qAdm (r := r) (qAdm_of_permTri (permB_spec hperm) ?_)
      rw [hoff _ (hm _ (Or.inl rfl)), hoff _ (hm _ (Or.inr (Or.inl rfl))), hoff _ (hm _ (Or.inr (Or.inr rfl)))]
      exact hsrc s hs
  · by_cases h : ℓ = (chainData k).e₀
    · subst h
      rw [Function.update_self]
      omega
    · rw [Function.update_of_ne h]
      exact hlev ℓ

/-! ### Non-vacuity -/

/-- A colouring of the star of `45` at `r = 3`: colour `1` on the faces `013`, `023`, `034`, `035`, `0345`, colour `0`
elsewhere. Its four vertices are admissible, and both legs `035`, `0345` of the first step have colour `1`. -/
def chanEx : Lab → ℕ := fun F =>
  if F ∈ ([{0, 1, 3}, {0, 2, 3}, {0, 3, 4}, {0, 3, 4, 5}, {0, 3, 5}] : List Lab) then 1 else 0

/-- The four vertices of the star of `45` are admissible at `chanEx` within the level `r = 3`. -/
lemma chanEx_net :
    ∀ s (hs : s ∈ star45), Net15jQAdm 3 (vertJ chanEx s (star45_card s hs)) (vertI chanEx s (star45_card s hs)) := by
  intro s hs
  have hp : ∃ p : Fin 6, p.val < 4 ∧ s = univ.erase p := by
    simp only [star45, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    exacts [⟨0, by decide, by decide⟩, ⟨1, by decide, by decide⟩, ⟨2, by decide, by decide⟩, ⟨3, by decide, by decide⟩]
  obtain ⟨p, hp4, rfl⟩ := hp
  rw [vertJ_univ_erase chanEx p rfl, vertI_univ_erase chanEx p rfl]
  fin_cases p <;> first | (unfold Net15jQAdm; decide +kernel) | (exfalso; revert hp4; decide)

/-- The hypotheses of `chainIn_chanOK_of_qAdm` hold at `chanEx` for the first step at `r = 3`, with legs of colour `1` and
the channel `n = 1`. -/
lemma chanEx_hyps :
    (∀ s (hs : s ∈ star45), Net15jQAdm 3 (vertJ chanEx s (star45_card s hs)) (vertI chanEx s (star45_card s hs))) ∧
      (∀ F, chanEx F ≤ 3 - 2) ∧ 1 ∈ joinChans 3 (chanEx (chainData 0).x) (chanEx (chainData 0).y) ∧
      chanEx (chainData 0).x = 1 ∧ chanEx (chainData 0).y = 1 :=
  ⟨chanEx_net, by decide +kernel⟩

/-- **Non-vacuity**: the first input word is admissible at the channel `n = 1` of `chanEx`. -/
example : ChanOK 3 (Function.update chanEx (chainData 0).e₀
    (chanEx (chainData 0).x + chanEx (chainData 0).y - 2 * 1)) (chainIn 0) :=
  chainIn_chanOK_of_qAdm 0 chanEx chanEx chanEx_hyps.1 (fun _ _ => rfl) chanEx_hyps.2.1 chanEx_hyps.2.2.1

end Lightlike.TV
