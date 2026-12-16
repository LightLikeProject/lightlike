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

/-! ### Every channel is admissible where the pending cotree triads are admissible -/

/-- The triad of an outer face of the 4-simplex `univ.erase p` of the star of `45`, read in the reversed local frame of
`star45OutAdm` (`revJ`, `revI`): the triangles `f1`, `f2` and the tetrahedron at the slot `m`, as faces of `Fin 6`. -/
def outTri (p : Fin 6) (f1 f2 : Finset (Fin 5)) (m : Fin 5) : Lab × Lab × Lab :=
  triOf p (f1.map Fin.revPerm.toEmbedding) (f2.map Fin.revPerm.toEmbedding) (Fin.rev m)

/-- The four outer triads of `star45OutAdm` at the 4-simplex `univ.erase p`. -/
def outTl (p : Fin 6) : List (Lab × Lab × Lab) :=
  [outTri p {1, 2, 4} {2, 3, 4} 0, outTri p {1, 2, 3} {1, 3, 4} 0, outTri p {2, 3, 4} {0, 2, 4} 1,
   outTri p {0, 3, 4} {0, 2, 3} 1]

/-- The sixteen outer triads of the star of `45`, at the 4-simplices omitting `0, 1, 2, 3`. -/
def outTris : List (Lab × Lab × Lab) := outTl 0 ++ outTl 1 ++ outTl 2 ++ outTl 3

/-- **`star45OutAdm` is the admissibility of the sixteen triples `outTris`.** -/
lemma outTris_qAdm {r : ℕ} {ν : Lab → ℕ} (hout : star45OutAdm r ν) :
    ∀ t ∈ outTris, qAdm r (ν t.1) (ν t.2.1) (ν t.2.2) := by
  have hp : ∀ p : Fin 6, univ.erase p ∈ star45 → ∀ t ∈ outTl p, qAdm r (ν t.1) (ν t.2.1) (ν t.2.2) := by
    intro p hpm
    have h := hout _ hpm
    rw [vertJ_univ_erase ν p rfl, vertI_univ_erase ν p rfl] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    intro t ht
    simp only [outTl, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    exacts [h1, h2, h3, h4]
  intro t ht
  simp only [outTris, List.mem_append] at ht
  rcases ht with ((ht | ht) | ht) | ht
  · exact hp 0 (by decide) t ht
  · exact hp 1 (by decide) t ht
  · exact hp 2 (by decide) t ht
  · exact hp 3 (by decide) t ht

/-- The cotree triads still pending at the step `k` of the joins: the triads of the tetrahedron weights of `0145`,
`0245`, `0345` (two each, `cyTetWeight`) that neither an earlier step nor the step `k` itself sums. The step `k` sums its
own channel triad `(e₀, x, y)`, which is therefore not listed. -/
def cotTriads : Fin 6 → List (Lab × Lab × Lab) :=
  ![[({0, 1, 5}, {1, 4, 5}, {0, 1, 4, 5}), ({0, 4, 5}, {0, 1, 4}, {0, 1, 4, 5}), ({0, 2, 5}, {2, 4, 5}, {0, 2, 4, 5}),
      ({0, 4, 5}, {0, 2, 4}, {0, 2, 4, 5}), ({0, 4, 5}, {0, 3, 4}, {0, 3, 4, 5})],
    [({0, 1, 5}, {1, 4, 5}, {0, 1, 4, 5}), ({0, 4, 5}, {0, 1, 4}, {0, 1, 4, 5}), ({0, 2, 5}, {2, 4, 5}, {0, 2, 4, 5}),
      ({0, 4, 5}, {0, 2, 4}, {0, 2, 4, 5})],
    [({0, 1, 5}, {1, 4, 5}, {0, 1, 4, 5}), ({0, 4, 5}, {0, 1, 4}, {0, 1, 4, 5}), ({0, 4, 5}, {0, 2, 4}, {0, 2, 4, 5})],
    [({0, 1, 5}, {1, 4, 5}, {0, 1, 4, 5}), ({0, 4, 5}, {0, 1, 4}, {0, 1, 4, 5})],
    [({0, 4, 5}, {0, 1, 4}, {0, 1, 4, 5})],
    []]

/-- **The pending cotree triads of the step `k` are admissible** within the level `r` at `ν`. -/
def CotOK (r : ℕ) (k : Fin 6) (ν : Lab → ℕ) : Prop :=
  ∀ t ∈ cotTriads k, qAdm r (ν t.1) (ν t.2.1) (ν t.2.2)

/-- The check of the step `k` against a list `hyps` of hypothesis triads, for the kernel: every cap of the input word
joins two bands of one face; every triple it reads is the channel triad `(e₀, x, y)` up to order, or a triad of `hyps`
up to order that does not name the run `e₀`; and the run differs from both legs. -/
def cotCheckWith (hyps : List (Lab × Lab × Lab)) (k : Fin 6) : Bool :=
  ((scan [] (chainIn k)).2.1.all fun p => decide (p.1 = p.2)) &&
    ((scan [] (chainIn k)).2.2.all fun t =>
      permB t ((chainData k).e₀, (chainData k).x, (chainData k).y) ||
        hyps.any fun s => permB t s && !memB (chainData k).e₀ s) &&
    decide ((chainData k).x ≠ (chainData k).e₀) && decide ((chainData k).y ≠ (chainData k).e₀)

/-- The check of the step `k` against its pending cotree triads and the outer triads. -/
def cotCheck (k : Fin 6) : Bool := cotCheckWith (cotTriads k ++ outTris) k

/-- The check of the step `J1.1` (decided). -/
lemma cotCheck_ok0 : cotCheck 0 = true := by decide +kernel

/-- The check of the step `J1.2` (decided). -/
lemma cotCheck_ok1 : cotCheck 1 = true := by decide +kernel

/-- The check of the step `J2.1` (decided). -/
lemma cotCheck_ok2 : cotCheck 2 = true := by decide +kernel

/-- The check of the step `J2.2` (decided). -/
lemma cotCheck_ok3 : cotCheck 3 = true := by decide +kernel

/-- The check of the step `J3.1` (decided). -/
lemma cotCheck_ok4 : cotCheck 4 = true := by decide +kernel

/-- The check of the step `J3.2` (decided). -/
lemma cotCheck_ok5 : cotCheck 5 = true := by decide +kernel

/-- The six checks hold. -/
lemma cotCheck_ok (k : Fin 6) : cotCheck k = true := by
  fin_cases k
  · exact cotCheck_ok0
  · exact cotCheck_ok1
  · exact cotCheck_ok2
  · exact cotCheck_ok3
  · exact cotCheck_ok4
  · exact cotCheck_ok5

/-- **Every channel of a join step is admissible where the pending cotree triads and the outer triads are**: for any
colouring `ν` within the level `r`, if the sixteen outer triads of the star of `45` (`star45OutAdm`) and the cotree triads
pending at the step `k` (`CotOK`) are admissible, then at every channel `n ∈ joinChans r x y` the input word `chainIn k`,
with the run `e₀` at the colour `x + y - 2 n`, is admissible and within the level.

No label is assumed zero: the kernel check `cotCheck_ok` shows that every triple the input word reads is the channel
triad, or a hypothesis triad not naming the run, so the update of the run leaves the hypotheses unchanged. -/
theorem chanOK_of_cotOK {r : ℕ} (k : Fin 6) (ν : Lab → ℕ) (hlev : ∀ F, ν F ≤ r - 2) (hout : star45OutAdm r ν)
    (hcot : CotOK r k ν) :
    ∀ n ∈ joinChans r (ν (chainData k).x) (ν (chainData k).y),
      ChanOK r (Function.update ν (chainData k).e₀ (ν (chainData k).x + ν (chainData k).y - 2 * n)) (chainIn k) := by
  intro n hn
  have hc := cotCheck_ok k
  simp only [cotCheck, cotCheckWith, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hcaps, htris⟩, hx⟩, hy⟩ := hc
  have hhyp : ∀ s ∈ cotTriads k ++ outTris, qAdm r (ν s.1) (ν s.2.1) (ν s.2.2) := by
    intro s hs
    rcases List.mem_append.1 hs with hs | hs
    · exact hcot s hs
    · exact outTris_qAdm hout s hs
  simp only [joinChans, Finset.mem_filter, Finset.mem_range] at hn
  have hn1 : n ≤ ν (chainData k).x := by have := hn.1; omega
  have hn2 : n ≤ ν (chainData k).y := by have := hn.1; omega
  have hn3 := hn.2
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
    · -- a hypothesis triad, which does not name the run
      have hm : ∀ ℓ, MemTri ℓ s → ℓ ≠ (chainData k).e₀ := by
        intro ℓ hℓ he
        have h1 : memB ℓ s = true := by
          rcases hℓ with h | h | h <;> simp [memB, h]
        rw [he, hz] at h1
        exact Bool.false_ne_true h1
      refine triCond_of_qAdm (r := r) (qAdm_of_permTri (permB_spec hperm) ?_)
      rw [Function.update_of_ne (hm _ (Or.inl rfl)), Function.update_of_ne (hm _ (Or.inr (Or.inl rfl))),
        Function.update_of_ne (hm _ (Or.inr (Or.inr rfl)))]
      exact hhyp s hs
  · by_cases h : ℓ = (chainData k).e₀
    · subst h
      rw [Function.update_self]
      omega
    · rw [Function.update_of_ne h]
      exact hlev ℓ

/-- **Wrong-input control: the cotree triads are needed.** Without the pending cotree triads, the check of the first
step fails: some triple of its input word is then matched by no hypothesis. -/
example : cotCheckWith outTris 0 = false := by decide +kernel

/-- **Wrong-input control: the outer triads are needed.** Without the outer triads of the star of `45`, the check of the
first step fails. -/
example : cotCheckWith (cotTriads 0) 0 = false := by decide +kernel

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

/-- `chanEx` makes the outer triads of the star of `45` admissible within the level `r = 3`. -/
lemma chanEx_out : star45OutAdm 3 chanEx := by
  intro s hs
  have hp : ∃ p : Fin 6, p.val < 4 ∧ s = univ.erase p := by
    simp only [star45, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    exacts [⟨0, by decide, by decide⟩, ⟨1, by decide, by decide⟩, ⟨2, by decide, by decide⟩, ⟨3, by decide, by decide⟩]
  obtain ⟨p, hp4, rfl⟩ := hp
  rw [vertJ_univ_erase chanEx p rfl, vertI_univ_erase chanEx p rfl]
  fin_cases p <;> first | decide +kernel | (exfalso; revert hp4; decide)

/-- `chanEx` makes the pending cotree triads of the first step admissible within the level `r = 3`. -/
lemma chanEx_cot : CotOK 3 0 chanEx := by
  intro t ht
  simp only [cotTriads, Matrix.cons_val_zero, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- **Non-vacuity of `chanOK_of_cotOK`**: its hypotheses hold at `chanEx` for the first step at `r = 3`, at the
channel `n = 1` (legs `035`, `0345` of colour `1`). -/
example : ChanOK 3 (Function.update chanEx (chainData 0).e₀
    (chanEx (chainData 0).x + chanEx (chainData 0).y - 2 * 1)) (chainIn 0) :=
  chanOK_of_cotOK 0 chanEx chanEx_hyps.2.1 chanEx_out chanEx_cot 1 chanEx_hyps.2.2.1

end Lightlike.TV
