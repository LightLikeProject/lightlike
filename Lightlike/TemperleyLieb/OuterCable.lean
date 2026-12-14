import Mathlib
import Lightlike.TemperleyLieb.OuterClose
import Lightlike.TemperleyLieb.BandBoxes
import Lightlike.TemperleyLieb.BandReflect

/-!
# Cabling the wiring run: bands of strands

A band word becomes a word with boxes twice: with every band one strand (`BWord.toBox (fun _ => 1)`, the band level)
and with the band labelled `ℓ` made of `ν ℓ` strands (`BWord.toBox ν`, the strand level). The wiring run of the strand
level is the cabling of the run of the band level (`oRun_cable`): each open band of width `n` is `n` open strands,
whose keys are the band's key read forwards or backwards, and two open bands of one class are read in opposite
directions. A band loop of width `n` is `n` loops of strands (`bLoops`).

Beyond QU2: the cabling holds for any band word with equal widths at its caps and any box names.
-/

namespace Lightlike.TemperleyLieb

/-! ### Runs of appended words, nested cups and caps -/

/-- The wiring run from the state `o`, the first generator applied being the `j`-th of the word. -/
def oRunFrom (σ : BoxSpec) (j : ℕ) : List BGen → ORun → Option ORun
  | [], o => some o
  | g :: A, o => (oRunFrom σ j A o).bind (oStep σ (j + A.length) g)

lemma oRunFrom_append (σ : BoxSpec) (j : ℕ) (B : List BGen) (o : ORun) : ∀ A : List BGen,
    oRunFrom σ j (A ++ B) o = (oRunFrom σ j B o).bind (oRunFrom σ (j + B.length) A)
  | [] => by simp [oRunFrom]
  | g :: A => by
    simp only [List.cons_append, oRunFrom, oRunFrom_append σ j B o A, Option.bind_assoc, List.length_append]
    rw [show j + (A.length + B.length) = j + B.length + A.length by omega]

lemma oRun_append (σ : BoxSpec) (B : List BGen) : ∀ A : List BGen,
    oRun σ (A ++ B) = (oRun σ B).bind (oRunFrom σ B.length A)
  | [] => by simp [oRunFrom]
  | g :: A => by
    simp only [List.cons_append, oRun, oRun_append σ B A, oRunFrom, Option.bind_assoc, List.length_append]
    rw [Nat.add_comm A.length]

/-- `n` nested cups at `l` add the keys `J, …, J + n - 1` going in and back out. -/
lemma oRunFrom_nestCup (σ : BoxSpec) (J : ℕ) (o : ORun) {l : ℕ} (hl : l ≤ o.ends.length) : ∀ n,
    oRunFrom σ J ((nestCupW l n).map SGen.toBGen) o = some ⟨o.ends.take l ++ (List.range n).map (fun t => .inr (J + t))
      ++ ((List.range n).map (fun t => .inr (J + t))).reverse ++ o.ends.drop l, o.marks, o.loops⟩
  | 0 => by simp [nestCupW, oRunFrom]
  | n + 1 => by
    simp only [nestCupW, List.map_cons, SGen.toBGen, oRunFrom, oRunFrom_nestCup σ J o hl n, Option.bind_some,
      List.length_map, oStep, List.length_append, List.length_take, List.length_reverse, List.length_range,
      List.length_drop]
    have hn : (nestCupW l n).length = n := by induction n <;> simp_all [nestCupW]
    rw [hn, ite_pos' (by omega)]
    set U := (List.range n).map (fun t => (.inr (J + t) : OKey))
    have e : o.ends.take l ++ U ++ U.reverse ++ o.ends.drop l = (o.ends.take l ++ U) ++ (U.reverse ++ o.ends.drop l) := by
      simp
    have h1 : l + n = (o.ends.take l ++ U).length := by simp [U]; omega
    rw [e, h1, List.take_left' rfl, List.drop_left' rfl]
    simp [U, List.range_succ]

lemma mergeRen_fix {a b z : OKey} (ha : z ≠ a) (hb : z ≠ b) : mergeRen a b z = z := by
  unfold mergeRen ren; split_ifs <;> simp_all

lemma mergeRen_self (a b : OKey) (hab : a ≠ b) : mergeRen a b a = if a.isLeft then a else b := by
  rw [mergeRen_eq hab]; unfold ren; split_ifs <;> simp_all

/-- A cap on the strands `P.length`, `P.length + 1`. -/
lemma oStep_cap_split (σ : BoxSpec) (j : ℕ) (P Q : List OKey) (a b : OKey) (M : List ((ℕ × ℕ) × OKey)) (k : ℕ) :
    oStep σ j (.cap P.length) ⟨P ++ a :: b :: Q, M, k⟩ = some ⟨(P ++ Q).map (mergeRen a b),
      M.map (fun d => (d.1, mergeRen a b d.2)), k + if a = b ∧ a.isRight then 1 else 0⟩ := by
  simp only [oStep, List.length_append, List.length_cons]
  rw [ite_pos' (by omega)]
  simp only [ORun.cap, ORun.merge, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero,
    List.getD_append_right _ _ _ _ (Nat.le_succ _), show P.length + 1 - P.length = 1 by omega, List.getD_cons_succ,
    List.map_append, List.map_cons, Option.some.injEq, ORun.mk.injEq, and_true]
  rw [List.take_left' (by simp), show P.length + 2 = (P.map (mergeRen a b)).length + 2 by simp, List.drop_append]
  simp

/-- `n` nested caps at `l` joining distinct keys `α t` and `β (n - 1 - t)`: one renaming of the rest. -/
lemma oRunFrom_nestCap (σ : BoxSpec) (J : ℕ) (lam : Bool) : ∀ (n : ℕ) (α β : ℕ → OKey) (P Q : List OKey)
    (M : List ((ℕ × ℕ) × OKey)) (k : ℕ), (∀ t t', t < n → t' < n → α t = α t' → t = t') →
    (∀ t t', t < n → t' < n → β t = β t' → t = t') → (∀ t t', t < n → t' < n → α t ≠ β t') →
    (∀ t < n, (α t).isLeft = lam) →
    ∃ R M', oRunFrom σ J ((nestCapW P.length n).map SGen.toBGen)
        ⟨P ++ (List.range n).map α ++ (List.range n).map β ++ Q, M, k⟩ = some ⟨(P ++ Q).map R, M', k⟩ ∧
      (∀ z, (∀ t < n, z ≠ α t ∧ z ≠ β t) → R z = z) ∧
      ∀ t < n, R (α t) = (if lam then α t else β (n - 1 - t)) ∧ R (β (n - 1 - t)) = (if lam then α t else β (n - 1 - t))
  | 0, α, β, P, Q, M, k, _, _, _, _ => ⟨id, M, by simp [nestCapW, oRunFrom], fun _ _ => rfl, fun t ht => by omega⟩
  | n + 1, α, β, P, Q, M, k, hα, hβ, hαβ, hl => by
    set m := mergeRen (α n) (β 0) with hmdef
    have hfa : ∀ t < n, m (α t) = α t := fun t ht =>
      mergeRen_fix (fun h => by have := hα t n (by omega) (by omega) h; omega) (hαβ t 0 (by omega) (by omega))
    have hfb : ∀ t < n, m (β (t + 1)) = β (t + 1) := fun t ht =>
      mergeRen_fix (fun h => hαβ n (t + 1) (by omega) (by omega) h.symm)
        (fun h => by have := hβ (t + 1) 0 (by omega) (by omega) h; omega)
    obtain ⟨R', M', hrun, hR1, hR2⟩ := oRunFrom_nestCap σ (J + 1) lam n α (fun t => β (t + 1)) (P.map m) (Q.map m)
      (M.map fun d => (d.1, m d.2)) k (fun t t' ht ht' => hα t t' (by omega) (by omega))
      (fun t t' ht ht' h => by have := hβ _ _ (by omega) (by omega) h; omega)
      (fun t t' ht ht' => hαβ t _ (by omega) (by omega)) (fun t ht => hl t (by omega))
    refine ⟨R' ∘ m, M', ?_, fun z hz => ?_, fun t ht => ?_⟩
    · have hne : α n ≠ β 0 := hαβ n 0 (by omega) (by omega)
      have hX : (List.range (n + 1)).map α = (List.range n).map α ++ [α n] := by
        rw [List.range_succ, List.map_append]; rfl
      have hY : (List.range (n + 1)).map β = β 0 :: (List.range n).map (fun t => β (t + 1)) := by
        rw [List.range_succ_eq_map]; simp [Function.comp_def]
      have hs : P ++ (List.range (n + 1)).map α ++ (List.range (n + 1)).map β ++ Q =
          (P ++ (List.range n).map α) ++ α n :: β 0 :: ((List.range n).map (fun t => β (t + 1)) ++ Q) := by
        rw [hX, hY]; simp
      have hl' : P.length + n = (P ++ (List.range n).map α).length := by simp
      simp only [nestCapW, List.map_append, List.map_singleton, SGen.toBGen]
      rw [oRunFrom_append, hs]
      simp only [oRunFrom, List.length_singleton, Option.bind_some]
      rw [hl', oStep_cap_split]
      simp only [hne, false_and, ite_false, add_zero, Option.bind_some, List.map_append]
      simp only [List.length_map] at hrun
      simp only [← hmdef, List.map_map, Function.comp_def]
      have e3' : (List.range n).map (fun x => m (α x)) = (List.range n).map α :=
        List.map_congr_left fun t ht => hfa t (List.mem_range.1 ht)
      have e4' : (List.range n).map (fun x => m (β (x + 1))) = (List.range n).map fun t => β (t + 1) :=
        List.map_congr_left fun t ht => hfb t (List.mem_range.1 ht)
      rw [e3', e4']
      simpa [List.map_map, Function.comp_def] using hrun
    · have h1 := hz n (by omega)
      have h2 : m z = z := mergeRen_fix h1.1 (hz 0 (by omega)).2
      simp only [Function.comp, h2]
      exact hR1 z fun t ht => ⟨(hz t (by omega)).1, (hz (t + 1) (by omega)).2⟩
    · have hne : α n ≠ β 0 := hαβ n 0 (by omega) (by omega)
      have fixA : R' (α n) = α n := hR1 _ fun t ht =>
        ⟨fun h => by have := hα n t (by omega) (by omega) h; omega, fun h => hαβ n (t + 1) (by omega) (by omega) h⟩
      have fixB : R' (β 0) = β 0 := hR1 _ fun t ht =>
        ⟨fun h => hαβ t 0 (by omega) (by omega) h.symm, fun h => by have := hβ 0 (t + 1) (by omega) (by omega) h; omega⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
      · obtain ⟨r1, r2⟩ := hR2 t ht
        have e : n + 1 - 1 - t = (n - 1 - t) + 1 := by omega
        simp only [Function.comp, hfa t ht, e, hfb _ (show n - 1 - t < n by omega)]
        exact ⟨r1, r2⟩
      · have hm : m (β 0) = m (α t) := mergeRen_right _ _
        have hm2 : m (α t) = if lam then α t else β 0 := by
          simp only [m]; rw [mergeRen_self _ _ hne, hl t (by omega)]
        simp only [Function.comp, Nat.add_sub_cancel, Nat.sub_self, hm, hm2]
        cases lam <;> simp [fixA, fixB]

/-- `n` nested caps at `l` joining equal keys `α t = β (n - 1 - t)`: `n` loops when the keys are of bends. -/
lemma oRunFrom_nestCap_eq (σ : BoxSpec) (J : ℕ) (rt : Bool) : ∀ (n : ℕ) (α β : ℕ → OKey) (P Q : List OKey)
    (M : List ((ℕ × ℕ) × OKey)) (k : ℕ), (∀ t < n, α t = β (n - 1 - t)) → (∀ t < n, (α t).isRight = rt) →
    ∃ M', oRunFrom σ J ((nestCapW P.length n).map SGen.toBGen)
        ⟨P ++ (List.range n).map α ++ (List.range n).map β ++ Q, M, k⟩ = some ⟨P ++ Q, M', k + if rt then n else 0⟩
  | 0, α, β, P, Q, M, k, _, _ => ⟨M, by simp [nestCapW, oRunFrom]⟩
  | n + 1, α, β, P, Q, M, k, heq, hr => by
    have hab : α n = β 0 := by simpa using heq n (by omega)
    obtain ⟨M', hrun⟩ := oRunFrom_nestCap_eq σ (J + 1) rt n α (fun t => β (t + 1)) P Q
      M (k + if rt then 1 else 0)
      (fun t ht => by rw [heq t (by omega)]; congr 1; omega) (fun t ht => hr t (by omega))
    refine ⟨M', ?_⟩
    have hX : (List.range (n + 1)).map α = (List.range n).map α ++ [α n] := by
      rw [List.range_succ, List.map_append]; rfl
    have hY : (List.range (n + 1)).map β = β 0 :: (List.range n).map (fun t => β (t + 1)) := by
      rw [List.range_succ_eq_map]; simp [Function.comp_def]
    have hs : P ++ (List.range (n + 1)).map α ++ (List.range (n + 1)).map β ++ Q =
        (P ++ (List.range n).map α) ++ α n :: β 0 :: ((List.range n).map (fun t => β (t + 1)) ++ Q) := by
      rw [hX, hY]; simp
    have hl' : P.length + n = (P ++ (List.range n).map α).length := by simp
    have hid : mergeRen (α n) (β 0) = id := by unfold mergeRen; rw [ite_pos' hab]
    have hrt : (α n).isRight = rt := hr n (by omega)
    simp only [nestCapW, List.map_append, List.map_singleton, SGen.toBGen]
    rw [oRunFrom_append, hs]
    simp only [oRunFrom, List.length_singleton, Option.bind_some]
    rw [hl', oStep_cap_split, hid]
    have hc : (if α n = β 0 ∧ (α n).isRight = true then 1 else 0) = if rt then 1 else 0 := by rw [hrt]; simp [hab]
    simp only [hc, List.map_id, Option.bind_some, Prod.mk.eta, id]
    convert hrun using 3
    all_goals first | (split_ifs <;> omega) | simp

/-! ### The cabling invariant -/

/-- The strand `s` of `n` read forwards (`false`) or backwards (`true`). -/
def fl (d : Bool) (n s : ℕ) : ℕ := if d then n - 1 - s else s

lemma fl_lt {d : Bool} {n s : ℕ} (h : s < n) : fl d n s < n := by unfold fl; split_ifs <;> omega

lemma fl_fl {a b : Bool} {n s : ℕ} (h : s < n) : fl a n (fl b n s) = fl (a ^^ b) n s := by
  unfold fl; cases a <;> cases b <;> simp; omega

lemma fl_inj {d : Bool} {n s s' : ℕ} (h : s < n) (h' : s' < n) (e : fl d n s = fl d n s') : s = s' := by
  unfold fl at e; split_ifs at e <;> omega

/-- The key of the strand `s` of a band with key `K`: the strands of a port are the strands of its box from the
port's offset (`pws b`: the widths of the ports of the box `b`), the strands of a class of bends are given by `Fr`. -/
def cabF (pws : ℕ → List ℕ) (Fr : ℕ → ℕ → ℕ) : OKey → ℕ → OKey
  | .inl (b, p), s => .inl (b, ((pws b).take p).sum + s)
  | .inr j, s => .inr (Fr j s)

lemma cabF_isLeft (pws : ℕ → List ℕ) (Fr : ℕ → ℕ → ℕ) (K : OKey) (s : ℕ) : (cabF pws Fr K s).isLeft = K.isLeft :=
  match K with | .inl (_, _) => rfl | .inr _ => rfl

lemma cabF_isRight (pws : ℕ → List ℕ) (Fr : ℕ → ℕ → ℕ) (K : OKey) (s : ℕ) :
    (cabF pws Fr K s).isRight = K.isRight :=
  match K with | .inl (_, _) => rfl | .inr _ => rfl

/-- The keys of the strands of an open band `(K, d, n)`: its key, direction and width. -/
def blk (F : OKey → ℕ → OKey) (e : OKey × Bool × ℕ) : List OKey :=
  (List.range e.2.2).map fun s => F e.1 (fl e.2.1 e.2.2 s)

/-- What the keys of the open bands `ds` say, at band position `m` and strand position `J`: one width per key; a port
has its width and its box comes first; a class of bends comes first and its strands' keys are below `J`, distinct. -/
def KeyOK (pws : ℕ → List ℕ) (nm : ℕ → ℕ) (Fr : ℕ → ℕ → ℕ) (m J : ℕ) (ds : List (OKey × Bool × ℕ)) : Prop :=
  (∀ e ∈ ds, ∀ e' ∈ ds, e.1 = e'.1 → e.2.2 = e'.2.2) ∧
  (∀ e ∈ ds, ∀ b p, e.1 = .inl (b, p) → e.2.2 = (pws b).getD p 0 ∧ ∃ j < m, nm j = b) ∧
  (∀ e ∈ ds, ∀ j, e.1 = .inr j → j < m ∧ ∀ s < e.2.2, Fr j s < J) ∧
  (∀ e ∈ ds, ∀ e' ∈ ds, ∀ j j', e.1 = .inr j → e'.1 = .inr j' → ∀ s < e.2.2, ∀ s' < e'.2.2,
    Fr j s = Fr j' s' → j = j' ∧ s = s')

/-- **The cabling invariant**: the open bands at the band level are `ds` (key, direction, width), with the widths
`ws`; the open strands at the strand level are their cabling; two open bands of one class have opposite directions. -/
def Cab (pws : ℕ → List ℕ) (nm : ℕ → ℕ) (ws : List ℕ) (E₁ E : List OKey) (m J : ℕ) : Prop :=
  ∃ (Fr : ℕ → ℕ → ℕ) (ds : List (OKey × Bool × ℕ)), ds.map (·.1) = E₁ ∧ ds.map (·.2.2) = ws ∧
    E = (ds.map (blk (cabF pws Fr))).flatten ∧ (ds.map fun e => (e.1, e.2.1)).Nodup ∧ KeyOK pws nm Fr m J ds

/-- Keys represented by keys of `ds` keep what `ds` says. -/
lemma KeyOK.rep {pws : ℕ → List ℕ} {nm : ℕ → ℕ} {Fr : ℕ → ℕ → ℕ} {m J m' J' : ℕ} {ds ds' : List (OKey × Bool × ℕ)}
    (h : KeyOK pws nm Fr m J ds) (hm : m ≤ m') (hJ : J ≤ J')
    (hr : ∀ e' ∈ ds', ∃ e ∈ ds, e.1 = e'.1 ∧ e.2.2 = e'.2.2) : KeyOK pws nm Fr m' J' ds' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun e₁ m₁ e₂ m₂ hk => ?_, fun e m₁ b p hk => ?_, fun e m₁ j hk => ?_,
    fun e₁ m₁ e₂ m₂ j j' hk hk' s hs s' hs' hf => ?_⟩
  · obtain ⟨r₁, q₁, k₁, w₁⟩ := hr e₁ m₁; obtain ⟨r₂, q₂, k₂, w₂⟩ := hr e₂ m₂
    rw [← w₁, ← w₂]; exact h1 _ q₁ _ q₂ (by rw [k₁, k₂, hk])
  · obtain ⟨r, q, k, w⟩ := hr e m₁
    obtain ⟨a, j, hj, hb⟩ := h2 r q b p (k.trans hk)
    exact ⟨w ▸ a, j, by omega, hb⟩
  · obtain ⟨r, q, k, w⟩ := hr e m₁
    obtain ⟨a, c⟩ := h3 r q j (k.trans hk)
    exact ⟨by omega, fun s hs => by have := c s (w ▸ hs); omega⟩
  · obtain ⟨r₁, q₁, k₁, w₁⟩ := hr e₁ m₁; obtain ⟨r₂, q₂, k₂, w₂⟩ := hr e₂ m₂
    exact h4 r₁ q₁ r₂ q₂ j j' (k₁.trans hk) (k₂.trans hk') s (w₁ ▸ hs) s' (w₂ ▸ hs') hf

lemma sum_take_le (ws : List ℕ) {p q : ℕ} (h : p ≤ q) : (ws.take p).sum ≤ (ws.take q).sum := by
  have := List.sum_take_add_sum_drop (ws.take q) p
  rw [List.take_take, Nat.min_eq_left h] at this; omega

lemma sum_take_succ' (ws : List ℕ) (p : ℕ) : (ws.take (p + 1)).sum = (ws.take p).sum + ws.getD p 0 := by
  by_cases hp : p < ws.length
  · rw [List.sum_take_succ _ _ hp, List.getD_eq_getElem _ _ hp]
  · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega), List.getD_eq_default _ _ (by omega)]
    simp

/-- The strands of distinct ports of a box are distinct. -/
lemma prefix_inj (ws : List ℕ) {p p' s s' : ℕ} (hs : s < ws.getD p 0) (hs' : s' < ws.getD p' 0)
    (h : (ws.take p).sum + s = (ws.take p').sum + s') : p = p' ∧ s = s' := by
  have key : ∀ a b, a < b → (ws.take a).sum + ws.getD a 0 ≤ (ws.take b).sum := fun a b hab =>
    (sum_take_succ' ws a).symm.le.trans (sum_take_le ws hab)
  rcases lt_trichotomy p p' with hp | rfl | hp
  · have := key p p' hp; omega
  · omega
  · have := key p' p hp; omega

/-- The cabled keys of present keys are distinct. -/
lemma KeyOK.cabF_inj {pws : ℕ → List ℕ} {nm : ℕ → ℕ} {Fr : ℕ → ℕ → ℕ} {m J : ℕ} {ds : List (OKey × Bool × ℕ)}
    (h : KeyOK pws nm Fr m J ds) {e e' : OKey × Bool × ℕ} (he : e ∈ ds) (he' : e' ∈ ds) {s s' : ℕ}
    (hs : s < e.2.2) (hs' : s' < e'.2.2) (hf : cabF pws Fr e.1 s = cabF pws Fr e'.1 s') : e.1 = e'.1 ∧ s = s' := by
  rcases e with ⟨⟨b, p⟩ | j, d, n⟩ <;> rcases e' with ⟨⟨b', p'⟩ | j', d', n'⟩ <;> simp only [cabF, reduceCtorEq,
    Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at hf ⊢
  · obtain ⟨rfl, hf⟩ := hf
    have w := (h.2.1 _ he b p rfl).1; have w' := (h.2.1 _ he' b p' rfl).1
    simp only at w w' hs hs'
    exact (prefix_inj _ (w ▸ hs) (w' ▸ hs') hf).imp_left fun e => ⟨rfl, e⟩
  · exact h.2.2.2 _ he _ he' j j' rfl rfl s hs s' hs' hf

/-- Membership in a list with a window replaced. -/
lemma mem_window {β : Type*} {l M : List β} {i j : ℕ} {e : β} (h : e ∈ l.take i ++ M ++ l.drop j) : e ∈ l ∨ e ∈ M := by
  simp only [List.mem_append] at h
  rcases h with (h | h) | h
  exacts [Or.inl (List.mem_of_mem_take h), Or.inr h, Or.inl (List.mem_of_mem_drop h)]

lemma flatten_blk_length (F : OKey → ℕ → OKey) (ds : List (OKey × Bool × ℕ)) :
    ((ds.map (blk F)).map List.length) = ds.map (·.2.2) := by simp [blk, Function.comp_def]

/-- Cutting the cabling at a band. -/
lemma flatten_blk_take (F : OKey → ℕ → OKey) (ds : List (OKey × Bool × ℕ)) (i : ℕ) :
    (ds.map (blk F)).flatten.take ((ds.map (·.2.2)).take i).sum = ((ds.take i).map (blk F)).flatten ∧
    (ds.map (blk F)).flatten.drop ((ds.map (·.2.2)).take i).sum = ((ds.drop i).map (blk F)).flatten := by
  rw [← flatten_blk_length F, List.take_sum_flatten, List.drop_sum_flatten, List.map_take, List.map_drop]
  exact ⟨rfl, rfl⟩

/-- **A band cup** is `n` nested strand cups. -/
lemma Cab.cup {pws : ℕ → List ℕ} {nm : ℕ → ℕ} {ws : List ℕ} {E₁ E : List OKey} {m J : ℕ}
    (h : Cab pws nm ws E₁ E m J) {i : ℕ} (hi : i ≤ ws.length) (n : ℕ) :
    Cab pws nm (ws.take i ++ [n, n] ++ ws.drop i) (E₁.take i ++ [.inr m, .inr m] ++ E₁.drop i)
      (E.take (ws.take i).sum ++ (List.range n).map (fun t => .inr (J + t)) ++
        ((List.range n).map (fun t => .inr (J + t))).reverse ++ E.drop (ws.take i).sum) (m + 1) (J + n) := by
  obtain ⟨Fr, ds, h1, h2, h3, h4, h5⟩ := h
  have hold : ∀ e ∈ ds, ∀ j, e.1 = .inr j → j < m := fun e he j hj => (h5.2.2.1 e he j hj).1
  let Fr' : ℕ → ℕ → ℕ := fun j s => if j = m then J + s else Fr j s
  have hF : ∀ e ∈ ds, blk (cabF pws Fr') e = blk (cabF pws Fr) e := by
    rintro ⟨⟨b, p⟩ | j, d, n'⟩ he
    · rfl
    · have := hold _ he j rfl
      simp only [blk, cabF, Fr', ite_neg' (show j ≠ m by omega)]
  have hn : ∀ e ∈ ds, e.1 ≠ .inr m := fun e he hk => by have := hold e he m hk; omega
  refine ⟨Fr', ds.take i ++ [(.inr m, false, n), (.inr m, true, n)] ++ ds.drop i, ?_, ?_, ?_, ?_, ?_⟩
  · simp [← h1, List.map_take, List.map_drop]
  · simp [← h2, List.map_take, List.map_drop]
  · have hl : i ≤ ds.length := by rw [← List.length_map (f := (·.2.2)), h2]; exact hi
    obtain ⟨t1, t2⟩ := flatten_blk_take (cabF pws Fr) ds i
    rw [h3, ← h2, t1, t2]
    simp only [List.map_append, List.flatten_append, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc]
    rw [List.map_congr_left fun e he => hF e (List.mem_of_mem_take he),
      List.map_congr_left (l := ds.drop i) fun e he => hF e (List.mem_of_mem_drop he)]
    have hb1 : blk (cabF pws Fr') (.inr m, false, n) = (List.range n).map (fun t => .inr (J + t)) := by
      simp [blk, cabF, Fr', fl]
    have hb2 : blk (cabF pws Fr') (.inr m, true, n) = ((List.range n).map (fun t => .inr (J + t))).reverse := by
      apply List.ext_getElem (by simp [blk])
      intro x h1' h2'
      simp only [blk, cabF, Fr', fl, List.getElem_map, List.getElem_range, List.getElem_reverse, List.length_map,
        List.length_range, ite_true]
    rw [hb1, hb2]
  · rw [List.map_append, List.map_append, List.map_take, List.map_drop]
    have hp := (List.perm_append_comm (l₁ := (ds.map fun e => (e.1, e.2.1)).take i)
      (l₂ := [((.inr m : OKey), false), (.inr m, true)])).append_right ((ds.map fun e => (e.1, e.2.1)).drop i)
    rw [List.append_assoc [((.inr m : OKey), false), (.inr m, true)], List.take_append_drop] at hp
    simp only [List.map_cons, List.map_nil]
    refine hp.nodup_iff.2 (List.nodup_append.2 ⟨by simp, h4, ?_⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_map]
    rintro x (rfl | rfl) y ⟨e, he, rfl⟩ hxy <;> exact hn e he (congrArg Prod.fst hxy).symm
  · obtain ⟨k1, k2, k3, k4⟩ := h5
    have hnew : ∀ e ∈ ds.take i ++ [(.inr m, false, n), (.inr m, true, n)] ++ ds.drop i,
        e ∈ ds ∨ (e.1 = .inr m ∧ e.2.2 = n) := fun e he => (mem_window he).imp_right fun h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> simp
    have hFr : ∀ e ∈ ds, ∀ j, e.1 = .inr j → Fr' j = Fr j := fun e he j hj => by
      have := hold e he j hj; funext s; simp only [Fr', ite_neg' (show j ≠ m by omega)]
    refine ⟨fun e₁ m₁ e₂ m₂ hk => ?_, fun e m₁ b p hk => ?_, fun e m₁ j hk => ?_,
      fun e₁ m₁ e₂ m₂ j j' hk hk' s hs s' hs' hf => ?_⟩
    · rcases hnew e₁ m₁ with q₁ | ⟨q₁, w₁⟩ <;> rcases hnew e₂ m₂ with q₂ | ⟨q₂, w₂⟩
      · exact k1 _ q₁ _ q₂ hk
      · exact absurd (hk.trans q₂) (hn e₁ q₁)
      · exact absurd (hk.symm.trans q₁) (hn e₂ q₂)
      · omega
    · rcases hnew e m₁ with q | ⟨q, -⟩
      · obtain ⟨a, j, hj, hb⟩ := k2 e q b p hk; exact ⟨a, j, by omega, hb⟩
      · rw [q] at hk; cases hk
    · rcases hnew e m₁ with q | ⟨q, w⟩
      · obtain ⟨a, c⟩ := k3 e q j hk
        exact ⟨by omega, fun s hs => by rw [hFr e q j hk]; have := c s hs; omega⟩
      · rw [q] at hk; cases hk
        exact ⟨by omega, fun s hs => by simp only [Fr', ite_true]; omega⟩
    · rcases hnew e₁ m₁ with q₁ | ⟨q₁, w₁⟩ <;> rcases hnew e₂ m₂ with q₂ | ⟨q₂, w₂⟩
      · rw [hFr e₁ q₁ j hk, hFr e₂ q₂ j' hk'] at hf; exact k4 _ q₁ _ q₂ j j' hk hk' s hs s' hs' hf
      · rw [q₂] at hk'; cases hk'
        have := (k3 e₁ q₁ j hk).2 s hs
        rw [hFr e₁ q₁ j hk] at hf; simp only [Fr', ite_true] at hf; omega
      · rw [q₁] at hk; cases hk
        have := (k3 e₂ q₂ j' hk').2 s' hs'
        rw [hFr e₂ q₂ j' hk'] at hf; simp only [Fr', ite_true] at hf; omega
      · rw [q₁] at hk; rw [q₂] at hk'; cases hk; cases hk'
        simp only [Fr', ite_true] at hf; exact ⟨rfl, by omega⟩

/-- Merging two classes of open bands keeps the directions of one class distinct when the renamed class turns. -/
lemma nodup_merge {L : List (OKey × Bool)} {A B : OKey} {ρA ρB : Bool} (hAB : A ≠ B) (hL : L.Nodup)
    (nA : (A, ρA) ∉ L) (nB : (B, ρB) ∉ L) (lam : Bool) :
    (L.map fun x => if x.1 = A then (if lam then A else B, x.2 ^^ (if lam then false else !(ρA ^^ ρB)))
      else if x.1 = B then (if lam then A else B, x.2 ^^ (if lam then !(ρA ^^ ρB) else false)) else x).Nodup := by
  refine hL.map_on ?_
  rintro ⟨K, d⟩ hx ⟨K', d'⟩ hy hg
  have fA : ∀ {K d}, (K, d) ∈ L → K = A → d = !ρA := fun {K d} h e => by
    subst e; cases d <;> cases ρA <;> first | rfl | exact absurd h nA
  have fB : ∀ {K d}, (K, d) ∈ L → K = B → d = !ρB := fun {K d} h e => by
    subst e; cases d <;> cases ρB <;> first | rfl | exact absurd h nB
  by_cases h1 : K = A <;> by_cases h2 : K = B <;> by_cases h3 : K' = A <;> by_cases h4 : K' = B <;>
    simp only [h1, h2, h3, h4, ite_true, ite_false, Prod.mk.injEq] at hg <;> subst_vars <;>
    first
    | exact absurd rfl hAB
    | (have := fA hx rfl; have := fA hy rfl; subst_vars; rfl)
    | (have := fB hx rfl; have := fB hy rfl; subst_vars; rfl)
    | (have := fA hx rfl; have := fB hy rfl; subst_vars; cases lam <;> cases ρA <;> cases ρB <;> simp_all)
    | (have := fB hx rfl; have := fA hy rfl; subst_vars; cases lam <;> cases ρA <;> cases ρB <;> simp_all)
    | (cases lam <;> simp_all)

/-- **A band cap** is `n` nested strand caps: a band loop is `n` loops of strands; two classes merge, the bands of
the renamed class turning their direction when needed. -/
lemma Cab.cap {pws : ℕ → List ℕ} {nm : ℕ → ℕ} {ws : List ℕ} {E₁ E : List OKey} {m J : ℕ}
    (h : Cab pws nm ws E₁ E m J) {p : ℕ} (hp : p + 1 < ws.length) (hw : ws.getD p 0 = ws.getD (p + 1) 0)
    (σ : BoxSpec) (M : List ((ℕ × ℕ) × OKey)) (k : ℕ) :
    ∃ E' M', oRunFrom σ J ((nestCapW (ws.take p).sum (ws.getD p 0)).map SGen.toBGen) ⟨E, M, k⟩ =
      some ⟨E', M', k + if E₁.getD p (.inr 0) = E₁.getD (p + 1) (.inr 0) ∧ (E₁.getD p (.inr 0)).isRight
        then ws.getD p 0 else 0⟩ ∧
      Cab pws nm (ws.take p ++ ws.drop (p + 2))
        ((E₁.take p ++ E₁.drop (p + 2)).map (mergeRen (E₁.getD p (.inr 0)) (E₁.getD (p + 1) (.inr 0)))) E'
        (m + 1) (J + ws.getD p 0) := by
  obtain ⟨Fr, ds, h1, h2, h3, h4, h5⟩ := h
  have hl : p + 1 < ds.length := by rw [← List.length_map (f := (·.2.2)), h2]; exact hp
  obtain ⟨dP, ⟨A, ρA, n⟩, ⟨B, ρB, n'⟩, dQ, rfl, hP⟩ : ∃ dP eA eB dQ, ds = dP ++ eA :: eB :: dQ ∧ dP.length = p :=
    ⟨_, _, _, _, split2 ds hl, by simp; omega⟩
  subst h1 h2 hP
  set F := cabF pws Fr
  have mA : (A, ρA, n) ∈ dP ++ (A, ρA, n) :: (B, ρB, n') :: dQ := by simp
  have mB : (B, ρB, n') ∈ dP ++ (A, ρA, n) :: (B, ρB, n') :: dQ := by simp
  have mPQ : ∀ e ∈ dP ++ dQ, e ∈ dP ++ (A, ρA, n) :: (B, ρB, n') :: dQ := fun e he => by
    simp only [List.mem_append, List.mem_cons] at he ⊢; tauto
  have g0 : ∀ (l : List (OKey × Bool × ℕ)) (x y : OKey × Bool × ℕ) (r : List (OKey × Bool × ℕ)) {β : Type}
      (f : OKey × Bool × ℕ → β) (d : β), ((l ++ x :: y :: r).map f).getD l.length d = f x ∧
        ((l ++ x :: y :: r).map f).getD (l.length + 1) d = f y ∧
        ((l ++ x :: y :: r).map f).take l.length ++ ((l ++ x :: y :: r).map f).drop (l.length + 2) = (l ++ r).map f :=
    fun l x y r β f d => by
      refine ⟨?_, ?_, ?_⟩
      · rw [List.map_append, List.getD_append_right _ _ _ _ (by simp)]; simp
      · rw [List.map_append, List.getD_append_right _ _ _ _ (by simp)]; simp
      · rw [List.map_append, List.take_left' (by simp), show l.length + 2 = (l.map f).length + 2 by simp,
          List.drop_append]; simp
  obtain ⟨gA, gB, gT⟩ := g0 dP (A, ρA, n) (B, ρB, n') dQ (·.1) (.inr 0 : OKey)
  obtain ⟨wA, wB, wT⟩ := g0 dP (A, ρA, n) (B, ρB, n') dQ (·.2.2) 0
  simp only at gA gB wA wB
  rw [gA, gB, gT, wA, wT]
  rw [wA, wB] at hw; subst hw
  have hsum : ((dP ++ (A, ρA, n) :: (B, ρB, n) :: dQ).map (·.2.2)).take dP.length =
      dP.map (·.2.2) := by rw [List.map_append, List.take_left' (by simp)]
  set P := (dP.map (blk F)).flatten
  set Q := (dQ.map (blk F)).flatten
  have hPl : ((dP.map (·.2.2))).sum = P.length := by simp [P, blk, List.length_flatten, Function.comp_def]
  have hE : (List.map (blk F) (dP ++ (A, ρA, n) :: (B, ρB, n) :: dQ)).flatten =
      P ++ (List.range n).map (fun t => F A (fl ρA n t)) ++ (List.range n).map (fun t => F B (fl ρB n t)) ++ Q := by
    simp [P, Q, blk]
  rw [hsum, h3, hE, hPl]
  have nd := h4
  simp only [List.map_append, List.map_cons] at nd
  obtain ⟨nA, nd⟩ := List.nodup_cons.1 (List.nodup_middle.1 nd)
  obtain ⟨nB, nPQ⟩ := List.nodup_cons.1 (List.nodup_middle.1 nd)
  have hAB : ((A, ρA) : OKey × Bool) ≠ (B, ρB) := fun e => nA (by simp [e])
  replace nA : (A, ρA) ∉ (dP ++ dQ).map (fun e => (e.1, e.2.1)) := fun h => nA (by simp at h ⊢; tauto)
  rw [← List.map_append] at nPQ
  have hk := h5
  obtain ⟨k1, -, -, -⟩ := hk
  by_cases hAB' : A = B
  · subst hAB'
    have hρ : ρB = !ρA := by cases ρA <;> cases ρB <;> simp at hAB ⊢
    subst hρ
    obtain ⟨M', hrun⟩ := oRunFrom_nestCap_eq σ J A.isRight n (fun t => F A (fl ρA n t)) (fun t => F A (fl (!ρA) n t))
      P Q M k (fun t ht => by congr 1; cases ρA <;> simp [fl]; omega) (fun t _ => cabF_isRight _ _ _ _)
    refine ⟨P ++ Q, M', by rw [hrun]; simp, Fr, dP ++ dQ, ?_, by simp, by simp [P, Q, F], nPQ,
      h5.rep (by omega) (by omega) fun e he => ⟨e, mPQ e he, rfl, rfl⟩⟩
    have : mergeRen A A = id := by unfold mergeRen; simp
    simp [this]
  · obtain ⟨R, M', hrun, hR1, hR2⟩ := oRunFrom_nestCap σ J A.isLeft n (fun t => F A (fl ρA n t))
      (fun t => F B (fl ρB n t)) P Q M k
      (fun t t' ht ht' e => fl_inj ht ht' (h5.cabF_inj mA mA (fl_lt ht) (fl_lt ht') e).2)
      (fun t t' ht ht' e => fl_inj ht ht' (h5.cabF_inj mB mB (fl_lt ht) (fl_lt ht') e).2)
      (fun t t' ht ht' e => hAB' (h5.cabF_inj mA mB (fl_lt ht) (fl_lt ht') e).1) (fun t _ => cabF_isLeft _ _ _ _)
    set dst := if A.isLeft then A else B
    set c := !(ρA ^^ ρB)
    let f : OKey × Bool × ℕ → OKey × Bool × ℕ := fun e => if e.1 = A then (dst, e.2.1 ^^ (if A.isLeft then false else c),
      e.2.2) else if e.1 = B then (dst, e.2.1 ^^ (if A.isLeft then c else false), e.2.2) else e
    have wd : ∀ e ∈ dP ++ dQ, (e.1 = A ∨ e.1 = B) → e.2.2 = n := fun e he hk => by
      rcases hk with hk | hk
      · exact k1 e (mPQ e he) _ mA hk
      · exact k1 e (mPQ e he) _ mB hk
    have flt : ∀ (a : Bool) {x : ℕ}, x < n → n - 1 - fl a n x = fl true n (fl a n x) := fun _ _ _ => rfl
    have hblk : ∀ e ∈ dP ++ dQ, (blk F e).map R = blk F (f e) := by
      rintro ⟨K, d, w⟩ he
      by_cases hKA : K = A
      · subst hKA
        have hw : w = n := wd _ he (Or.inl rfl)
        subst hw
        have hf : f (K, d, w) = (dst, d ^^ (if K.isLeft then false else c), w) := by simp [f]
        rw [hf]; simp only [blk, List.map_map]; apply List.map_congr_left
        intro s hs
        simp only [List.mem_range] at hs
        simp only [Function.comp]
        have ht : F K (fl d w s) = F K (fl ρA w (fl ρA w (fl d w s))) := by
          rw [fl_fl (fl_lt hs), show (ρA ^^ ρA) = false by simp]; rfl
        obtain ⟨r1, -⟩ := hR2 _ (fl_lt (d := ρA) (fl_lt (d := d) hs))
        rw [ht, r1]
        cases hL : K.isLeft
        · simp only [Bool.false_eq_true, ite_false, dst, hL]
          rw [flt _ (fl_lt hs), fl_fl (fl_lt (fl_lt hs)), fl_fl (fl_lt hs), fl_fl hs]
          congr 2; simp only [c]; cases ρA <;> cases ρB <;> cases d <;> rfl
        · simp [dst, hL, ← ht]
      by_cases hKB : K = B
      · subst hKB
        have hw : w = n := wd _ he (Or.inr rfl)
        subst hw
        have hf : f (K, d, w) = (dst, d ^^ (if A.isLeft then c else false), w) := by simp [f, hKA]
        rw [hf]; simp only [blk, List.map_map]; apply List.map_congr_left
        intro s hs
        simp only [List.mem_range] at hs
        simp only [Function.comp]
        have hs' : fl ρB w (fl d w s) < w := fl_lt (fl_lt hs)
        have ht : F K (fl d w s) = F K (fl ρB w (w - 1 - (w - 1 - fl ρB w (fl d w s)))) := by
          rw [show w - 1 - (w - 1 - fl ρB w (fl d w s)) = fl ρB w (fl d w s) by omega, fl_fl (fl_lt hs),
            show (ρB ^^ ρB) = false by simp]; rfl
        obtain ⟨-, r2⟩ := hR2 (w - 1 - fl ρB w (fl d w s)) (by omega)
        rw [ht, r2]
        cases hL : A.isLeft
        · simp only [Bool.false_eq_true, ite_false, dst, hL]
          rw [show w - 1 - (w - 1 - fl ρB w (fl d w s)) = fl ρB w (fl d w s) by omega, fl_fl (fl_lt hs),
            show (ρB ^^ ρB) = false by simp]; simp [fl]
        · simp only [ite_true, dst, hL]
          rw [flt _ (fl_lt hs), fl_fl (fl_lt (fl_lt hs)), fl_fl (fl_lt hs), fl_fl hs]
          congr 2; simp only [c]; cases ρA <;> cases ρB <;> cases d <;> rfl
      · have hf : f (K, d, w) = (K, d, w) := by simp [f, hKA, hKB]
        rw [hf]; simp only [blk, List.map_map]; apply List.map_congr_left
        intro s hs
        simp only [List.mem_range] at hs
        simp only [Function.comp]
        refine hR1 _ fun t ht => ⟨fun e => hKA ?_, fun e => hKB ?_⟩
        · exact (h5.cabF_inj (mPQ _ he) mA (fl_lt hs) (fl_lt ht) e).1
        · exact (h5.cabF_inj (mPQ _ he) mB (fl_lt hs) (fl_lt ht) e).1
    refine ⟨((dP ++ dQ).map (blk F)).flatten.map R, M', ?_, Fr, (dP ++ dQ).map f, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrun]; simp [hAB', P, Q, List.map_flatten, List.map_map]
    · rw [List.map_map, List.map_map]; apply List.map_congr_left
      rintro ⟨K, d, w⟩ he
      simp only [Function.comp, f]
      by_cases hKA : K = A
      · subst hKA; simp [mergeRen_self _ _ hAB', dst]
      by_cases hKB : K = B
      · subst hKB; simp only [hKA, ite_false, ite_true, mergeRen_right, mergeRen_self _ _ hAB', dst]
      · simp [hKA, hKB, mergeRen_fix hKA hKB]
    · rw [List.map_map]; apply List.map_congr_left; intro e he; simp only [Function.comp, f]; split_ifs <;> rfl
    · rw [List.map_flatten, List.map_map]; congr 1; rw [List.map_map]
      exact List.map_congr_left fun e he => by simpa [Function.comp] using hblk e he
    · have hB' : (B, ρB) ∉ (dP ++ dQ).map (fun e => (e.1, e.2.1)) := by
        rw [List.map_append]; exact nB
      convert nodup_merge hAB' nPQ nA hB' A.isLeft using 1
      rw [List.map_map, List.map_map]; apply List.map_congr_left; intro e _
      simp only [Function.comp, f, dst, c]; split_ifs <;> rfl
    · refine h5.rep (by omega) (by omega) fun e' he' => ?_
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
      simp only [f]
      by_cases hKA : e.1 = A
      · refine ⟨if A.isLeft then (A, ρA, n) else (B, ρB, n), by split_ifs <;> assumption, ?_⟩
        rw [ite_pos' hKA]; simp only [dst, wd e he (Or.inl hKA)]; split_ifs <;> exact ⟨rfl, rfl⟩
      by_cases hKB : e.1 = B
      · refine ⟨if A.isLeft then (A, ρA, n) else (B, ρB, n), by split_ifs <;> assumption, ?_⟩
        rw [ite_neg' hKA, ite_pos' hKB]; simp only [dst, wd e he (Or.inr hKB)]; split_ifs <;> exact ⟨rfl, rfl⟩
      · exact ⟨e, mPQ e he, by rw [ite_neg' hKA, ite_neg' hKB]; exact ⟨rfl, rfl⟩⟩

/-- Non-vacuity: a band of width two closed on itself (two nested cups, then two nested caps) is two loops. -/
example : (oRunFrom capBox 0 ((nestCapW 0 2).map SGen.toBGen ++ (nestCupW 0 2).map SGen.toBGen) ⟨[], [], 0⟩).map
    (·.loops) = some 2 := by decide

end Lightlike.TemperleyLieb
