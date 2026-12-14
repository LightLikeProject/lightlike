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
    (k : ℕ), (∀ t t', t < n → t' < n → α t = α t' → t = t') →
    (∀ t t', t < n → t' < n → β t = β t' → t = t') → (∀ t t', t < n → t' < n → α t ≠ β t') →
    (∀ t < n, (α t).isLeft = lam) →
    ∃ R, (∀ M : List ((ℕ × ℕ) × OKey), oRunFrom σ J ((nestCapW P.length n).map SGen.toBGen)
        ⟨P ++ (List.range n).map α ++ (List.range n).map β ++ Q, M, k⟩ =
          some ⟨(P ++ Q).map R, M.map fun d => (d.1, R d.2), k⟩) ∧
      (∀ z, (∀ t < n, z ≠ α t ∧ z ≠ β t) → R z = z) ∧
      ∀ t < n, R (α t) = (if lam then α t else β (n - 1 - t)) ∧ R (β (n - 1 - t)) = (if lam then α t else β (n - 1 - t))
  | 0, α, β, P, Q, k, _, _, _, _ => ⟨id, fun M => by simp [nestCapW, oRunFrom], fun _ _ => rfl, fun t ht => by omega⟩
  | n + 1, α, β, P, Q, k, hα, hβ, hαβ, hl => by
    set m := mergeRen (α n) (β 0) with hmdef
    have hfa : ∀ t < n, m (α t) = α t := fun t ht =>
      mergeRen_fix (fun h => by have := hα t n (by omega) (by omega) h; omega) (hαβ t 0 (by omega) (by omega))
    have hfb : ∀ t < n, m (β (t + 1)) = β (t + 1) := fun t ht =>
      mergeRen_fix (fun h => hαβ n (t + 1) (by omega) (by omega) h.symm)
        (fun h => by have := hβ (t + 1) 0 (by omega) (by omega) h; omega)
    obtain ⟨R', hrun', hR1, hR2⟩ := oRunFrom_nestCap σ (J + 1) lam n α (fun t => β (t + 1)) (P.map m) (Q.map m)
      k (fun t t' ht ht' => hα t t' (by omega) (by omega))
      (fun t t' ht ht' h => by have := hβ _ _ (by omega) (by omega) h; omega)
      (fun t t' ht ht' => hαβ t _ (by omega) (by omega)) (fun t ht => hl t (by omega))
    refine ⟨R' ∘ m, fun M => ?_, fun z hz => ?_, fun t ht => ?_⟩
    · have hrun := hrun' (M.map fun d => (d.1, m d.2))
      have hne : α n ≠ β 0 := hαβ n 0 (by omega) (by omega)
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
    oRunFrom σ J ((nestCapW P.length n).map SGen.toBGen)
        ⟨P ++ (List.range n).map α ++ (List.range n).map β ++ Q, M, k⟩ = some ⟨P ++ Q, M, k + if rt then n else 0⟩
  | 0, α, β, P, Q, M, k, _, _ => by simp [nestCapW, oRunFrom]
  | n + 1, α, β, P, Q, M, k, heq, hr => by
    have hab : α n = β 0 := by simpa using heq n (by omega)
    have hrun := oRunFrom_nestCap_eq σ (J + 1) rt n α (fun t => β (t + 1)) P Q
      M (k + if rt then 1 else 0)
      (fun t ht => by rw [heq t (by omega)]; congr 1; omega) (fun t ht => hr t (by omega))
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

/-- The strand marks of a marked band port `(P, K, φ, w)`: port `P`, key `K` of its class, direction `φ` and width `w`.
They are the strands of the port, keyed by the cabling of the class; an output port (`isOut`) reads its strands the
other way. -/
def pblk (pws : ℕ → List ℕ) (isOut : ℕ × ℕ → Bool) (F : OKey → ℕ → OKey) (e : (ℕ × ℕ) × OKey × Bool × ℕ) :
    List ((ℕ × ℕ) × OKey) :=
  ((List.range e.2.2.2).map fun s => (e.1.1, ((pws e.1.1).take e.1.2).sum + s)).zip
    (blk F (e.2.1, e.2.2.1 ^^ isOut e.1, e.2.2.2))

/-- **The cabling invariant with marks**: `Cab` together with the marked band ports `pm`. The band marks are their
ports with their keys, and the strand marks are their cabling. A marked port enters the orientation and the key
conditions like an open band, so the two endpoints of one class (open bands or ports) have opposite directions. -/
def CabM (pws : ℕ → List ℕ) (nm : ℕ → ℕ) (isOut : ℕ × ℕ → Bool) (ws : List ℕ) (E₁ E : List OKey)
    (M₁ M : List ((ℕ × ℕ) × OKey)) (m J : ℕ) : Prop :=
  ∃ (Fr : ℕ → ℕ → ℕ) (ds : List (OKey × Bool × ℕ)) (pm : List ((ℕ × ℕ) × OKey × Bool × ℕ)),
    ds.map (·.1) = E₁ ∧ ds.map (·.2.2) = ws ∧ E = (ds.map (blk (cabF pws Fr))).flatten ∧
    M₁ = pm.map (fun e => (e.1, e.2.1)) ∧ M = (pm.map (pblk pws isOut (cabF pws Fr))).flatten ∧
    ((ds ++ pm.map (·.2)).map fun e => (e.1, e.2.1)).Nodup ∧ KeyOK pws nm Fr m J (ds ++ pm.map (·.2)) ∧
    (pm.map (·.1)).Nodup ∧ ∀ e ∈ pm, e.2.2.2 = (pws e.1.1).getD e.1.2 0 ∧ ∃ j < m, nm j = e.1.1

lemma Cab.cabM {pws : ℕ → List ℕ} {nm : ℕ → ℕ} {ws : List ℕ} {E₁ E : List OKey} {m J : ℕ}
    (h : Cab pws nm ws E₁ E m J) (isOut : ℕ × ℕ → Bool) : CabM pws nm isOut ws E₁ E [] [] m J := by
  obtain ⟨Fr, ds, h1, h2, h3, h4, h5⟩ := h
  exact ⟨Fr, ds, [], h1, h2, h3, rfl, rfl, by simpa using h4, by simpa using h5, List.nodup_nil, by simp⟩

lemma CabM.cab {pws : ℕ → List ℕ} {nm : ℕ → ℕ} {isOut : ℕ × ℕ → Bool} {ws : List ℕ} {E₁ E : List OKey}
    {M₁ M : List ((ℕ × ℕ) × OKey)} {m J : ℕ} (h : CabM pws nm isOut ws E₁ E M₁ M m J) : Cab pws nm ws E₁ E m J := by
  obtain ⟨Fr, ds, pm, h1, h2, h3, -, -, h4, h5, -⟩ := h
  exact ⟨Fr, ds, h1, h2, h3, List.Nodup.sublist (by rw [List.map_append]; exact List.sublist_append_left _ _) h4,
    h5.rep le_rfl le_rfl fun e he => ⟨e, List.mem_append_left _ he, rfl, rfl⟩⟩

lemma nodup_ins2 {β : Type*} {L R : List β} {a b : β} (hab : a ≠ b) (ha : a ∉ L ++ R) (hb : b ∉ L ++ R)
    (h : (L ++ R).Nodup) : (L ++ a :: b :: R).Nodup := by
  rw [List.nodup_middle, List.nodup_cons, List.nodup_middle, List.nodup_cons]
  refine ⟨?_, hb, h⟩
  simp only [List.mem_append, List.mem_cons, not_or] at ha ⊢; exact ⟨ha.1, hab, ha.2⟩

/-- **A band cup** is `n` nested strand cups; the marks stay. -/
lemma CabM.cup {pws : ℕ → List ℕ} {nm : ℕ → ℕ} {isOut : ℕ × ℕ → Bool} {ws : List ℕ} {E₁ E : List OKey}
    {M₁ M : List ((ℕ × ℕ) × OKey)} {m J : ℕ} (h : CabM pws nm isOut ws E₁ E M₁ M m J) {i : ℕ} (hi : i ≤ ws.length)
    (n : ℕ) :
    CabM pws nm isOut (ws.take i ++ [n, n] ++ ws.drop i) (E₁.take i ++ [.inr m, .inr m] ++ E₁.drop i)
      (E.take (ws.take i).sum ++ (List.range n).map (fun t => .inr (J + t)) ++
        ((List.range n).map (fun t => .inr (J + t))).reverse ++ E.drop (ws.take i).sum) M₁ M (m + 1) (J + n) := by
  obtain ⟨Fr, ds, pm, h1, h2, h3, h6, h7, h4, h5, h8, h9⟩ := h
  set X := pm.map (·.2)
  have hold : ∀ e ∈ ds ++ X, ∀ j, e.1 = .inr j → j < m := fun e he j hj => (h5.2.2.1 e he j hj).1
  let Fr' : ℕ → ℕ → ℕ := fun j s => if j = m then J + s else Fr j s
  have hK : ∀ e ∈ ds ++ X, cabF pws Fr' e.1 = cabF pws Fr e.1 := by
    rintro ⟨⟨b, p⟩ | j, d, n'⟩ he
    · rfl
    · have := hold _ he j rfl; funext s; simp only [cabF, Fr', ite_neg' (show j ≠ m by omega)]
  have hF : ∀ e ∈ ds, blk (cabF pws Fr') e = blk (cabF pws Fr) e := fun e he => by
    simp only [blk]; rw [hK e (List.mem_append_left _ he)]
  have hn : ∀ e ∈ ds ++ X, e.1 ≠ .inr m := fun e he hk => by have := hold e he m hk; omega
  refine ⟨Fr', ds.take i ++ [(.inr m, false, n), (.inr m, true, n)] ++ ds.drop i, pm, ?_, ?_, ?_, h6, ?_, ?_, ?_, h8,
    fun e he => ⟨(h9 e he).1, let ⟨j, hj, hb⟩ := (h9 e he).2; ⟨j, by omega, hb⟩⟩⟩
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
  · rw [h7]; congr 1; apply List.map_congr_left; intro e he
    simp only [pblk, blk]; rw [hK e.2 (List.mem_append_right _ (List.mem_map_of_mem he))]
  · have e : ((ds.take i ++ [((.inr m : OKey), false, n), (.inr m, true, n)] ++ ds.drop i) ++ X).map
        (fun e => (e.1, e.2.1)) = (ds.take i).map (fun e => (e.1, e.2.1)) ++ ((.inr m : OKey), false) ::
          ((.inr m : OKey), true) :: ((ds.drop i).map (fun e => (e.1, e.2.1)) ++ X.map fun e => (e.1, e.2.1)) := by
      simp
    have e' : (ds.take i).map (fun e => (e.1, e.2.1)) ++ ((ds.drop i).map (fun e => (e.1, e.2.1)) ++
        X.map fun e => (e.1, e.2.1)) = (ds ++ X).map fun e => (e.1, e.2.1) := by
      rw [← List.append_assoc, ← List.map_append, List.take_append_drop, List.map_append]
    rw [e]
    have hm : ∀ b : Bool, ((.inr m : OKey), b) ∉ (ds ++ X).map fun e => (e.1, e.2.1) := fun b hb => by
      obtain ⟨e, he, hb⟩ := List.mem_map.1 hb; exact hn e he (congrArg Prod.fst hb)
    exact nodup_ins2 (by simp) (e' ▸ hm false) (e' ▸ hm true) (e' ▸ h4)
  · obtain ⟨k1, k2, k3, k4⟩ := h5
    have hnew : ∀ e ∈ (ds.take i ++ [(.inr m, false, n), (.inr m, true, n)] ++ ds.drop i) ++ X,
        e ∈ ds ++ X ∨ (e.1 = .inr m ∧ e.2.2 = n) := fun e he => by
      rcases List.mem_append.1 he with he | he
      · exact ((mem_window he).imp_left (List.mem_append_left _)).imp_right fun h => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> simp
      · exact Or.inl (List.mem_append_right _ he)
    have hFr : ∀ e ∈ ds ++ X, ∀ j, e.1 = .inr j → Fr' j = Fr j := fun e he j hj => by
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

lemma Cab.cup {pws : ℕ → List ℕ} {nm : ℕ → ℕ} {ws : List ℕ} {E₁ E : List OKey} {m J : ℕ}
    (h : Cab pws nm ws E₁ E m J) {i : ℕ} (hi : i ≤ ws.length) (n : ℕ) :
    Cab pws nm (ws.take i ++ [n, n] ++ ws.drop i) (E₁.take i ++ [.inr m, .inr m] ++ E₁.drop i)
      (E.take (ws.take i).sum ++ (List.range n).map (fun t => .inr (J + t)) ++
        ((List.range n).map (fun t => .inr (J + t))).reverse ++ E.drop (ws.take i).sum) (m + 1) (J + n) :=
  ((h.cabM fun _ => false).cup hi n).cab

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
the renamed class turning their direction when needed; the marks of both levels are renamed alike, the strand marks
by one renaming `R` of the strand keys. -/
lemma CabM.cap {pws : ℕ → List ℕ} {nm : ℕ → ℕ} {isOut : ℕ × ℕ → Bool} {ws : List ℕ} {E₁ E : List OKey}
    {M₁ M : List ((ℕ × ℕ) × OKey)} {m J : ℕ} (h : CabM pws nm isOut ws E₁ E M₁ M m J) {p : ℕ}
    (hp : p + 1 < ws.length) (hw : ws.getD p 0 = ws.getD (p + 1) 0) (σ : BoxSpec) (k : ℕ) :
    ∃ (E' : List OKey) (R : OKey → OKey), (∀ M₀ : List ((ℕ × ℕ) × OKey),
      oRunFrom σ J ((nestCapW (ws.take p).sum (ws.getD p 0)).map SGen.toBGen) ⟨E, M₀, k⟩ =
      some ⟨E', M₀.map (fun d => (d.1, R d.2)), k + if E₁.getD p (.inr 0) = E₁.getD (p + 1) (.inr 0) ∧
        (E₁.getD p (.inr 0)).isRight then ws.getD p 0 else 0⟩) ∧
      CabM pws nm isOut (ws.take p ++ ws.drop (p + 2))
        ((E₁.take p ++ E₁.drop (p + 2)).map (mergeRen (E₁.getD p (.inr 0)) (E₁.getD (p + 1) (.inr 0)))) E'
        (M₁.map fun d => (d.1, mergeRen (E₁.getD p (.inr 0)) (E₁.getD (p + 1) (.inr 0)) d.2))
        (M.map fun d => (d.1, R d.2)) (m + 1) (J + ws.getD p 0) := by
  obtain ⟨Fr, ds, pm, h1, h2, h3, h6, h7, h4, h5, h8, h9⟩ := h
  set X := pm.map (·.2)
  have hl : p + 1 < ds.length := by rw [← List.length_map (f := (·.2.2)), h2]; exact hp
  obtain ⟨dP, ⟨A, ρA, n⟩, ⟨B, ρB, n'⟩, dQ, rfl, hP⟩ : ∃ dP eA eB dQ, ds = dP ++ eA :: eB :: dQ ∧ dP.length = p :=
    ⟨_, _, _, _, split2 ds hl, by simp; omega⟩
  subst h1 h2 hP h6 h7
  set F := cabF pws Fr
  have mA : (A, ρA, n) ∈ (dP ++ (A, ρA, n) :: (B, ρB, n') :: dQ) ++ X := by simp
  have mB : (B, ρB, n') ∈ (dP ++ (A, ρA, n) :: (B, ρB, n') :: dQ) ++ X := by simp
  have mPQ : ∀ e ∈ (dP ++ dQ) ++ X, e ∈ (dP ++ (A, ρA, n) :: (B, ρB, n') :: dQ) ++ X := fun e he => by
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
  simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append] at nd
  obtain ⟨nA, nd⟩ := List.nodup_cons.1 (List.nodup_middle.1 nd)
  obtain ⟨nB, nPQ⟩ := List.nodup_cons.1 (List.nodup_middle.1 nd)
  have hAB : ((A, ρA) : OKey × Bool) ≠ (B, ρB) := fun e => nA (by simp [e])
  replace nA : (A, ρA) ∉ ((dP ++ dQ) ++ X).map (fun e => (e.1, e.2.1)) := fun h => nA (by simp at h ⊢; tauto)
  replace nB : (B, ρB) ∉ ((dP ++ dQ) ++ X).map (fun e => (e.1, e.2.1)) := fun h => nB (by simp at h ⊢; tauto)
  rw [← List.map_append, ← List.map_append, ← List.append_assoc] at nPQ
  have hk := h5
  obtain ⟨k1, -, -, -⟩ := hk
  by_cases hAB' : A = B
  · subst hAB'
    have hρ : ρB = !ρA := by cases ρA <;> cases ρB <;> simp at hAB ⊢
    subst hρ
    have hrun := fun M₀ => oRunFrom_nestCap_eq σ J A.isRight n (fun t => F A (fl ρA n t))
      (fun t => F A (fl (!ρA) n t)) P Q M₀ k (fun t ht => by congr 1; cases ρA <;> simp [fl]; omega)
      (fun t _ => cabF_isRight _ _ _ _)
    have : mergeRen A A = id := by unfold mergeRen; simp
    refine ⟨P ++ Q, id, fun M₀ => by rw [hrun]; simp, Fr, dP ++ dQ, pm, ?_, by simp, by simp [P, Q, F], by simp [this],
      by simp [F], nPQ, h5.rep (by omega) (by omega) fun e he => ⟨e, mPQ e he, rfl, rfl⟩, h8,
      fun e he => ⟨(h9 e he).1, let ⟨j, hj, hb⟩ := (h9 e he).2; ⟨j, by omega, hb⟩⟩⟩
    simp [this]
  · obtain ⟨R, hrun, hR1, hR2⟩ := oRunFrom_nestCap σ J A.isLeft n (fun t => F A (fl ρA n t))
      (fun t => F B (fl ρB n t)) P Q k
      (fun t t' ht ht' e => fl_inj ht ht' (h5.cabF_inj mA mA (fl_lt ht) (fl_lt ht') e).2)
      (fun t t' ht ht' e => fl_inj ht ht' (h5.cabF_inj mB mB (fl_lt ht) (fl_lt ht') e).2)
      (fun t t' ht ht' e => hAB' (h5.cabF_inj mA mB (fl_lt ht) (fl_lt ht') e).1) (fun t _ => cabF_isLeft _ _ _ _)
    set dst := if A.isLeft then A else B
    set c := !(ρA ^^ ρB)
    let f : OKey × Bool × ℕ → OKey × Bool × ℕ := fun e => if e.1 = A then (dst, e.2.1 ^^ (if A.isLeft then false else c),
      e.2.2) else if e.1 = B then (dst, e.2.1 ^^ (if A.isLeft then c else false), e.2.2) else e
    have wd : ∀ e ∈ (dP ++ dQ) ++ X, (e.1 = A ∨ e.1 = B) → e.2.2 = n := fun e he hk => by
      rcases hk with hk | hk
      · exact k1 e (mPQ e he) _ mA hk
      · exact k1 e (mPQ e he) _ mB hk
    have flt : ∀ (a : Bool) {x : ℕ}, x < n → n - 1 - fl a n x = fl true n (fl a n x) := fun _ _ _ => rfl
    have hblk : ∀ e : OKey × Bool × ℕ, (∃ d', (e.1, d', e.2.2) ∈ (dP ++ dQ) ++ X) →
        (blk F e).map R = blk F (f e) := by
      rintro ⟨K, d, w⟩ ⟨d', he⟩
      dsimp only at he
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
    have hkey : ∀ e : OKey × Bool × ℕ, mergeRen A B e.1 = (f e).1 := by
      rintro ⟨K, d, w⟩
      simp only [f]
      by_cases hKA : K = A
      · subst hKA; simp [mergeRen_self _ _ hAB', dst]
      by_cases hKB : K = B
      · subst hKB; simp only [hKA, ite_false, ite_true, mergeRen_right, mergeRen_self _ _ hAB', dst]
      · simp [hKA, hKB, mergeRen_fix hKA hKB]
    have hwd : ∀ e : OKey × Bool × ℕ, (f e).2.2 = e.2.2 := fun e => by simp only [f]; split_ifs <;> rfl
    have hfo : ∀ (K : OKey) (φ o : Bool) (w : ℕ), f (K, φ ^^ o, w) = ((f (K, φ, w)).1, (f (K, φ, w)).2.1 ^^ o, w) := by
      intro K φ o w; simp only [f]; split_ifs <;> simp only [Prod.mk.injEq, true_and] <;> cases φ <;> cases o <;> simp
    have hpb : ∀ e ∈ pm, (pblk pws isOut F e).map (fun d => (d.1, R d.2)) = pblk pws isOut F (e.1, f e.2) := by
      rintro ⟨P', K, φ, w⟩ he
      have hb := hblk (K, φ ^^ isOut P', w) ⟨φ, List.mem_append_right _ (List.mem_map_of_mem (f := (·.2)) he)⟩
      simp only [pblk, hwd]
      rw [show (fun d : (ℕ × ℕ) × OKey => (d.1, R d.2)) = Prod.map id R from rfl, ← List.zip_map_right, hb, hfo]
    refine ⟨((dP ++ dQ).map (blk F)).flatten.map R, R, fun M₀ => ?_, Fr, (dP ++ dQ).map f,
      pm.map fun e => (e.1, f e.2), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun e he => ?_⟩
    · rw [hrun]; simp [hAB', P, Q, List.map_flatten, List.map_map]
    · rw [List.map_map, List.map_map]; exact List.map_congr_left fun e _ => (hkey e).symm
    · rw [List.map_map]; exact List.map_congr_left fun e _ => hwd e
    · rw [List.map_flatten, List.map_map]; congr 1; rw [List.map_map]
      exact List.map_congr_left fun e he => by simpa [Function.comp] using hblk e ⟨e.2.1, by simpa using List.mem_append_left X he⟩
    · simp only [List.map_map]; exact List.map_congr_left fun e _ => by simp [Function.comp, hkey]
    · rw [List.map_flatten, List.map_map, List.map_map]; congr 1
      exact List.map_congr_left fun e he => hpb e he
    · have hX : (pm.map fun e => (e.1, f e.2)).map (·.2) = X.map f := by simp [X, Function.comp_def]
      rw [hX, ← List.map_append]
      convert nodup_merge hAB' nPQ nA nB A.isLeft using 1
      rw [List.map_map, List.map_map]; apply List.map_congr_left; intro e _
      simp only [Function.comp, f, dst, c]; split_ifs <;> rfl
    · have hX : (pm.map fun e => (e.1, f e.2)).map (·.2) = X.map f := by simp [X, Function.comp_def]
      rw [hX, ← List.map_append]
      refine h5.rep (by omega) (by omega) fun e' he' => ?_
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
      simp only [f]
      by_cases hKA : e.1 = A
      · refine ⟨if A.isLeft then (A, ρA, n) else (B, ρB, n), by split_ifs <;> assumption, ?_⟩
        rw [ite_pos' hKA]; simp only [dst, wd e he (Or.inl hKA)]; split_ifs <;> exact ⟨rfl, rfl⟩
      by_cases hKB : e.1 = B
      · refine ⟨if A.isLeft then (A, ρA, n) else (B, ρB, n), by split_ifs <;> assumption, ?_⟩
        rw [ite_neg' hKA, ite_pos' hKB]; simp only [dst, wd e he (Or.inr hKB)]; split_ifs <;> exact ⟨rfl, rfl⟩
      · exact ⟨e, mPQ e he, by rw [ite_neg' hKA, ite_neg' hKB]; exact ⟨rfl, rfl⟩⟩
    · simpa [Function.comp_def] using h8
    · obtain ⟨e, he', rfl⟩ := List.mem_map.1 he
      obtain ⟨h9a, j, hj, hb⟩ := h9 e he'
      exact ⟨by rw [hwd]; exact h9a, j, by omega, hb⟩

lemma Cab.cap {pws : ℕ → List ℕ} {nm : ℕ → ℕ} {ws : List ℕ} {E₁ E : List OKey} {m J : ℕ}
    (h : Cab pws nm ws E₁ E m J) {p : ℕ} (hp : p + 1 < ws.length) (hw : ws.getD p 0 = ws.getD (p + 1) 0)
    (σ : BoxSpec) (M : List ((ℕ × ℕ) × OKey)) (k : ℕ) :
    ∃ E' M', oRunFrom σ J ((nestCapW (ws.take p).sum (ws.getD p 0)).map SGen.toBGen) ⟨E, M, k⟩ =
      some ⟨E', M', k + if E₁.getD p (.inr 0) = E₁.getD (p + 1) (.inr 0) ∧ (E₁.getD p (.inr 0)).isRight
        then ws.getD p 0 else 0⟩ ∧
      Cab pws nm (ws.take p ++ ws.drop (p + 2))
        ((E₁.take p ++ E₁.drop (p + 2)).map (mergeRen (E₁.getD p (.inr 0)) (E₁.getD (p + 1) (.inr 0)))) E'
        (m + 1) (J + ws.getD p 0) := by
  obtain ⟨E', R, hrun, hc⟩ := (h.cabM fun _ => false).cap hp hw σ k
  exact ⟨E', _, hrun M, hc.cab⟩

/-- Non-vacuity of the marks: an open band of width two whose class is a marked input port; its strands meet the port's
strands the other way round. -/
example : CabM (fun _ => [2]) id (fun _ => false) [2] [.inl (0, 0)] [.inl (0, 0), .inl (0, 1)] [((0, 0), .inl (0, 0))]
    [((0, 0), .inl (0, 1)), ((0, 1), .inl (0, 0))] 1 0 :=
  ⟨fun _ _ => 0, [(.inl (0, 0), false, 2)], [((0, 0), .inl (0, 0), true, 2)], by
    simp [KeyOK, pblk, blk, cabF, fl, List.range_succ]⟩

/-- Non-vacuity: a band of width two closed on itself (two nested cups, then two nested caps) is two loops. -/
example : (oRunFrom capBox 0 ((nestCapW 0 2).map SGen.toBGen ++ (nestCupW 0 2).map SGen.toBGen) ⟨[], [], 0⟩).map
    (·.loops) = some 2 := by decide

/-! ### The box step -/

/-- The default open band. -/
abbrev dfb : OKey × Bool × ℕ := (.inr 0, false, 0)

/-- The last of the first `t` open bands `D` with the key `K`. -/
def bkIdx (D : List (OKey × Bool × ℕ)) (K : OKey) : ℕ → Option ℕ
  | 0 => none
  | t + 1 => if (D.getD t dfb).1 = K then some t else bkIdx D K t

lemma bkIdx_spec (D : List (OKey × Bool × ℕ)) (K : OKey) : ∀ t c, bkIdx D K t = some c → c < t ∧ (D.getD c dfb).1 = K
  | 0, c, h => by simp [bkIdx] at h
  | t + 1, c, h => by
    simp only [bkIdx] at h
    split_ifs at h with h1
    · cases h; exact ⟨by omega, h1⟩
    · obtain ⟨a, b⟩ := bkIdx_spec D K t c h; exact ⟨by omega, b⟩

/-- An entry of the cabling. -/
lemma getD_flatten_blk (F : OKey → ℕ → OKey) (ds : List (OKey × Bool × ℕ)) {c s : ℕ} (hc : c < ds.length)
    (hs : s < (ds.getD c dfb).2.2) :
    (ds.map (blk F)).flatten.getD (((ds.map (·.2.2)).take c).sum + s) (.inr 0) =
      F (ds.getD c dfb).1 (fl (ds.getD c dfb).2.1 (ds.getD c dfb).2.2 s) := by
  have hd : ∀ (l : List OKey) a s, l.getD (a + s) (.inr 0) = (l.drop a).getD s (.inr 0) := by
    intro l a s; simp [List.getD_eq_getElem?_getD]
  rw [hd, ← flatten_blk_length F, List.drop_sum_flatten, List.drop_eq_getElem_cons (by simpa using hc)]
  rw [List.getD_eq_getElem _ _ hc] at hs ⊢
  simp only [List.getElem_map, List.flatten_cons]
  rw [List.getD_append _ _ _ _ (by simpa [blk] using hs)]
  simp [blk, List.getD_eq_getElem?_getD, hs]

/-- Consecutive ranges of numbers. -/
lemma flatten_ranges {β : Type*} (ws : List ℕ) : ∀ f : ℕ → β, ((List.range ws.length).map fun u =>
    (List.range (ws.getD u 0)).map fun s => f ((ws.take u).sum + s)).flatten = (List.range ws.sum).map f := by
  induction ws with
  | nil => simp
  | cons w0 ws ih =>
    intro f
    rw [List.length_cons, List.range_succ_eq_map, List.sum_cons, List.range_add]
    simp only [List.map_cons, List.flatten_cons, List.getD_cons_zero, List.take_zero, List.sum_nil, zero_add,
      List.map_map, Function.comp_def, List.getD_cons_succ, List.take_succ_cons, List.sum_cons]
    have := ih (fun x => f (w0 + x))
    simp only [Nat.add_assoc] at this ⊢
    rw [this]; simp [Function.comp_def]

/-- Keys represented by keys of `ds` or new ports of the box `b` keep what `ds` says. -/
lemma KeyOK.rep_box {pws : ℕ → List ℕ} {nm : ℕ → ℕ} {Fr : ℕ → ℕ → ℕ} {m J : ℕ} {ds ds' : List (OKey × Bool × ℕ)}
    (h : KeyOK pws nm Fr m J ds) {J' : ℕ} (hJ : J ≤ J') {b : ℕ} (hbm : nm m = b)
    (hfr : ∀ e ∈ ds, ∀ x, e.1 ≠ .inl (b, x))
    (hr : ∀ e' ∈ ds', (∃ e ∈ ds, e.1 = e'.1 ∧ e.2.2 = e'.2.2) ∨ ∃ x, e'.1 = .inl (b, x) ∧ e'.2.2 = (pws b).getD x 0) :
    KeyOK pws nm Fr (m + 1) J' ds' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun e₁ m₁ e₂ m₂ hk => ?_, fun e m₁ b' p hk => ?_, fun e m₁ j hk => ?_,
    fun e₁ m₁ e₂ m₂ j j' hk hk' s hs s' hs' hf => ?_⟩
  · rcases hr e₁ m₁ with ⟨r₁, q₁, k₁, w₁⟩ | ⟨x₁, k₁, w₁⟩ <;> rcases hr e₂ m₂ with ⟨r₂, q₂, k₂, w₂⟩ | ⟨x₂, k₂, w₂⟩
    · rw [← w₁, ← w₂]; exact h1 _ q₁ _ q₂ (by rw [k₁, k₂, hk])
    · exact absurd (k₁.trans (hk.trans k₂)) (hfr _ q₁ x₂)
    · exact absurd (k₂.trans (hk.symm.trans k₁)) (hfr _ q₂ x₁)
    · rw [w₁, w₂]; rw [k₁, k₂] at hk; cases hk; rfl
  · rcases hr e m₁ with ⟨r, q, k, w⟩ | ⟨x, k, w⟩
    · obtain ⟨a, j, hj, hb⟩ := h2 r q b' p (k.trans hk); exact ⟨w ▸ a, j, by omega, hb⟩
    · rw [k] at hk; cases hk; exact ⟨w, m, by omega, hbm⟩
  · rcases hr e m₁ with ⟨r, q, k, w⟩ | ⟨x, k, w⟩
    · obtain ⟨a, c⟩ := h3 r q j (k.trans hk); exact ⟨by omega, fun s hs => by have := c s (w ▸ hs); omega⟩
    · rw [k] at hk; cases hk
  · rcases hr e₁ m₁ with ⟨r₁, q₁, k₁, w₁⟩ | ⟨x₁, k₁, -⟩
    · rcases hr e₂ m₂ with ⟨r₂, q₂, k₂, w₂⟩ | ⟨x₂, k₂, -⟩
      · exact h4 r₁ q₁ r₂ q₂ j j' (k₁.trans hk) (k₂.trans hk') s (w₁ ▸ hs) s' (w₂ ▸ hs') hf
      · rw [k₂] at hk'; cases hk'
    · rw [k₁] at hk; cases hk

/-- **A box** on the open bands `i, …, i + k₁ - 1` is the box on their strands: a class entering the box takes the
key of its last input port, its bands turned by that port's direction; the outputs are new bands of the box. Each
input port is marked with the band it closes, each output port with the class it starts. -/
lemma CabM.box {pws : ℕ → List ℕ} {nm : ℕ → ℕ} {isOut : ℕ × ℕ → Bool} {ws : List ℕ} {E₁ E : List OKey}
    {M₁ M : List ((ℕ × ℕ) × OKey)} {m J : ℕ}
    (h : CabM pws nm isOut ws E₁ E M₁ M m J) {i k₁ : ℕ} (hi : i + k₁ ≤ ws.length) {b : ℕ} (hbm : nm m = b)
    (hfresh : ∀ j < m, nm j ≠ b) (outW : List ℕ) (hpw : pws b = (ws.drop i).take k₁ ++ outW)
    (hin : ∀ t < k₁, isOut (b, t) = false) (hou : ∀ u, isOut (b, k₁ + u) = true) :
    CabM pws nm isOut (ws.take i ++ outW ++ ws.drop (i + k₁))
      ((E₁.map (ORun.boxKey E₁ b i k₁)).take i ++ (List.range outW.length).map (fun u => .inl (b, k₁ + u)) ++
        (E₁.map (ORun.boxKey E₁ b i k₁)).drop (i + k₁))
      ((E.map (ORun.boxKey E b (ws.take i).sum ((ws.drop i).take k₁).sum)).take (ws.take i).sum ++
        (List.range outW.sum).map (fun u => .inl (b, ((ws.drop i).take k₁).sum + u)) ++
        (E.map (ORun.boxKey E b (ws.take i).sum ((ws.drop i).take k₁).sum)).drop
          ((ws.take i).sum + ((ws.drop i).take k₁).sum))
      ((List.range outW.length).map (fun u => ((b, k₁ + u), .inl (b, k₁ + u))) ++
        (List.range k₁).map (fun t => ((b, t), ORun.boxKey E₁ b i k₁ (E₁.getD (i + t) (.inr 0)))) ++
        M₁.map (fun d => (d.1, ORun.boxKey E₁ b i k₁ d.2)))
      ((List.range outW.sum).map (fun u => ((b, ((ws.drop i).take k₁).sum + u), .inl (b, ((ws.drop i).take k₁).sum + u)))
        ++ (List.range ((ws.drop i).take k₁).sum).map (fun t => ((b, t), ORun.boxKey E b (ws.take i).sum
          ((ws.drop i).take k₁).sum (E.getD ((ws.take i).sum + t) (.inr 0)))) ++
        M.map (fun d => (d.1, ORun.boxKey E b (ws.take i).sum ((ws.drop i).take k₁).sum d.2))) (m + 1) (J + 1) := by
  obtain ⟨Fr, ds, pm, rfl, rfl, rfl, rfl, rfl, h4, h5, h8, h9⟩ := h
  set X := pm.map (·.2)
  simp only [List.length_map] at hi
  set F := cabF pws Fr
  set dI := (ds.drop i).take k₁ with hdI
  have hIl : dI.length = k₁ := by simp [dI]; omega
  have hI : ∀ t < k₁, dI.getD t dfb = ds.getD (i + t) dfb := fun t ht => by
    simp [dI, List.getD_eq_getElem?_getD, ht, List.getElem?_drop]
  have mI : ∀ t < k₁, dI.getD t dfb ∈ ds := fun t ht => by
    rw [hI t ht, List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have hfr : ∀ e ∈ ds ++ X, ∀ x, e.1 ≠ .inl (b, x) := fun e he x hk => by
    obtain ⟨-, j, hj, hb⟩ := h5.2.1 e he b x hk; exact hfresh j hj hb
  have hN : ((ds.map (·.2.2)).drop i).take k₁ = dI.map (·.2.2) := by simp [dI, List.map_take, List.map_drop]
  rw [hN] at hpw ⊢
  set S := ((ds.map (·.2.2)).take i).sum
  set off : ℕ → ℕ := fun c => ((dI.map (·.2.2)).take c).sum
  have hoffN : off k₁ = (dI.map (·.2.2)).sum := by simp only [off]; rw [List.take_of_length_le (by simp; omega)]
  have hoff : ∀ c ≤ k₁, S + off c = ((ds.map (·.2.2)).take (i + c)).sum := fun c hc => by
    simp only [S, off, dI, List.map_take, List.map_drop, List.take_take, Nat.min_eq_left hc, List.take_add,
      List.sum_append]
  have hoffs : ∀ t < k₁, off (t + 1) = off t + (dI.getD t dfb).2.2 := fun t ht => by
    simp only [off]; rw [sum_take_succ']; congr 1
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map, hIl]; omega), List.getD_eq_getElem _ _ (by rw [hIl]; omega)]
    simp
  have hpwc : ∀ c ≤ k₁, ((pws b).take c).sum = off c := fun c hc => by
    rw [hpw, List.take_append_of_le_length (by simp; omega)]
  have hE1 : ∀ t < k₁, (ds.map (·.1)).getD (i + t) (.inr 0) = (dI.getD t dfb).1 := fun t ht => by
    rw [hI t ht]; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases ds[i + t]? <;> rfl
  have KB : ∀ t ≤ k₁, ∀ K, ORun.boxKey (ds.map (·.1)) b i t K = (bkIdx dI K t).elim K (fun c => .inl (b, c)) := by
    intro t; induction t with
    | zero => intro _ K; rfl
    | succ t ih =>
      intro ht K
      have e := hE1 t (by omega)
      simp only [ORun.boxKey, bkIdx]
      rw [e, ih (by omega) K]
      by_cases h : (dI.getD t dfb).1 = K
      · rw [ite_pos' h.symm, ite_pos' h]; rfl
      · rw [ite_neg' (Ne.symm h), ite_neg' h]
  have W1 : ∀ t < k₁, ∀ e ∈ ds ++ X, ∀ r < e.2.2, ∀ n' ≤ (dI.getD t dfb).2.2,
      ORun.boxKey (ds.map (blk F)).flatten b S (off t + n') (F e.1 r) =
        if (dI.getD t dfb).1 = e.1 ∧ fl (dI.getD t dfb).2.1 (dI.getD t dfb).2.2 r < n'
        then .inl (b, off t + fl (dI.getD t dfb).2.1 (dI.getD t dfb).2.2 r)
        else ORun.boxKey (ds.map (blk F)).flatten b S (off t) (F e.1 r) := by
    intro t ht e he r hr n'
    induction n' with
    | zero => intro _; simp
    | succ n' ih =>
      intro hn
      obtain ⟨et, het⟩ : ∃ et, et = dI.getD t dfb := ⟨_, rfl⟩
      rw [← het] at hn ih ⊢
      have met : et ∈ ds ++ X := List.mem_append_left _ (het ▸ mI t ht)
      have hE : (ds.map (blk F)).flatten.getD (S + (off t + n')) (.inr 0) = F et.1 (fl et.2.1 et.2.2 n') := by
        rw [← Nat.add_assoc, hoff t ht.le, het, hI t ht,
          getD_flatten_blk F ds (by omega) (by rw [← hI t ht, ← het]; omega)]
      rw [show off t + (n' + 1) = off t + n' + 1 by omega]
      simp only [ORun.boxKey]
      rw [hE, ih (by omega)]
      by_cases hk : et.1 = e.1
      · have hw : e.2.2 = et.2.2 := h5.1 e he et met hk.symm
        by_cases hq : fl et.2.1 et.2.2 r = n'
        · have : F e.1 r = F et.1 (fl et.2.1 et.2.2 n') := by
            rw [hk, ← hq, fl_fl (by omega)]; simp [fl]
          simp only [this, ite_true, hk, hq, true_and]; split_ifs <;> first | rfl | omega
        · have hne : F e.1 r ≠ F et.1 (fl et.2.1 et.2.2 n') := fun h' => hq (by
            have := (h5.cabF_inj he met hr (fl_lt (by omega)) h').2
            rw [this, fl_fl (by omega)]; simp [fl])
          rw [ite_neg' hne]; simp only [hk, true_and]
          split_ifs <;> first | rfl | omega
      · have hne : F e.1 r ≠ F et.1 (fl et.2.1 et.2.2 n') := fun h' =>
          hk (h5.cabF_inj he met hr (fl_lt (by omega)) h').1.symm
        simp [hne, hk]
  have KS : ∀ t ≤ k₁, ∀ e ∈ ds ++ X, ∀ r < e.2.2, ORun.boxKey (ds.map (blk F)).flatten b S (off t) (F e.1 r) =
      (bkIdx dI e.1 t).elim (F e.1 r) (fun c => .inl (b, off c + fl (dI.getD c dfb).2.1 e.2.2 r)) := by
    intro t; induction t with
    | zero => intro _ e he r hr; rfl
    | succ t ih =>
      intro ht e he r hr
      rw [hoffs t (by omega), W1 t (by omega) e he r hr _ le_rfl, ih (by omega) e he r hr]
      simp only [bkIdx]
      by_cases hk : (dI.getD t dfb).1 = e.1
      · have hw : e.2.2 = (dI.getD t dfb).2.2 := h5.1 e he _ (List.mem_append_left _ (mI t (by omega))) hk.symm
        rw [ite_pos' ⟨hk, fl_lt (hw ▸ hr)⟩, ite_pos' hk, hw]; rfl
      · rw [ite_neg' (fun h => hk h.1), ite_neg' hk]
  let hf : OKey × Bool × ℕ → OKey × Bool × ℕ := fun e => (bkIdx dI e.1 k₁).elim e
    (fun c => (.inl (b, c), e.2.1 ^^ (dI.getD c dfb).2.1, e.2.2))
  have hfw : ∀ e, (hf e).2.2 = e.2.2 := fun e => by simp only [hf]; cases bkIdx dI e.1 k₁ <;> rfl
  have hblk : ∀ e : OKey × Bool × ℕ, (∃ d', (e.1, d', e.2.2) ∈ ds ++ X) →
      (blk F e).map (ORun.boxKey (ds.map (blk F)).flatten b S (off k₁)) = blk F (hf e) := by
    rintro ⟨K, d, w⟩ ⟨d', he⟩
    dsimp only at he
    simp only [blk, List.map_map, hf]
    cases hb : bkIdx dI K k₁ with
    | none =>
      apply List.map_congr_left; intro s hs; simp only [List.mem_range] at hs
      simp only [Function.comp, Option.elim]
      have := KS k₁ le_rfl _ he _ (fl_lt (d := d) hs); simp only at this; rw [this]; simp [hb]
    | some c =>
      have hc := (bkIdx_spec dI K k₁ c hb).1
      apply List.map_congr_left; intro s hs; simp only [List.mem_range] at hs
      simp only [Function.comp, Option.elim]
      have := KS k₁ le_rfl _ he _ (fl_lt (d := d) hs); simp only at this; rw [this]
      simp only [hb, Option.elim, F, cabF, hpwc c hc.le, fl_fl hs, Bool.xor_comm]
  set dP := ds.take i with hdP
  set dQ := ds.drop (i + k₁) with hdQ
  let outD : List (OKey × Bool × ℕ) := (List.range outW.length).map fun u => (.inl (b, k₁ + u), false, outW.getD u 0)
  have hsl : (dP ++ dQ).Sublist ds := by
    have := (List.Sublist.refl (ds.take i)).append (List.drop_sublist k₁ (ds.drop i))
    rwa [List.drop_drop, List.take_append_drop] at this
  have hsub : ∀ e ∈ dP ++ dQ, e ∈ ds := fun e he => hsl.subset he
  have hK : ∀ e, (hf e).1 = ORun.boxKey (ds.map (·.1)) b i k₁ e.1 := fun e => by
    rw [KB k₁ le_rfl]; simp only [hf]; cases bkIdx dI e.1 k₁ <;> rfl
  have hwI : ∀ c < k₁, (dI.getD c dfb).2.2 = (pws b).getD c 0 := fun c hc => by
    rw [hpw, List.getD_append _ _ _ _ (by rw [List.length_map, hIl]; exact hc),
      List.getD_eq_getElem _ _ (by rw [hIl]; exact hc), List.getD_eq_getElem _ _ (by rw [List.length_map, hIl]; exact hc)]
    simp
  have hwO : ∀ u, outW.getD u 0 = (pws b).getD (k₁ + u) 0 := fun u => by
    rw [hpw, List.getD_append_right _ _ _ _ (by simp [hIl])]; simp [hIl]
  let outP : List ((ℕ × ℕ) × OKey × Bool × ℕ) :=
    (List.range outW.length).map fun u => ((b, k₁ + u), .inl (b, k₁ + u), true, outW.getD u 0)
  let inP : List ((ℕ × ℕ) × OKey × Bool × ℕ) := (List.range k₁).map fun t => ((b, t), hf (dI.getD t dfb))
  have hinX : inP.map (·.2) = dI.map hf := by
    simp only [inP, List.map_map]
    exact List.ext_getElem (by simp [hIl]) fun n h1 h2 => by
      simp only [Function.comp, List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ (by simpa [hIl] using h1)]
  have hfo : ∀ (K : OKey) (φ o : Bool) (w : ℕ), hf (K, φ ^^ o, w) = ((hf (K, φ, w)).1, (hf (K, φ, w)).2.1 ^^ o, w) := by
    intro K φ o w; simp only [hf]; cases bkIdx dI K k₁ <;> simp only [Option.elim]
    cases φ <;> cases o <;> simp
  have zr : ∀ (w : ℕ) {α β : Type} (f : ℕ → α) (g : ℕ → β), ((List.range w).map f).zip ((List.range w).map g) =
      (List.range w).map fun s => (f s, g s) := fun w α β f g => by
    exact List.ext_getElem (by simp) fun n h1 h2 => by simp
  let outX : List (OKey × Bool × ℕ) := (List.range outW.length).map fun u => (.inl (b, k₁ + u), true, outW.getD u 0)
  have hX' : (outP ++ inP ++ pm.map fun e => (e.1, hf e.2)).map (·.2) = outX ++ dI.map hf ++ X.map hf := by
    rw [List.map_append, List.map_append, hinX]; simp [outP, outX, X, Function.comp_def]
  refine ⟨Fr, dP.map hf ++ outD ++ dQ.map hf, outP ++ inP ++ pm.map fun e => (e.1, hf e.2), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, fun e he => ?_⟩
  · simp only [List.map_append, List.map_map, ← List.map_take, ← List.map_drop, outD, dP, dQ]
    have hK' : (fun x : OKey × Bool × ℕ => x.1) ∘ hf = ORun.boxKey (ds.map (·.1)) b i k₁ ∘ fun x => x.1 :=
      funext hK
    rw [hK']; rfl
  · simp only [List.map_append, List.map_map, ← List.map_take, ← List.map_drop, outD, dP, dQ, Function.comp_def,
      hfw]
    congr 2
    exact List.ext_getElem (by simp) fun n h1 h2 => by
      simp only [List.getElem_map, List.getElem_range]; exact List.getD_eq_getElem _ _ h2
  · have hA : ∀ l : List (OKey × Bool × ℕ), l.Sublist ds → ((l.map (blk F)).flatten.map (ORun.boxKey (ds.map (blk F)).flatten b S (off k₁))) =
        ((l.map hf).map (blk F)).flatten := fun l hl => by
      rw [List.map_flatten, List.map_map, List.map_map]; congr 1
      exact List.map_congr_left fun e he => by simpa [Function.comp] using hblk e ⟨e.2.1, by simpa using List.mem_append_left X (hl.subset he)⟩
    have hO : (outD.map (blk F)).flatten = (List.range outW.sum).map fun u => .inl (b, off k₁ + u) := by
      rw [← flatten_ranges outW (fun x => (.inl (b, off k₁ + x) : OKey))]
      simp only [outD, List.map_map]; congr 1; apply List.map_congr_left; intro u hu
      simp only [List.mem_range] at hu
      simp only [Function.comp, blk, fl, Bool.false_eq_true, ite_false, F, cabF]
      apply List.map_congr_left; intro x _
      rw [hpw, show k₁ + u = (dI.map (·.2.2)).length + u by simp [hIl], List.take_length_add_append, List.sum_append,
        ← hoffN, Nat.add_assoc]
    rw [← hoffN, hoff k₁ le_rfl, ← List.map_take, ← List.map_drop, (flatten_blk_take F ds i).1,
      (flatten_blk_take F ds (i + k₁)).2, hA _ (List.take_sublist _ _), hA _ (List.drop_sublist _ _), ← hO]
    simp [dP, dQ, F]
  · simp only [List.map_append, List.map_map, outP, inP, Function.comp_def]
    congr 1; congr 1
    · exact List.map_congr_left fun t ht => by
        rw [hK, hE1 t (List.mem_range.1 ht)]
    · exact List.map_congr_left fun e _ => by rw [hK]
  · rw [← hoffN]
    simp only [List.map_append, List.flatten_append]
    have hoff' : ∀ c ≤ k₁, S + ((dI.map (·.2.2)).take c).sum = ((ds.map (·.2.2)).take (i + c)).sum := hoff
    congr 1; congr 1
    · rw [← flatten_ranges outW (fun x => ((b, off k₁ + x), (.inl (b, off k₁ + x) : OKey)))]
      simp only [outP, List.map_map]; congr 1; apply List.map_congr_left; intro u _
      have hpre : ((pws b).take (k₁ + u)).sum = off k₁ + (outW.take u).sum := by
        rw [hpw, show k₁ + u = (dI.map (·.2.2)).length + u by simp [hIl], List.take_length_add_append,
          List.sum_append, ← hoffN]
      simp only [Function.comp, pblk, blk, hou, cabF, fl, hpre, Bool.true_xor, Bool.not_true, Bool.false_eq_true,
        ite_false]
      rw [zr]; simp [Nat.add_assoc]
    · have hl : (dI.map (·.2.2)).length = k₁ := by simp [hIl]
      have := flatten_ranges (dI.map (·.2.2)) (fun v => ((b, v), ORun.boxKey (ds.map (blk F)).flatten b S
        (off k₁) ((ds.map (blk F)).flatten.getD (S + v) (.inr 0))))
      rw [← hoffN] at this
      rw [← this]; congr 1; simp only [inP, List.map_map]
      rw [hl]; apply List.map_congr_left; intro t ht; simp only [List.mem_range] at ht
      obtain ⟨et, het⟩ : ∃ et, et = dI.getD t dfb := ⟨_, rfl⟩
      have hw : (dI.map (·.2.2)).getD t 0 = et.2.2 := by
        rw [het, List.getD_eq_getElem _ _ (by simp [hIl]; omega), List.getD_eq_getElem _ _ (by omega)]; simp
      have hb' : (blk (cabF pws Fr) et).map (ORun.boxKey (ds.map (blk F)).flatten b S (off k₁)) =
          blk (cabF pws Fr) (hf et) := hblk et ⟨et.2.1, by simpa using List.mem_append_left X (het ▸ mI t ht)⟩
      simp only [Function.comp, pblk, hin t ht, Bool.xor_false, Prod.mk.eta, ← het, hpwc t ht.le, hw]
      rw [← hb', hfw]
      simp only [blk, List.map_map]
      rw [zr]
      apply List.map_congr_left; intro s hs; simp only [List.mem_range] at hs
      simp only [Function.comp, Prod.mk.injEq, true_and]
      rw [← Nat.add_assoc, hoff' t ht.le, het, hI t ht,
        getD_flatten_blk F ds (by omega) (by rw [← hI t ht, ← het]; omega)]
      exact ⟨rfl, rfl⟩
    · rw [List.map_flatten, List.map_map, List.map_map]; congr 1
      apply List.map_congr_left; rintro ⟨P', K, φ, w⟩ he
      have hb := hblk (K, φ ^^ isOut P', w) ⟨φ, List.mem_append_right _ (List.mem_map_of_mem (f := (·.2)) he)⟩
      simp only [Function.comp, pblk, hfw]
      rw [show (fun d : (ℕ × ℕ) × OKey => (d.1, ORun.boxKey (ds.map (blk F)).flatten b S (off k₁) d.2)) =
        Prod.map id (ORun.boxKey (ds.map (blk F)).flatten b S (off k₁)) from rfl, ← List.zip_map_right, hb, hfo]
  · rw [hX']
    let g : OKey × Bool → OKey × Bool := fun x => (bkIdx dI x.1 k₁).elim x
      (fun c => (.inl (b, c), x.2 ^^ (dI.getD c dfb).2.1))
    have hfr' : ∀ x ∈ (ds ++ X).map (fun e => (e.1, e.2.1)), ∀ y, x.1 ≠ .inl (b, y) := fun x hx y => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx; exact hfr e he y
    have hg : (((ds ++ X).map fun e => (e.1, e.2.1)).map g).Nodup := by
      refine h4.map_on ?_
      rintro ⟨K, d⟩ hx ⟨K', d'⟩ hy hxy
      simp only [g] at hxy
      cases hb : bkIdx dI K k₁ <;> cases hb' : bkIdx dI K' k₁ <;> simp only [hb, hb', Option.elim] at hxy
      · exact hxy
      · exact absurd (congrArg Prod.fst hxy) (hfr' _ hx _)
      · exact absurd (congrArg Prod.fst hxy).symm (hfr' _ hy _)
      · simp only [Prod.mk.injEq, Sum.inl.injEq, true_and] at hxy
        obtain ⟨rfl, hd⟩ := hxy
        have e1 := (bkIdx_spec dI K k₁ _ hb).2; have e2 := (bkIdx_spec dI K' k₁ _ hb').2
        simp only [Prod.mk.injEq]; exact ⟨e1.symm.trans e2, by simpa using hd⟩
    have e : ∀ l : List (OKey × Bool × ℕ), (l.map hf).map (fun e => (e.1, e.2.1)) =
        (l.map fun e => (e.1, e.2.1)).map g := fun l => by
      simp only [List.map_map]; apply List.map_congr_left; intro e _; simp only [Function.comp, hf, g]
      cases bkIdx dI e.1 k₁ <;> rfl
    have hds : ds = dP ++ dI ++ dQ := by
      simp only [dP, dI, dQ]; rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
    have hperm : (((dP.map hf ++ outD ++ dQ.map hf) ++ (outX ++ dI.map hf ++ X.map hf)).map
        fun e => (e.1, e.2.1)).Perm ((outD.map fun e => (e.1, e.2.1)) ++ (outX.map fun e => (e.1, e.2.1)) ++
          ((ds ++ X).map fun e => (e.1, e.2.1)).map g) := by
      rw [hds]; simp only [List.map_append, e]
      exact List.perm_iff_count.2 fun a => by simp only [List.count_append]; omega
    refine hperm.nodup_iff.2 (List.nodup_append.2 ⟨?_, hg, ?_⟩)
    · refine List.nodup_append.2 ⟨?_, ?_, ?_⟩
      · simp only [outD, List.map_map]
        exact List.Nodup.map (fun u v h => by simpa [Function.comp] using h) List.nodup_range
      · simp only [outX, List.map_map]
        exact List.Nodup.map (fun u v h => by simpa [Function.comp] using h) List.nodup_range
      · simp [outD, outX]
    · intro a ha a' ha' haa
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha'
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      obtain ⟨u, hu⟩ : ∃ u, a.1 = .inl (b, k₁ + u) := by
        rcases List.mem_append.1 ha with ha | ha
        · obtain ⟨_, hu, rfl⟩ := List.mem_map.1 ha; obtain ⟨u, -, rfl⟩ := List.mem_map.1 hu; exact ⟨u, rfl⟩
        · obtain ⟨_, hu, rfl⟩ := List.mem_map.1 ha; obtain ⟨u, -, rfl⟩ := List.mem_map.1 hu; exact ⟨u, rfl⟩
      subst haa
      simp only [g] at hu
      cases hb : bkIdx dI e.1 k₁ <;> simp only [hb, Option.elim] at hu
      · exact hfr e he _ hu
      · have := (bkIdx_spec dI e.1 k₁ _ hb).1; simp at hu; omega
  · rw [hX']
    have hrep : ∀ e ∈ ds ++ X, (∃ e0 ∈ ds ++ X, e0.1 = (hf e).1 ∧ e0.2.2 = (hf e).2.2) ∨
        ∃ x, (hf e).1 = .inl (b, x) ∧ (hf e).2.2 = (pws b).getD x 0 := fun e he => by
      cases hb : bkIdx dI e.1 k₁ with
      | none => exact Or.inl ⟨e, he, by simp [hf, hb]⟩
      | some c =>
        obtain ⟨hc, hk⟩ := bkIdx_spec dI e.1 k₁ c hb
        refine Or.inr ⟨c, by simp [hf, hb], ?_⟩
        rw [hfw, ← hwI c hc]; exact h5.1 e he _ (List.mem_append_left _ (mI c hc)) hk.symm
    have hout : ∀ e' ∈ outD ++ outX, ∃ x, e'.1 = .inl (b, x) ∧ e'.2.2 = (pws b).getD x 0 := fun e' he' => by
      rcases List.mem_append.1 he' with h | h <;> obtain ⟨u, -, rfl⟩ := List.mem_map.1 h <;> exact ⟨k₁ + u, rfl, hwO u⟩
    refine h5.rep_box (by omega) hbm hfr fun e' he' => ?_
    simp only [List.mem_append] at he'
    rcases he' with ((h | h) | h) | ((h | h) | h)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h; exact hrep e (List.mem_append_left _ (List.mem_of_mem_take he))
    · exact Or.inr (hout e' (List.mem_append_left _ h))
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h; exact hrep e (List.mem_append_left _ (List.mem_of_mem_drop he))
    · exact Or.inr (hout e' (List.mem_append_right _ h))
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
      exact hrep e (List.mem_append_left _ (List.mem_of_mem_drop (List.mem_of_mem_take he)))
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h; exact hrep e (List.mem_append_right _ he)
  · have hpo : ∀ e ∈ pm, e.1.1 ≠ b := fun e he hb => by
      obtain ⟨-, j, hj, hj'⟩ := h9 e he; exact hfresh j hj (hj'.trans hb)
    simp only [List.map_append, List.map_map, outP, inP, Function.comp_def]
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨?_, ?_, ?_⟩, by simpa [Function.comp_def] using h8, ?_⟩
    · exact List.Nodup.map (fun u v h => by simpa using h) List.nodup_range
    · exact List.Nodup.map (fun u v h => by simpa using h) List.nodup_range
    · simp only [List.mem_map, List.mem_range]; rintro _ ⟨u, -, rfl⟩ _ ⟨t, ht, rfl⟩ h; simp at h; omega
    · simp only [List.mem_append, List.mem_map, List.mem_range]
      rintro _ (⟨u, -, rfl⟩ | ⟨t, -, rfl⟩) _ ⟨e, he, rfl⟩ h <;> exact hpo e he (congrArg Prod.fst h).symm
  · rcases List.mem_append.1 he with h | h
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨u, -, rfl⟩ := List.mem_map.1 h; exact ⟨hwO u, m, by omega, hbm⟩
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
        exact ⟨by simp only; rw [hfw]; exact hwI t (List.mem_range.1 ht), m, by omega, hbm⟩
    · obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 h
      obtain ⟨a, j, hj, hb⟩ := h9 e0 he0
      exact ⟨by simp only; rw [hfw]; exact a, j, by omega, hb⟩

lemma Cab.box {pws : ℕ → List ℕ} {nm : ℕ → ℕ} {ws : List ℕ} {E₁ E : List OKey} {m J : ℕ}
    (h : Cab pws nm ws E₁ E m J) {i k₁ : ℕ} (hi : i + k₁ ≤ ws.length) {b : ℕ} (hbm : nm m = b)
    (hfresh : ∀ j < m, nm j ≠ b) (outW : List ℕ) (hpw : pws b = (ws.drop i).take k₁ ++ outW) :
    Cab pws nm (ws.take i ++ outW ++ ws.drop (i + k₁))
      ((E₁.map (ORun.boxKey E₁ b i k₁)).take i ++ (List.range outW.length).map (fun u => .inl (b, k₁ + u)) ++
        (E₁.map (ORun.boxKey E₁ b i k₁)).drop (i + k₁))
      ((E.map (ORun.boxKey E b (ws.take i).sum ((ws.drop i).take k₁).sum)).take (ws.take i).sum ++
        (List.range outW.sum).map (fun u => .inl (b, ((ws.drop i).take k₁).sum + u)) ++
        (E.map (ORun.boxKey E b (ws.take i).sum ((ws.drop i).take k₁).sum)).drop
          ((ws.take i).sum + ((ws.drop i).take k₁).sum)) (m + 1) (J + 1) :=
  ((h.cabM fun P => decide (P.1 = b ∧ k₁ ≤ P.2)).box hi hbm hfresh outW hpw (fun t ht => by simp; omega)
    (fun u => by simp)).cab

/-! ### The ports of a closed word -/

lemma lookup_of_mem {β : Type*} {d : ℕ × ℕ} {x : β} : ∀ {l : List ((ℕ × ℕ) × β)}, (l.map (·.1)).Nodup → (d, x) ∈ l →
    l.lookup d = some x
  | [], _, h => by simp at h
  | (d', x') :: l, hn, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.1 h with h | h
    · cases h; simp [List.lookup]
    · have : d ≠ d' := fun e => hn.1 ⟨_, h, e⟩
      simp only [List.lookup, beq_false_of_ne this]; exact lookup_of_mem hn.2 h

lemma pblk_eq (pws : ℕ → List ℕ) (isOut : ℕ × ℕ → Bool) (F : OKey → ℕ → OKey) (e : (ℕ × ℕ) × OKey × Bool × ℕ) :
    pblk pws isOut F e = (List.range e.2.2.2).map fun r =>
      ((e.1.1, ((pws e.1.1).take e.1.2).sum + r), F e.2.1 (fl (e.2.2.1 ^^ isOut e.1) e.2.2.2 r)) :=
  List.ext_getElem (by simp [pblk, blk]) fun n h1 h2 => by simp [pblk, blk]

lemma fl_eq_iff {a b : Bool} {n s s' : ℕ} (hs : s < n) (hs' : s' < n) :
    fl a n s = fl b n s' ↔ s' = fl (a ^^ b) n s := by
  unfold fl; cases a <;> cases b <;> simp <;> constructor <;> intro <;> omega

/-- When no band is open, the strands of the marked ports are distinct. -/
lemma CabM.nodup_closed {pws : ℕ → List ℕ} {nm : ℕ → ℕ} {isOut : ℕ × ℕ → Bool} {M₁ M : List ((ℕ × ℕ) × OKey)}
    {m J : ℕ} (h : CabM pws nm isOut [] [] [] M₁ M m J) : (M.map (·.1)).Nodup := by
  obtain ⟨Fr, ds, pm, h1, -, -, -, rfl, h4, h5, h8, h9⟩ := h
  obtain rfl : ds = [] := List.map_eq_nil_iff.1 h1
  rw [List.map_flatten, List.map_map, List.nodup_flatten]
  refine ⟨fun l hl => ?_, ?_⟩
  · obtain ⟨e, -, rfl⟩ := List.mem_map.1 hl
    simp only [Function.comp, pblk_eq, List.map_map]
    exact List.Nodup.map (fun u v h => by simpa using h) List.nodup_range
  · rw [List.pairwise_map]
    refine (List.pairwise_map.1 h8).imp_of_mem fun {e e'} he he' hne' x hx hx' => hne' ?_
    simp only [Function.comp, pblk_eq, List.map_map, List.mem_map, List.mem_range] at hx hx'
    obtain ⟨r, hr, rfl⟩ := hx; obtain ⟨r', hr', hrr⟩ := hx'
    simp only [Prod.mk.injEq] at hrr
    obtain ⟨hb, hq⟩ := hrr
    rw [(h9 e he).1] at hr; rw [(h9 e' he').1, hb] at hr'
    rw [hb] at hq
    have := (prefix_inj (pws e.1.1) hr' hr hq).1
    exact Prod.ext hb.symm this.symm

/-- **The strand ports of a closed word**: when no band is open, two strands `s`, `s'` of distinct marked band ports
`P`, `P'` have the same class exactly when the ports do, and then `s'` is `s` for an input and an output and
`w - 1 - s` for two ports of one kind (`w` the width). -/
theorem CabM.closed_lookup {pws : ℕ → List ℕ} {nm : ℕ → ℕ} {isOut : ℕ × ℕ → Bool} {M₁ M : List ((ℕ × ℕ) × OKey)}
    {m J : ℕ} (h : CabM pws nm isOut [] [] [] M₁ M m J) {P P' : ℕ × ℕ} (hP : P ∈ M₁.map (·.1))
    (hP' : P' ∈ M₁.map (·.1)) (hne : P ≠ P') {s s' : ℕ} (hs : s < (pws P.1).getD P.2 0)
    (hs' : s' < (pws P'.1).getD P'.2 0) :
    M.lookup (P.1, ((pws P.1).take P.2).sum + s) = M.lookup (P'.1, ((pws P'.1).take P'.2).sum + s') ↔
      M₁.lookup P = M₁.lookup P' ∧ s' = fl (!(isOut P ^^ isOut P')) ((pws P.1).getD P.2 0) s := by
  have hst := h.nodup_closed
  obtain ⟨Fr, ds, pm, h1, -, -, rfl, rfl, h4, h5, h8, h9⟩ := h
  obtain rfl : ds = [] := List.map_eq_nil_iff.1 h1
  simp only [List.nil_append] at h4 h5
  simp only [List.map_map, List.mem_map, Function.comp] at hP hP'
  obtain ⟨⟨Q, K, φ, w⟩, he, rfl⟩ := hP
  obtain ⟨⟨Q', K', φ', w'⟩, he', rfl⟩ := hP'
  dsimp only at hne hs hs' ⊢
  have hw : w = _ := (h9 _ he).1; have hw' : w' = _ := (h9 _ he').1
  dsimp only at hw hw'
  have hn8 : ((pm.map fun e => (e.1, e.2.1)).map (·.1)).Nodup := by simpa [List.map_map, Function.comp_def] using h8
  rw [lookup_of_mem hn8 (List.mem_map_of_mem (f := fun e => (e.1, e.2.1)) he),
    lookup_of_mem hn8 (List.mem_map_of_mem (f := fun e => (e.1, e.2.1)) he'),
    lookup_of_mem hst (List.mem_flatten.2 ⟨_, List.mem_map_of_mem he, by
      rw [pblk_eq]; exact List.mem_map.2 ⟨s, List.mem_range.2 (hw ▸ hs), rfl⟩⟩),
    lookup_of_mem hst (List.mem_flatten.2 ⟨_, List.mem_map_of_mem he', by
      rw [pblk_eq]; exact List.mem_map.2 ⟨s', List.mem_range.2 (hw' ▸ hs'), rfl⟩⟩), Option.some.injEq,
    Option.some.injEq]
  have mX : (K, φ, w) ∈ pm.map (·.2) := List.mem_map_of_mem (f := (·.2)) he
  have mX' : (K', φ', w') ∈ pm.map (·.2) := List.mem_map_of_mem (f := (·.2)) he'
  have key : K = K' → w = w' ∧ φ' = !φ := fun hK => by
    subst hK
    refine ⟨h5.1 _ mX _ mX' rfl, ?_⟩
    have := List.inj_on_of_nodup_map (f := fun e : (ℕ × ℕ) × OKey × Bool × ℕ => (e.2.1, e.2.2.1))
      (by simpa [List.map_map, Function.comp_def] using h4) he he'
    cases φ <;> cases φ' <;> first | rfl | exact absurd (congrArg (·.1) (this rfl)) hne
  constructor
  · intro hF
    obtain ⟨hK, hu⟩ := h5.cabF_inj mX mX' (fl_lt (hw ▸ hs)) (fl_lt (hw' ▸ hs')) hF
    dsimp only at hK hu
    obtain ⟨rfl, rfl⟩ := key hK
    refine ⟨hK, ?_⟩
    rw [fl_eq_iff (hw ▸ hs) (hw' ▸ hs')] at hu; rw [hu, ← hw]
    congr 1; cases φ <;> cases isOut Q <;> cases isOut Q' <;> rfl
  · rintro ⟨hK, hs'e⟩
    obtain ⟨rfl, rfl⟩ := key hK
    subst hK
    congr 1
    rw [fl_eq_iff (hw ▸ hs) (hw' ▸ hs'), hs'e, ← hw]; try dsimp only
    congr 1; cases φ <;> cases isOut Q <;> cases isOut Q' <;> rfl

/-- **Two strands of one port of a closed word** have the same class only when they are the same strand. -/
theorem CabM.closed_lookup_same {pws : ℕ → List ℕ} {nm : ℕ → ℕ} {isOut : ℕ × ℕ → Bool}
    {M₁ M : List ((ℕ × ℕ) × OKey)} {m J : ℕ} (h : CabM pws nm isOut [] [] [] M₁ M m J) {P : ℕ × ℕ}
    (hP : P ∈ M₁.map (·.1)) {s s' : ℕ} (hs : s < (pws P.1).getD P.2 0) (hs' : s' < (pws P.1).getD P.2 0) :
    M.lookup (P.1, ((pws P.1).take P.2).sum + s) = M.lookup (P.1, ((pws P.1).take P.2).sum + s') ↔ s = s' := by
  have hst := h.nodup_closed
  obtain ⟨Fr, ds, pm, h1, -, -, rfl, rfl, h4, h5, h8, h9⟩ := h
  obtain rfl : ds = [] := List.map_eq_nil_iff.1 h1
  simp only [List.nil_append] at h4 h5
  simp only [List.map_map, List.mem_map, Function.comp] at hP
  obtain ⟨⟨Q, K, φ, w⟩, he, rfl⟩ := hP
  dsimp only at hs hs' ⊢
  have hw : w = _ := (h9 _ he).1
  dsimp only at hw
  rw [lookup_of_mem hst (List.mem_flatten.2 ⟨_, List.mem_map_of_mem he, by
      rw [pblk_eq]; exact List.mem_map.2 ⟨s, List.mem_range.2 (hw ▸ hs), rfl⟩⟩),
    lookup_of_mem hst (List.mem_flatten.2 ⟨_, List.mem_map_of_mem he, by
      rw [pblk_eq]; exact List.mem_map.2 ⟨s', List.mem_range.2 (hw ▸ hs'), rfl⟩⟩), Option.some.injEq]
  have mX : (K, φ, w) ∈ pm.map (·.2) := List.mem_map_of_mem (f := (·.2)) he
  exact ⟨fun hF => fl_inj (hw ▸ hs) (hw ▸ hs') (h5.cabF_inj mX mX (fl_lt (hw ▸ hs)) (fl_lt (hw ▸ hs')) hF).2,
    fun e => by rw [e]⟩

/-- Non-vacuity of `CabM.closed_lookup`: two output ports of width two in one class with nothing open (as when a band
cap joins two outputs of a box); their strands pair in reverse, strand `0` of the first port with strand `3`, the last
strand of the second. -/
example : CabM (fun _ => [2, 2]) id (fun _ => true) [] [] [] [((0, 0), .inl (0, 0)), ((0, 1), .inl (0, 0))]
      [((0, 0), .inl (0, 1)), ((0, 1), .inl (0, 0)), ((0, 2), .inl (0, 0)), ((0, 3), .inl (0, 1))] 1 0 ∧
    ([((0, 0), .inl (0, 1)), ((0, 1), .inl (0, 0)), ((0, 2), .inl (0, 0)), ((0, 3), .inl (0, 1))] :
      List ((ℕ × ℕ) × OKey)).lookup (0, 0) = List.lookup (0, 3)
      [((0, 0), .inl (0, 1)), ((0, 1), .inl (0, 0)), ((0, 2), .inl (0, 0)), ((0, 3), .inl (0, 1))] :=
  ⟨⟨fun _ _ => 0, [], [((0, 0), .inl (0, 0), false, 2), ((0, 1), .inl (0, 0), true, 2)], by
    simp [KeyOK, pblk, blk, cabF, fl, List.range_succ]⟩, by decide⟩

/-! ### The cabling theorem -/

variable {L : Type*} [Inhabited L]

/-- The boxes of the band word, with box specs `σ₁` (one strand per band) and `σν` (`ν ℓ` strands per band `ℓ`) and
port widths `pws`: each box generator, the `j`-th, is the box `nm j` on its input bands with its output bands. -/
def BWord.CableOK (σ₁ σν : BoxSpec) (pws : ℕ → List ℕ) (ν : L → ℕ) (nm : ℕ → ℕ) : BWord L → Prop
  | [] => True
  | g :: w => BWord.CableOK σ₁ σν pws ν nm w ∧ ∀ bs, BWord.bands w = some bs → g.isBend = false →
      ∃ outL : List L, g.bands bs = some (bs.take g.pos ++ outL ++ bs.drop (g.pos + σ₁.nIn (nm w.length))) ∧
        g.pos + σ₁.nIn (nm w.length) ≤ bs.length ∧ σ₁.nOut (nm w.length) = outL.length ∧
        pws (nm w.length) = ((bs.drop g.pos).take (σ₁.nIn (nm w.length))).map ν ++ outL.map ν ∧
        σν.nIn (nm w.length) = (((bs.drop g.pos).take (σ₁.nIn (nm w.length))).map ν).sum ∧
        σν.nOut (nm w.length) = (outL.map ν).sum

/-- The loops of a band word weighted by width: each band loop closed by a cap of the band level counts `ν` of its
label. -/
def bLoops (σ₁ : BoxSpec) (ν : L → ℕ) (nm : ℕ → ℕ) : BWord L → ℕ
  | [] => 0
  | g :: w => bLoops σ₁ ν nm w + match g, oRun σ₁ (BWord.toBox (fun _ => 1) nm w), BWord.bands w with
    | .cap i, some o, some bs => if o.ends.getD i (.inr 0) = o.ends.getD (i + 1) (.inr 0) ∧
        (o.ends.getD i (.inr 0)).isRight then ν (bs.getD i default) else 0
    | _, _, _ => 0

lemma nestCupW_length (l : ℕ) : ∀ n, (nestCupW l n).length = n
  | 0 => rfl
  | n + 1 => by simp [nestCupW, nestCupW_length l n]

lemma nestCapW_length (l : ℕ) : ∀ n, (nestCapW l n).length = n
  | 0 => rfl
  | n + 1 => by simp [nestCapW, nestCapW_length l n]

lemma sum_take_le_sum (ws : List ℕ) (i : ℕ) : (ws.take i).sum ≤ ws.sum := by
  have := List.sum_take_add_sum_drop ws i; omega

lemma toBox_one_length (nm : ℕ → ℕ) : ∀ w : BWord L, (BWord.toBox (fun _ => 1) nm w).length = w.length
  | [] => rfl
  | g :: w => by
    cases g <;> simp [BWord.toBox, BGenB.isBend, BGenB.bendW, nestCupW, nestCapW, toBox_one_length nm w]

/-- **The cabling of the wiring run**: the run of the strand level is the cabling of the run of the band level, and
its loops are the band loops weighted by width. -/
theorem oRun_cable (σ₁ σν : BoxSpec) (pws : ℕ → List ℕ) (ν : L → ℕ) (nm : ℕ → ℕ) : ∀ (w : BWord L) (bs : List L)
    (o₁ : ORun), (∀ i j, i < w.length → j < w.length → nm i = nm j → i = j) → BWord.CableOK σ₁ σν pws ν nm w →
    BWord.WidthAdm ν w → BWord.bands w = some bs → oRun σ₁ (BWord.toBox (fun _ => 1) nm w) = some o₁ →
    ∃ o, oRun σν (BWord.toBox ν nm w) = some o ∧ o.loops = bLoops σ₁ ν nm w ∧
      CabM pws nm (fun P => decide (σ₁.nIn P.1 ≤ P.2)) (bs.map ν) o₁.ends o.ends o₁.marks o.marks w.length
        (BWord.toBox ν nm w).length
  | [], bs, o₁, _, _, _, hb, h₁ => by
    simp only [BWord.bands, Option.some.injEq] at hb; subst hb
    simp only [BWord.toBox, oRun, Option.some.injEq] at h₁; subst h₁
    exact ⟨_, rfl, rfl, fun _ _ => 0, [], [], by simp, by simp, by simp, by simp, by simp, by simp, by simp [KeyOK],
      by simp, by simp⟩
  | g :: w, bs', o₁', hnm, ⟨hok, hbox⟩, ⟨hadm, hga⟩, hb, h₁ => by
    obtain ⟨bs, hbs, hg⟩ := Option.bind_eq_some_iff.1 hb
    rw [BWord.toBox, hbs, Option.getD_some, oRun_append, toBox_one_length] at h₁
    obtain ⟨o₁, ho₁, h₁⟩ := Option.bind_eq_some_iff.1 h₁
    obtain ⟨o, ho, hl, hc⟩ := oRun_cable σ₁ σν pws ν nm w bs o₁ (fun i j hi hj => hnm i j (by simp; omega)
      (by simp; omega)) hok hadm hbs ho₁
    have hlen : o₁.ends.length = bs.length := by
      obtain ⟨Fr, ds, pm, h1, h2, -⟩ := hc; have := congrArg List.length h2; simp only [List.length_map] at this
      rw [← h1, List.length_map, this]
    have sb : ∀ i, strandsBelow ν bs i = ((bs.map ν).take i).sum := fun i => by simp [strandsBelow, List.map_take]
    have sb1 : ∀ i ≤ bs.length, strandsBelow (fun _ => 1) bs i = i := fun i hi => by simp [strandsBelow]; omega
    simp only [BWord.toBox, hbs, Option.getD_some, oRun_append, ho, Option.bind_some, List.length_cons]
    have hEl : o.ends.length = (bs.map ν).sum := by
      obtain ⟨Fr, ds, pm, -, h2, h3, -⟩ := hc; rw [h3, ← h2, List.length_flatten, flatten_blk_length]
    by_cases hB : g.isBend = true
    · simp only [hB, ite_true] at h₁ ⊢
      cases g with
      | cup i ℓ =>
        simp only [BGenB.bands] at hg; split_ifs at hg with hi; cases hg
        simp only [BGenB.bendW, sb1 i hi, nestCupW, List.map_cons, List.map_nil, SGen.toBGen, oRunFrom,
          Option.bind_some, oStep, hlen, ite_pos' hi, Option.some.injEq, List.length_nil, add_zero] at h₁
        subst h₁
        refine ⟨_, oRunFrom_nestCup σν _ o (by rw [sb, hEl]; exact sum_take_le_sum ..) (ν ℓ), by simp [bLoops, hl], ?_⟩
        have := hc.cup (i := i) (by simp; omega) (ν ℓ)
        simp only [BGenB.bendW, List.length_append, List.length_map, nestCupW_length, sb]
        rw [Nat.add_comm (ν ℓ)]
        convert this using 2; simp [List.map_take, List.map_drop]
      | cap i =>
        simp only [BGenB.bands] at hg; split_ifs at hg with hi; cases hg
        simp only [BGenB.bendW, sb1 i (by omega), nestCapW, List.nil_append, List.map_cons, List.map_nil,
          SGen.toBGen, oRunFrom, Option.bind_some, oStep, hlen, ite_pos' hi, Option.some.injEq,
          List.length_nil, add_zero] at h₁
        subst h₁
        have hgi : (bs.map ν).getD i 0 = ν (bs.getD i default) := by
          rw [List.getD_eq_getElem _ _ (by first | omega | (rw [List.length_map]; omega)),
            List.getD_eq_getElem _ _ (by omega)]; simp
        have hw : (bs.map ν).getD i 0 = (bs.map ν).getD (i + 1) 0 := by
          have := hga bs hbs; simp only [BGenB.WidthAdm] at this
          rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; omega),
            List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi)]
          rw [List.getD_eq_getElem _ _ (show i < bs.length by omega), List.getD_eq_getElem _ _ hi] at this
          simpa using this
        obtain ⟨E', R, hrun, hc'⟩ := hc.cap (by simpa using hi) hw σν o.loops
        have hrun := hrun o.marks
        rw [hgi, ← sb] at hrun
        refine ⟨_, hrun, ?_, ?_⟩
        · simp only [bLoops, ho₁, hbs]; rw [hl]
        · simp only [BGenB.bendW, List.length_append, List.length_map, nestCapW_length, ORun.cap, ORun.merge,
            ← List.map_take, ← List.map_drop, ← List.map_append]
          rw [Nat.add_comm (ν _), ← hgi]
          convert hc' using 2; simp [List.map_take, List.map_drop]
      | _ => simp [BGenB.isBend] at hB
    · have hB' : g.isBend = false := by simpa using hB
      obtain ⟨outL, hgb, hpos, hout, hpw, hin, hon⟩ := hbox bs hbs hB'
      rw [hg, Option.some.injEq] at hgb; subst hgb
      simp only [hB', Bool.false_eq_true, ite_false, sb1 _ (show g.pos ≤ bs.length by omega)] at h₁ ⊢
      simp only [oRunFrom, List.length_nil, add_zero, Option.bind_some, oStep, hlen, ite_pos' hpos,
        Option.some.injEq] at h₁
      subst h₁
      have hc' := hc.box (i := g.pos) (k₁ := σ₁.nIn (nm w.length)) (by simp; omega) rfl
        (fun j hj h => by have := hnm j w.length (by simp; omega) (by simp) h; omega) (outL.map ν)
        (by rw [hpw, List.map_take, List.map_drop]) (fun t ht => by simp; omega) (fun u => by simp)
      have hS : strandsBelow ν bs g.pos + σν.nIn (nm w.length) ≤ o.ends.length := by
        rw [sb, hin, hEl, List.map_take, List.map_drop, ← List.sum_take_add_sum_drop (bs.map ν) g.pos]
        exact Nat.add_le_add_left (List.Sublist.sum_le_sum (List.take_sublist _ _) (by simp)) _
      refine ⟨ORun.box (σν.nIn (nm w.length)) (σν.nOut (nm w.length)) (nm w.length) (strandsBelow ν bs g.pos) o,
        by simp only [oRunFrom, List.length_nil, add_zero, Option.bind_some, oStep]; rw [ite_pos' hS], ?_, ?_⟩
      · cases g <;> simp_all [bLoops, ORun.box, BGenB.isBend]
      · simp only [ORun.box, List.length_cons, List.length_append, List.length_nil, zero_add, hout, hon, hin, sb,
          List.map_take, List.map_drop, List.map_append]
        rw [Nat.add_comm 1]
        convert hc' using 2 <;> simp

/-- Non-vacuity: a band loop of width two (a band cup closed by a band cap) meets the hypotheses of `oRun_cable`, and
its strand run has two loops. -/
example : ∃ o, oRun capBox (BWord.toBox (fun _ : ℕ => 2) id ([.cap 0, .cup 0 0] : BWord ℕ)) = some o ∧ o.loops = 2 := by
  obtain ⟨o, h, hl, -⟩ := oRun_cable capBox capBox (fun _ => []) (fun _ : ℕ => 2) id [.cap 0, .cup 0 0] [] _
    (fun _ _ _ _ h => h) (by simp [BWord.CableOK, BGenB.isBend]) (by simp [BWord.WidthAdm, BGenB.WidthAdm])
    (by decide) rfl
  exact ⟨o, h, hl.trans (by decide)⟩

end Lightlike.TemperleyLieb
