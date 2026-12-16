import Lightlike.TuraevViro.Star24AfterGlue
import Lightlike.TuraevViro.Star24BeforeOut
import Lightlike.TuraevViro.Star24AfterWords
import Lightlike.TuraevViro.Star24AfterRelabel
import Lightlike.TuraevViro.Star24AfterPhase
import Lightlike.Diagram.LongCompleteness
import Lightlike.Diagram.LongCompletenessTwisted
import Lightlike.TemperleyLieb.TwistDual
import Lightlike.TuraevViro.Hexagon
import Lightlike.TuraevViro.FreeLoop
import Lightlike.TuraevViro.Star24AfterChan

/-!
# The glued word of the star of `45` is admissible and within the level at an admissible colouring

The four 4-simplices of the star of the edge `45` are admissible within the level, `Net15jQAdm r (vertJ ν s _) (vertI ν s _)`
for each of them. **Then the glued word `word45c` is `ChanOK`** at the same colouring (`chanOK_word45c_of_qAdm`): every
condition `BWord.AdmFrom` reads (the caps join two bands of one colour, the vertices `V`, `W` read a triad) and every band the
word passes through (`BWord.BoundFrom`, at most `r - 2`) follows from the ten triads of the four vertices.

The proof is by reflection, with no colouring in the checks:

* `scan` runs the word once and collects the **faces the word reads**: the pairs of bands its caps join, the triples
  `(u, x, y)` its vertices `V`, `W` read, from the bands that `BWord.bandsFrom` delivers before each generator (the recursion
  of `BWord.AdmFrom`); `wordNames` are the faces it names, which are all the bands it passes (`bands_mem`, for
  `BWord.BoundFrom`). If the colouring satisfies the condition at each of them, the word is admissible and bounded
  (`admFrom_of_scan`, `boundFrom_of_names`).
* `srcTris` are the ten triads of each of the four vertices as triples of faces of `Fin 6` (`vtl`, from `locCol`, `locTet`).
* The checks, by kernel evaluation on the faces alone: the two faces of every cap are equal (`word45c_caps_ok`), every triple
  the word reads is a triad of a vertex up to the order of its three faces (`word45c_tris_ok`), every face the word names is
  a face of a triad of a vertex (`word45c_names_ok`).
* The colouring enters once: a triad `qAdm r x y z` gives the vertex condition `∃ f ≤ y, f ≤ z, x + 2 f = y + z`
  (`triCond_of_qAdm`), is symmetric (`qAdm_of_permTri`), and bounds each colour by `r - 2`.
-/

open Finset Lightlike.TemperleyLieb

namespace Lightlike.TV

/-! ### The labels read by a word -/

/-- The pair of bands a cap joins, from the bands before it. -/
def genCaps : BGenB Lab → List Lab → List (Lab × Lab)
  | .cap i, bs => [(bs.getD i default, bs.getD (i + 1) default)]
  | _, _ => []

/-- The triple `(u, x, y)` of a vertex `V` (`u` splits into `x`, `y`) or `W` (`x`, `y` fuse into `u`), from the bands before it. -/
def genTris : BGenB Lab → List Lab → List (Lab × Lab × Lab)
  | .V i x y, bs => [(bs.getD i default, x, y)]
  | .W i e, bs => [(e, bs.getD i default, bs.getD (i + 1) default)]
  | _, _ => []

/-- The labels a generator names (the bands it creates). -/
def genNames : BGenB Lab → List Lab
  | .cup _ ℓ => [ℓ]
  | .V _ x y => [x, y]
  | .W _ e => [e]
  | _ => []

/-- The labels a word names. -/
def wordNames : BWord Lab → List Lab
  | [] => []
  | g :: w => genNames g ++ wordNames w

/-- The state of the scan of a word: the bands after it, the pairs its caps join, the triples its vertices read. -/
abbrev ScanSt : Type := Option (List Lab) × List (Lab × Lab) × List (Lab × Lab × Lab)

/-- One generator of the scan, from the bands before it. -/
def scanStep (g : BGenB Lab) : ScanSt → ScanSt
  | (b, cs, ts) => (b.bind g.bands, (b.map (genCaps g)).getD [] ++ cs, (b.map (genTris g)).getD [] ++ ts)

/-- The scan of a band word run from the bands `bs`, in one pass (the head acts last). -/
def scan (bs : List Lab) : BWord Lab → ScanSt
  | [] => (some bs, [], [])
  | g :: w => scanStep g (scan bs w)

lemma scan_cons (bs : List Lab) (g : BGenB Lab) (w : BWord Lab) : scan bs (g :: w) = scanStep g (scan bs w) := rfl

lemma scanStep_fst (g : BGenB Lab) (s : ScanSt) : (scanStep g s).1 = s.1.bind g.bands := by
  obtain ⟨b, cs, ts⟩ := s; rfl

lemma scanStep_caps (g : BGenB Lab) (s : ScanSt) :
    (scanStep g s).2.1 = (s.1.map (genCaps g)).getD [] ++ s.2.1 := by
  obtain ⟨b, cs, ts⟩ := s; rfl

lemma scanStep_tris (g : BGenB Lab) (s : ScanSt) :
    (scanStep g s).2.2 = (s.1.map (genTris g)).getD [] ++ s.2.2 := by
  obtain ⟨b, cs, ts⟩ := s; rfl

/-- The bands of the scan are the bands of `BWord.bandsFrom`. -/
lemma scan_fst (bs : List Lab) : ∀ w : BWord Lab, (scan bs w).1 = BWord.bandsFrom bs w
  | [] => rfl
  | g :: w => by rw [scan_cons, scanStep_fst, scan_fst bs w]; rfl

/-- The condition of a vertex `V`, `W` on the colours of the triple `(u, x, y)`. -/
def TriCond (ν : Lab → ℕ) (t : Lab × Lab × Lab) : Prop :=
  ∃ f, f ≤ ν t.2.1 ∧ f ≤ ν t.2.2 ∧ ν t.1 + 2 * f = ν t.2.1 + ν t.2.2

/-- **Reflection for admissibility**: a colouring equal on the pairs of the caps and satisfying the vertex condition on the
triples of the vertices makes the word admissible. -/
theorem admFrom_of_scan (ν : Lab → ℕ) (bs : List Lab) :
    ∀ w : BWord Lab, (∀ p ∈ (scan bs w).2.1, ν p.1 = ν p.2) → (∀ t ∈ (scan bs w).2.2, TriCond ν t) →
      BWord.AdmFrom ν bs w
  | [], _, _ => trivial
  | g :: w, hc, ht => by
    refine ⟨admFrom_of_scan ν bs w (fun p hp => hc p ?_) (fun t hp => ht t ?_), fun bs' hb => ?_⟩
    · rw [scan_cons, scanStep_caps]; exact List.mem_append_right _ hp
    · rw [scan_cons, scanStep_tris]; exact List.mem_append_right _ hp
    · have hb' : (scan bs w).1 = some bs' := by rw [scan_fst]; exact hb
      cases g with
      | cap i =>
        exact hc (bs'.getD i default, bs'.getD (i + 1) default) (by rw [scan_cons, scanStep_caps, hb']; simp [genCaps])
      | V i x y =>
        exact ht (bs'.getD i default, x, y) (by rw [scan_cons, scanStep_tris, hb']; simp [genTris])
      | W i e =>
        exact ht (e, bs'.getD i default, bs'.getD (i + 1) default)
          (by rw [scan_cons, scanStep_tris, hb']; simp [genTris])
      | cup i l => trivial
      | jw i => trivial
      | X i d => trivial

/-- A band after a generator is a band before it or a label the generator names. -/
lemma bands_mem {g : BGenB Lab} {bs bs' : List Lab} (h : g.bands bs = some bs') {ℓ : Lab} (hℓ : ℓ ∈ bs') :
    ℓ ∈ bs ∨ ℓ ∈ genNames g := by
  cases g with
  | cup i l =>
    simp only [BGenB.bands] at h
    split at h
    · obtain rfl := Option.some.inj h
      rcases List.mem_append.mp hℓ with h1 | h1
      · rcases List.mem_append.mp h1 with h2 | h2
        · exact Or.inl (List.mem_of_mem_take h2)
        · have : ℓ = l := by simpa using h2
          right; simp [genNames, this]
      · exact Or.inl (List.mem_of_mem_drop h1)
    · exact absurd h (by simp)
  | cap i =>
    simp only [BGenB.bands] at h
    split at h
    · obtain rfl := Option.some.inj h
      rcases List.mem_append.mp hℓ with h1 | h1
      · exact Or.inl (List.mem_of_mem_take h1)
      · exact Or.inl (List.mem_of_mem_drop h1)
    · exact absurd h (by simp)
  | jw i =>
    simp only [BGenB.bands] at h
    split at h
    · obtain rfl := Option.some.inj h
      exact Or.inl hℓ
    · exact absurd h (by simp)
  | V i x y =>
    simp only [BGenB.bands] at h
    split at h
    · obtain rfl := Option.some.inj h
      rcases List.mem_append.mp hℓ with h1 | h1
      · rcases List.mem_append.mp h1 with h2 | h2
        · exact Or.inl (List.mem_of_mem_take h2)
        · right; simpa [genNames] using h2
      · exact Or.inl (List.mem_of_mem_drop h1)
    · exact absurd h (by simp)
  | W i e =>
    simp only [BGenB.bands] at h
    split at h
    · obtain rfl := Option.some.inj h
      rcases List.mem_append.mp hℓ with h1 | h1
      · rcases List.mem_append.mp h1 with h2 | h2
        · exact Or.inl (List.mem_of_mem_take h2)
        · right; simpa [genNames] using h2
      · exact Or.inl (List.mem_of_mem_drop h1)
    · exact absurd h (by simp)
  | X i d =>
    simp only [BGenB.bands] at h
    split at h
    · rename_i hi
      obtain rfl := Option.some.inj h
      have e1 : bs.getD (i + 1) (bs.getD i default) = bs[i + 1] := List.getD_eq_getElem _ _ hi
      have e0 : bs.getD i default = bs[i]'(by omega) := List.getD_eq_getElem _ _ (by omega)
      rw [e1, e0] at hℓ
      rcases List.mem_append.mp hℓ with h1 | h1
      · rcases List.mem_append.mp h1 with h2 | h2
        · exact Or.inl (List.mem_of_mem_take h2)
        · rcases (by simpa using h2 : ℓ = bs[i + 1] ∨ ℓ = bs[i]'(by omega)) with rfl | rfl <;> exact Or.inl (by simp)
      · exact Or.inl (List.mem_of_mem_drop h1)
    · exact absurd h (by simp)

/-- The bands of a word run from `bs` are bands of `bs` or labels the word names. -/
lemma bandsFrom_mem (bs : List Lab) :
    ∀ w : BWord Lab, ∀ bs', BWord.bandsFrom bs w = some bs' → ∀ ℓ ∈ bs', ℓ ∈ bs ∨ ℓ ∈ wordNames w
  | [], bs', h, ℓ, hℓ => by
    simp only [BWord.bandsFrom, Option.some.injEq] at h
    subst h; exact Or.inl hℓ
  | g :: w, bs', h, ℓ, hℓ => by
    simp only [BWord.bandsFrom, Option.bind_eq_some_iff] at h
    obtain ⟨bs0, hb0, hg⟩ := h
    rcases bands_mem hg hℓ with h1 | h1
    · rcases bandsFrom_mem bs w bs0 hb0 ℓ h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (List.mem_append_right _ h2)
    · exact Or.inr (List.mem_append_left _ h1)

/-- **Reflection for the level**: a colouring at most `N` on the bands `bs` and on every label a word names makes the word
bounded by `N`. -/
theorem boundFrom_of_names (ν : Lab → ℕ) (N : ℕ) (bs : List Lab) (hbs : ∀ ℓ ∈ bs, ν ℓ ≤ N) :
    ∀ w : BWord Lab, (∀ ℓ ∈ wordNames w, ν ℓ ≤ N) → BWord.BoundFrom ν N bs w
  | [], _ => hbs
  | g :: w, h => by
    refine ⟨boundFrom_of_names ν N bs hbs w (fun ℓ hℓ => h ℓ (List.mem_append_right _ hℓ)),
      fun bs' bs'' hb hg ℓ hℓ => ?_⟩
    rcases bands_mem hg hℓ with h1 | h1
    · rcases bandsFrom_mem bs w bs' hb ℓ h1 with h2 | h2
      · exact hbs ℓ h2
      · exact h ℓ (List.mem_append_right _ h2)
    · exact h ℓ (List.mem_append_left _ h1)

/-! ### The triads of the four vertices -/

/-- The triple of faces of the global simplex `univ.erase p` of the triad `(f1, f2, m)` of `Net15jQAdm`: the two triangles
`f1`, `f2` and the tetrahedron omitting `m`, along `p.succAbove`. -/
def triOf (p : Fin 6) (f1 f2 : Finset (Fin 5)) (m : Fin 5) : Lab × Lab × Lab :=
  (f1.image p.succAbove, f2.image p.succAbove, (univ.erase m).image p.succAbove)

/-- The ten triads of `Net15jQAdm` of the 4-simplex `univ.erase p`, as triples of faces of `Fin 6`. -/
def vtl (p : Fin 6) : List (Lab × Lab × Lab) :=
  [triOf p {1, 2, 4} {0, 1, 4} 3, triOf p {1, 2, 4} {2, 3, 4} 0, triOf p {2, 3, 4} {0, 2, 4} 1,
   triOf p {0, 2, 4} {0, 1, 2} 3, triOf p {1, 2, 3} {1, 3, 4} 0, triOf p {0, 3, 4} {0, 2, 3} 1,
   triOf p {0, 1, 4} {1, 3, 4} 2, triOf p {0, 1, 3} {0, 3, 4} 2, triOf p {0, 1, 3} {1, 2, 3} 4,
   triOf p {0, 1, 2} {0, 2, 3} 4]

/-- The triads of the four 4-simplices of the star of `45`, the simplices omitting `0, 1, 2, 3`. -/
def srcTris : List (Lab × Lab × Lab) := vtl 0 ++ vtl 1 ++ vtl 2 ++ vtl 3

/-- **`Net15jQAdm` of a 4-simplex `univ.erase p` is the admissibility of its list of triples `vtl p`.** -/
lemma vtl_of_net {r : ℕ} {ν : Lab → ℕ} {p : Fin 6}
    (h : Net15jQAdm r (locCol p.succAbove ν) (locTet p.succAbove ν)) :
    ∀ t ∈ vtl p, qAdm r (ν t.1) (ν t.2.1) (ν t.2.2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  intro t ht
  simp only [vtl, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

/-- The two triples are the same three faces in some order. -/
def PermTri (t s : Lab × Lab × Lab) : Prop :=
  (t.1 = s.1 ∧ t.2.1 = s.2.1 ∧ t.2.2 = s.2.2) ∨ (t.1 = s.1 ∧ t.2.1 = s.2.2 ∧ t.2.2 = s.2.1) ∨
  (t.1 = s.2.1 ∧ t.2.1 = s.1 ∧ t.2.2 = s.2.2) ∨ (t.1 = s.2.1 ∧ t.2.1 = s.2.2 ∧ t.2.2 = s.1) ∨
  (t.1 = s.2.2 ∧ t.2.1 = s.1 ∧ t.2.2 = s.2.1) ∨ (t.1 = s.2.2 ∧ t.2.1 = s.2.1 ∧ t.2.2 = s.1)

/-- The test of `PermTri` for the kernel. -/
def permB (t s : Lab × Lab × Lab) : Bool :=
  (decide (t.1 = s.1) && (decide (t.2.1 = s.2.1) && decide (t.2.2 = s.2.2))) ||
  ((decide (t.1 = s.1) && (decide (t.2.1 = s.2.2) && decide (t.2.2 = s.2.1))) ||
  ((decide (t.1 = s.2.1) && (decide (t.2.1 = s.1) && decide (t.2.2 = s.2.2))) ||
  ((decide (t.1 = s.2.1) && (decide (t.2.1 = s.2.2) && decide (t.2.2 = s.1))) ||
  ((decide (t.1 = s.2.2) && (decide (t.2.1 = s.1) && decide (t.2.2 = s.2.1))) ||
  (decide (t.1 = s.2.2) && (decide (t.2.1 = s.2.1) && decide (t.2.2 = s.1)))))))

lemma permB_spec {t s : Lab × Lab × Lab} (h : permB t s = true) : PermTri t s := by
  simp only [permB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

/-- The face is one of the three faces of the triple. -/
def MemTri (ℓ : Lab) (s : Lab × Lab × Lab) : Prop := ℓ = s.1 ∨ ℓ = s.2.1 ∨ ℓ = s.2.2

/-- The test of `MemTri` for the kernel. -/
def memB (ℓ : Lab) (s : Lab × Lab × Lab) : Bool := decide (ℓ = s.1) || (decide (ℓ = s.2.1) || decide (ℓ = s.2.2))

lemma memB_spec {ℓ : Lab} {s : Lab × Lab × Lab} (h : memB ℓ s = true) : MemTri ℓ s := by
  simp only [memB, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h

/-- The admissibility of a triad does not depend on the order of its three colours. -/
lemma qAdm_of_permTri {r : ℕ} {ν : Lab → ℕ} {t s : Lab × Lab × Lab} (hp : PermTri t s)
    (h : qAdm r (ν s.1) (ν s.2.1) (ν s.2.2)) : qAdm r (ν t.1) (ν t.2.1) (ν t.2.2) := by
  unfold qAdm Lightlike.Pentagon.Tri at h ⊢
  rcases hp with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    rw [h1, h2, h3] <;> omega

/-- **An admissible triad is a vertex condition**: `x + y + z` even and the triangle inequalities give `f = (y + z - x) / 2`. -/
lemma triCond_of_qAdm {r : ℕ} {ν : Lab → ℕ} {t : Lab × Lab × Lab} (h : qAdm r (ν t.1) (ν t.2.1) (ν t.2.2)) :
    TriCond ν t := by
  unfold qAdm Lightlike.Pentagon.Tri at h
  exact ⟨(ν t.2.1 + ν t.2.2 - ν t.1) / 2, by omega, by omega, by omega⟩

/-! ### The checks on `word45c` -/

/-- Every cap of `word45c` joins two bands of the same face. -/
lemma word45c_caps_ok : ((scan [] word45c).2.1.all fun p => decide (p.1 = p.2)) = true := by decide +kernel

/-- Every vertex of `word45c` reads three faces that are a triad of one of the four vertices of the star of `45`. -/
lemma word45c_tris_ok : ((scan [] word45c).2.2.all fun t => srcTris.any fun s => permB t s) = true := by decide +kernel

/-- Every label `word45c` names is a face of a triad of one of the four vertices of the star of `45`. -/
lemma word45c_names_ok : ((wordNames word45c).all fun ℓ => srcTris.any fun s => memB ℓ s) = true := by decide +kernel

/-! ### The theorem -/

/-- **The ten triads of each vertex of the star of `45` are admissible within the level**: if the four 4-simplices of the star
of `45` are admissible within the level `r` at `ν`, every triad in `srcTris` is `qAdm r` at `ν`. -/
theorem srcTris_qAdm_of_net {r : ℕ} (ν : Lab → ℕ)
    (hq : ∀ s (hs : s ∈ star45), Net15jQAdm r (vertJ ν s (star45_card s hs)) (vertI ν s (star45_card s hs))) :
    ∀ t ∈ srcTris, qAdm r (ν t.1) (ν t.2.1) (ν t.2.2) := by
  have hp : ∀ p : Fin 6, univ.erase p ∈ star45 → ∀ t ∈ vtl p, qAdm r (ν t.1) (ν t.2.1) (ν t.2.2) := by
    intro p hpm
    have h := hq _ hpm
    rw [vertJ_univ_erase ν p rfl, vertI_univ_erase ν p rfl] at h
    exact vtl_of_net h
  intro t ht
  simp only [srcTris, List.mem_append] at ht
  rcases ht with ((ht | ht) | ht) | ht
  · exact hp 0 (by decide) t ht
  · exact hp 1 (by decide) t ht
  · exact hp 2 (by decide) t ht
  · exact hp 3 (by decide) t ht

/-- **Admissibility of the vertices gives `ChanOK`**: the colouring `ν` makes each of the four 4-simplices of the star of `45`
admissible within the level `r`; then the glued word `word45c` is admissible and within the level at `ν`. -/
private theorem chanOK_word45c_of_qAdm_aux {r : ℕ} (ν : Lab → ℕ)
    (hq : ∀ s (hs : s ∈ star45), Net15jQAdm r (vertJ ν s (star45_card s hs)) (vertI ν s (star45_card s hs))) :
    ChanOK r ν word45c := by
  have hsrc := srcTris_qAdm_of_net ν hq
  refine ⟨admFrom_of_scan ν [] word45c (fun p hp => ?_) (fun t ht => ?_),
    boundFrom_of_names ν (r - 2) [] (fun ℓ hℓ => absurd hℓ (by simp)) word45c fun ℓ hℓ => ?_⟩
  · rw [of_decide_eq_true (List.all_eq_true.mp word45c_caps_ok p hp)]
  · obtain ⟨s, hs, hperm⟩ := List.any_eq_true.mp (List.all_eq_true.mp word45c_tris_ok t ht)
    exact triCond_of_qAdm (qAdm_of_permTri (permB_spec hperm) (hsrc s hs))
  · obtain ⟨s, hs, hm⟩ := List.any_eq_true.mp (List.all_eq_true.mp word45c_names_ok ℓ hℓ)
    have hm := memB_spec hm
    have h := hsrc s hs
    unfold qAdm Lightlike.Pentagon.Tri at h
    rcases hm with rfl | rfl | rfl <;> omega

/-- **The glued word of the star of `45` is `ChanOK` where the four vertices of the star are admissible**: if the ten triads
of each 4-simplex of the star of `45` (the vertices `vertJ`, `vertI` of the colouring `star24Col c a b d e t₁ t₂ t₃ 0 0 0`,
which is `sc45 c a b d e t₁ t₂ t₃`) are admissible within the level `r`, then `word45c` is admissible and within the level
at `sc45 c a b d e t₁ t₂ t₃`. -/
theorem chanOK_word45c_of_qAdm {r : ℕ} (c : Finset (Fin 6) → ℕ) (a b d e t₁ t₂ t₃ : ℕ)
    (hq : ∀ s (hs : s ∈ star45), Net15jQAdm r (vertJ (star24Col c a b d e t₁ t₂ t₃ 0 0 0) s (star45_card s hs))
      (vertI (star24Col c a b d e t₁ t₂ t₃ 0 0 0) s (star45_card s hs))) :
    ChanOK r (sc45 c a b d e t₁ t₂ t₃) word45c :=
  chanOK_word45c_of_qAdm_aux (sc45 c a b d e t₁ t₂ t₃) hq

end Lightlike.TV
