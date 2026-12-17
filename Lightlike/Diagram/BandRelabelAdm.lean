import Mathlib
import Lightlike.Diagram.BandRelabel
import Lightlike.Diagram.LongCompleteness

/-!
# Relabelling keeps the conditions of a band word

A band word relabelled by `f` (`BWord.relabel`) and run from relabelled bands passes through the relabelled bands
(`BWord.bandsFrom_relabel`). Its conditions read the colouring only through its labels, so at `ν` they are the conditions
of the original word at `ν ∘ f`: admissibility (`BWord.admFrom_relabel`, for an `f` keeping the default label) and the
colour bound on every band it passes (`BWord.boundFrom_relabel`, for any `f`).

With `BWord.eval_relabel` (`BandRelabel.lean`) this moves a statement about a word with labels in one type, together with
its hypotheses, to the same word with labels in another: a word checked by kernel evaluation on small codes `ℕ` holds for
the word on the faces of a complex, and conversely.
-/

namespace Lightlike.TemperleyLieb

variable {L L' : Type*} [Inhabited L] [Inhabited L']

/-- **A relabelled word run from relabelled bands passes through the relabelled bands.** -/
theorem BWord.bandsFrom_relabel (f : L → L') (bs : List L) :
    ∀ w : BWord L, BWord.bandsFrom (bs.map f) (w.relabel f) = (BWord.bandsFrom bs w).map (List.map f)
  | [] => rfl
  | g :: w => by
    simp only [BWord.relabel, List.map_cons, BWord.bandsFrom]
    rw [show List.map (BGenB.relabel f) w = BWord.relabel f w from rfl, BWord.bandsFrom_relabel f bs w]
    cases BWord.bandsFrom bs w <;> simp [BGenB.bands_relabel f]

/-- The conditions of a relabelled generator on relabelled bands at `ν` are those of the generator at `ν ∘ f`, for a
relabelling keeping the default label. -/
theorem BGenB.adm_relabel (ν : L' → ℕ) {f : L → L'} (hf : f default = default) (g : BGenB L) (bs : List L) :
    (g.relabel f).Adm ν (bs.map f) ↔ g.Adm (ν ∘ f) bs := by
  cases g <;> simp [BGenB.relabel, BGenB.Adm, getD_map_default hf]

/-- **A relabelled word is admissible at `ν` exactly when the word is admissible at `ν ∘ f`**, from relabelled bands,
for a relabelling keeping the default label. -/
theorem BWord.admFrom_relabel (ν : L' → ℕ) {f : L → L'} (hf : f default = default) (bs : List L) :
    ∀ w : BWord L, BWord.AdmFrom ν (bs.map f) (w.relabel f) ↔ BWord.AdmFrom (ν ∘ f) bs w
  | [] => Iff.rfl
  | g :: w => by
    change BWord.AdmFrom ν (bs.map f) (g.relabel f :: w.relabel f) ↔ _
    simp only [BWord.AdmFrom, BWord.admFrom_relabel ν hf bs w, BWord.bandsFrom_relabel]
    refine and_congr Iff.rfl ⟨fun h bs' hb => ?_, fun h bs'' hb => ?_⟩
    · exact (BGenB.adm_relabel ν hf g bs').mp (h _ (by rw [hb]; rfl))
    · obtain ⟨bs', hb', rfl⟩ := Option.map_eq_some_iff.mp hb
      exact (BGenB.adm_relabel ν hf g bs').mpr (h bs' hb')

/-- **A relabelled word keeps its bands within `N` at `ν` exactly when the word does at `ν ∘ f`**, from relabelled
bands, for any relabelling. -/
theorem BWord.boundFrom_relabel (ν : L' → ℕ) (N : ℕ) (f : L → L') (bs : List L) :
    ∀ w : BWord L, BWord.BoundFrom ν N (bs.map f) (w.relabel f) ↔ BWord.BoundFrom (ν ∘ f) N bs w
  | [] => by simp [BWord.BoundFrom, BWord.relabel]
  | g :: w => by
    change BWord.BoundFrom ν N (bs.map f) (g.relabel f :: w.relabel f) ↔ _
    simp only [BWord.BoundFrom, BWord.boundFrom_relabel ν N f bs w, BWord.bandsFrom_relabel]
    refine and_congr Iff.rfl ⟨fun h bs' bs'' hb hg ℓ hℓ => ?_, fun h b' b'' hb hg ℓ hℓ => ?_⟩
    · exact h (bs'.map f) (bs''.map f) (by rw [hb]; rfl) (by rw [BGenB.bands_relabel, hg]; rfl) (f ℓ)
        (List.mem_map.mpr ⟨ℓ, hℓ, rfl⟩)
    · obtain ⟨bs', hb', rfl⟩ := Option.map_eq_some_iff.mp hb
      rw [BGenB.bands_relabel] at hg
      obtain ⟨bs'', hg', rfl⟩ := Option.map_eq_some_iff.mp hg
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hℓ
      exact h bs' bs'' hb' hg' m hm

/-- Use: a cup of the label `1` closed by its cap, relabelled by `n ↦ 2 n` (keeping the default `0`), is admissible and
within `N` at `ν` exactly when the original word is at `n ↦ ν (2 n)`. -/
example (ν : ℕ → ℕ) (N : ℕ) :
    (BWord.AdmFrom ν [] (BWord.relabel (fun n : ℕ => 2 * n) [.cap 0, .cup 0 1]) ↔
      BWord.AdmFrom (fun n => ν (2 * n)) [] [.cap 0, .cup 0 1]) ∧
    (BWord.BoundFrom ν N [] (BWord.relabel (fun n : ℕ => 2 * n) [.cap 0, .cup 0 1]) ↔
      BWord.BoundFrom (fun n => ν (2 * n)) N [] [.cap 0, .cup 0 1]) :=
  ⟨BWord.admFrom_relabel ν (f := fun n : ℕ => 2 * n) rfl [] _, BWord.boundFrom_relabel ν N (fun n : ℕ => 2 * n) [] _⟩

end Lightlike.TemperleyLieb
