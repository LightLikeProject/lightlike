import Mathlib

/-!
# Maps given by darts, and a kernel check of an isomorphism between two of them

A map with labelled darts (`DartMap`) is a rotation (the next dart around a vertex), an edge involution (the other
dart of an edge) and a label per dart, all as lists of numbers. An isomorphism between two maps is given as data, a
list `π` of numbers; `isoCheck` checks by structural recursion that `π` is a permutation of the darts that
carries rotation, involution and labels of the first map to those of the second. It reduces in the kernel, so a check
on concrete maps is proved by `decide +kernel` with the standard axioms; `isoCheck_sound` turns a passed check
into a bijection of darts with these properties.

The test at the end checks a relabelled copy of the map of a 54-generator closed word of the Crane–Yetter 3-3 move
(78 darts, 24 vertices), and that a wrong permutation is rejected.

Beyond QU2: a kernel-checkable isomorphism test for any combinatorial map (planar networks, ribbon graphs, triangulations).
-/

namespace Lightlike.TemperleyLieb

/-- A map with labelled darts: the rotation, the edge involution and the labels, as lists indexed by darts. -/
structure DartMap where
  /-- the next dart around the vertex of each dart -/
  rot : List ℕ
  /-- the other dart of the edge of each dart -/
  alpha : List ℕ
  /-- the label of each dart -/
  lab : List ℕ
  deriving DecidableEq

/-- The number of darts. -/
def DartMap.n (M : DartMap) : ℕ := M.rot.length

/-- An entry of a list of numbers, `0` past its end. -/
def getN (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0

/-- A list of numbers is a permutation of `0, …, n - 1`. -/
def isPermList (n : ℕ) (pi : List ℕ) : Bool :=
  pi.length == n && (List.range n).all fun j => pi.contains j

/-- **The isomorphism check**: `pi` permutes the darts and carries rotation, involution and labels of `M` to
those of `N`. -/
def isoCheck (M N : DartMap) (pi : List ℕ) : Bool :=
  isPermList M.n pi && N.n == M.n && M.alpha.length == M.n && M.lab.length == M.n &&
    N.alpha.length == M.n && N.lab.length == M.n &&
    (List.range M.n).all fun d =>
      getN pi (getN M.rot d) == getN N.rot (getN pi d) && getN pi (getN M.alpha d) == getN N.alpha (getN pi d) &&
        getN M.lab d == getN N.lab (getN pi d)

/-- A passed permutation check gives an injective map of the darts onto themselves. -/
lemma isPermList_spec {n : ℕ} {pi : List ℕ} (h : isPermList n pi = true) :
    pi.length = n ∧ ∀ j, j < n → j ∈ pi := by
  simp only [isPermList, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    List.contains_iff_mem] at h
  exact ⟨h.1, h.2⟩

/-- **Soundness of the check**: a passed check gives a bijection of the darts, `d ↦ getN pi d`, that carries
rotation, involution and labels. -/
theorem isoCheck_sound {M N : DartMap} {pi : List ℕ} (h : isoCheck M N pi = true) :
    N.n = M.n ∧ (∀ d, d < M.n → getN pi d < M.n) ∧ Function.Injective (fun d : Fin M.n => getN pi d) ∧
      ∀ d, d < M.n → getN pi (getN M.rot d) = getN N.rot (getN pi d) ∧
        getN pi (getN M.alpha d) = getN N.alpha (getN pi d) ∧ getN M.lab d = getN N.lab (getN pi d) := by
  simp only [isoCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨hp, hn⟩, _⟩, _⟩, _⟩, _⟩, hall⟩ := h
  obtain ⟨hlen, hmem⟩ := isPermList_spec hp
  -- every value lies below n, since every j < n occurs among the n entries
  have hnd : pi.Nodup := by
    have hsub : List.range M.n ⊆ pi := fun j hj => hmem j (List.mem_range.1 hj)
    have hperm := (List.nodup_range).subperm hsub
    exact (hperm.perm_of_length_le (by simp [hlen])).nodup_iff.1 List.nodup_range
  have hval : ∀ d, d < M.n → getN pi d < M.n := by
    intro d hd
    have hmemd : pi.getD d 0 ∈ pi := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have hsub : pi ⊆ List.range M.n := by
      have hperm := (List.nodup_range).subperm (fun j hj => hmem j (List.mem_range.1 hj) : List.range M.n ⊆ pi)
      exact ((hperm.perm_of_length_le (by simp [hlen])).symm).subset
    exact List.mem_range.1 (hsub hmemd)
  refine ⟨hn, hval, fun a b hab => ?_, fun d hd => ?_⟩
  · dsimp only [getN] at hab
    have ha := a.2
    have hb := b.2
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hab)
  · exact ⟨(hall d hd).1.1, (hall d hd).1.2, (hall d hd).2⟩

/-- The map of the closed word of the before side of the 3-3 move (78 darts), as the raw Lean word `JB`
(crossing senses as in the word, not its conjugate). -/
def jbMap : DartMap := ⟨[1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9, 13, 14, 12, 16, 17, 15, 19, 20, 18, 22, 23, 21, 25, 26, 24, 28, 29, 27, 31, 32, 30, 34, 35, 33, 37, 38, 36, 40, 41, 39, 43, 44, 42, 46, 47, 45, 49, 50, 48, 52, 53, 51, 55, 56, 57, 54, 59, 60, 61, 58, 63, 64, 65, 62, 67, 68, 69, 66, 71, 72, 73, 70, 75, 76, 77, 74], [13, 52, 6, 8, 54, 9, 2, 55, 3, 5, 58, 16, 41, 0, 15, 14, 11, 37, 34, 42, 39, 70, 33, 27, 63, 28, 30, 23, 25, 62, 26, 38, 67, 22, 18, 36, 35, 17, 31, 20, 53, 12, 19, 73, 48, 50, 76, 51, 44, 77, 45, 47, 1, 40, 4, 7, 75, 59, 10, 57, 69, 68, 29, 24, 66, 71, 64, 32, 61, 60, 21, 65, 74, 43, 72, 56, 46, 49], [100, 80, 68, 88, 20, 8, 68, 60, 88, 8, 0, 52, 44, 100, 32, 32, 52, 24, 36, 56, 40, 72, 96, 64, 12, 84, 4, 64, 84, 60, 4, 48, 0, 96, 36, 28, 28, 24, 48, 40, 104, 44, 56, 12, 16, 92, 72, 76, 16, 20, 92, 76, 80, 104, 23, 62, 23, 62, 3, 62, 3, 62, 62, 15, 62, 15, 62, 3, 62, 3, 74, 15, 74, 15, 74, 23, 74, 23]⟩

/-- A relabelled copy of `jbMap`. -/
def jbMap' : DartMap := ⟨[64, 20, 67, 38, 21, 65, 37, 73, 72, 36, 23, 76, 26, 24, 6, 60, 54, 32, 2, 39, 70, 29, 66, 52, 59, 19, 48, 33, 51, 4, 5, 71, 8, 47, 41, 22, 58, 14, 55, 25, 11, 61, 50, 74, 0, 43, 77, 27, 62, 3, 56, 46, 10, 31, 68, 49, 42, 63, 9, 13, 57, 34, 12, 15, 69, 30, 35, 18, 16, 44, 1, 53, 17, 75, 45, 7, 40, 28], [28, 17, 40, 57, 54, 22, 61, 68, 77, 56, 66, 46, 45, 23, 47, 24, 71, 1, 37, 51, 34, 27, 5, 13, 15, 76, 69, 21, 0, 67, 60, 35, 63, 52, 20, 31, 38, 18, 36, 73, 2, 72, 43, 42, 75, 12, 11, 14, 64, 62, 55, 19, 33, 74, 4, 50, 9, 3, 65, 70, 30, 6, 49, 32, 48, 58, 10, 29, 7, 26, 59, 16, 41, 39, 53, 44, 25, 8], [62, 20, 68, 15, 32, 96, 76, 52, 23, 84, 36, 60, 3, 56, 104, 15, 24, 23, 80, 20, 92, 44, 96, 56, 12, 88, 62, 44, 62, 100, 72, 28, 74, 40, 92, 28, 60, 80, 62, 8, 68, 72, 4, 4, 3, 0, 62, 104, 3, 62, 12, 23, 40, 48, 32, 15, 84, 15, 64, 16, 74, 76, 62, 74, 3, 64, 36, 100, 52, 62, 16, 24, 74, 8, 48, 0, 88, 23]⟩

/-- The relabelling. -/
def jbPi : List ℕ := [67, 18, 2, 25, 19, 39, 40, 11, 76, 73, 75, 7, 21, 29, 4, 54, 68, 16, 10, 23, 52, 30, 5, 65, 50, 56, 42, 58, 9, 36, 43, 74, 45, 22, 66, 35, 31, 71, 53, 33, 47, 27, 13, 24, 59, 34, 41, 61, 70, 1, 20, 6, 37, 14, 51, 46, 77, 28, 44, 0, 64, 69, 38, 55, 49, 3, 62, 12, 26, 48, 60, 57, 63, 15, 32, 8, 72, 17]

/-- The check passes on the relabelled copy, in the kernel. -/
theorem jbMap_iso : isoCheck jbMap jbMap' jbPi = true := by decide +kernel

/-- Control: the relabelling with two darts exchanged is rejected, in the kernel. -/
theorem jbMap_iso_bad : isoCheck jbMap jbMap' ([18, 67, 2, 25, 19, 39, 40, 11, 76, 73, 75, 7, 21, 29, 4, 54, 68, 16, 10, 23, 52, 30, 5, 65, 50, 56, 42, 58, 9, 36, 43, 74, 45, 22, 66, 35, 31, 71, 53, 33, 47, 27, 13, 24, 59, 34, 41, 61, 70, 1, 20, 6, 37, 14, 51, 46, 77, 28, 44, 0, 64, 69, 38, 55, 49, 3, 62, 12, 26, 48, 60, 57, 63, 15, 32, 8, 72, 17]) = false := by decide +kernel

end Lightlike.TemperleyLieb
