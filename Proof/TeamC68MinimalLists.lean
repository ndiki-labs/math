module
import all C68SelectMinimum

/-! Private Erdős #556 collaboration under Christian Hissibini.
Translate a real partition of a nodup vertex list to a minimal
physical separator, then return the chosen shores as lists. -/
namespace Erdos556External.TeamC68MinimalLists

open RamseyC9 Finset C68MinimumSeparator
set_option autoImplicit false

theorem find {n : Nat} (G : Graph n) (full A S B : List (Fin n)) (unique : full.Nodup)
    (cover : (A++S++B).Perm full) (onLeft : A≠[]) (onRight : B≠[])
    (noCross : ∀ x∈A,∀ y∈B,¬G.Adj x y) :
    ∃ left sep right : List (Fin n), (left++sep++right).Perm full ∧ left≠[] ∧ right≠[] ∧
      (∀ x∈left,∀ y∈right,¬G.Adj x y) ∧ sep.length≤S.length ∧
      Minimal G full.toFinset sep.toFinset := by
  classical
  have originalND := cover.nodup_iff.mpr unique
  have ndAS := (List.nodup_append.mp originalND).1
  have sepAS : Disjoint A.toFinset S.toFinset := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (List.nodup_append.mp ndAS).2.2 x (List.mem_toFinset.mp hx) x (List.mem_toFinset.mp hy) rfl
  have sepAB : Disjoint A.toFinset B.toFinset := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (List.nodup_append.mp originalND).2.2 x
      (List.mem_append_left S (List.mem_toFinset.mp hx)) x (List.mem_toFinset.mp hy) rfl
  have sepSB : Disjoint S.toFinset B.toFinset := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (List.nodup_append.mp originalND).2.2 x
      (List.mem_append_right A (List.mem_toFinset.mp hx)) x (List.mem_toFinset.mp hy) rfl
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil A onLeft
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil B onRight
  have original : Cut G full.toFinset A.toFinset S.toFinset B.toFinset := by
    refine ⟨sepAS,sepAB,sepSB,?_,⟨u,List.mem_toFinset.mpr hu⟩,⟨v,List.mem_toFinset.mpr hv⟩,?_⟩
    · rw [←List.toFinset_append,←List.toFinset_append]
      ext x
      exact List.mem_toFinset.trans (cover.mem_iff.trans List.mem_toFinset.symm)
    · exact fun x hx y hy=>noCross x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy)
  obtain ⟨a,s,b,actual,minimal,smaller⟩ :=
    C68SelectMinimum.choose G full.toFinset A.toFinset S.toFinset B.toFinset original
  obtain ⟨apartAS,apartAB,apartSB,actualCover,nonemptyA,nonemptyB,noNewCross⟩ := actual
  have ndA := a.nodup_toList
  have ndS := s.nodup_toList
  have ndB := b.nodup_toList
  have composed : (a.toList++s.toList++b.toList).Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨ndA,ndS,?_⟩,ndB,?_⟩
    · intro x hx y hy eq
      exact disjoint_left.mp apartAS (mem_toList.mp hx) (mem_toList.mp (eq.symm ▸ hy))
    · intro x hx y hy eq
      have yIn : x∈b := mem_toList.mp (eq.symm ▸ hy)
      exact (List.mem_append.mp hx).elim
        (fun h=>disjoint_left.mp apartAB (mem_toList.mp h) yIn)
        (fun h=>disjoint_left.mp apartSB (mem_toList.mp h) yIn)
  have listed : (a.toList++s.toList++b.toList).Perm full := by
    apply (List.perm_ext_iff_of_nodup composed unique).mpr
    intro x
    have belongs := Finset.ext_iff.mp actualCover x
    simpa only [mem_union,List.mem_toFinset,List.mem_append,mem_toList] using belongs
  have reachesA : a.toList≠[] := by
    obtain ⟨x,hx⟩ := nonemptyA
    have mem := mem_toList.mpr hx
    intro empty
    rw [empty] at mem
    exact List.not_mem_nil mem
  have reachesB : b.toList≠[] := by
    obtain ⟨x,hx⟩ := nonemptyB
    have mem := mem_toList.mpr hx
    intro empty
    rw [empty] at mem
    exact List.not_mem_nil mem
  refine ⟨a.toList,s.toList,b.toList,listed,reachesA,reachesB,?_,?_,?_⟩
  · exact fun x hx y hy=>noNewCross x (mem_toList.mp hx) y (mem_toList.mp hy)
  · rw [length_toList]
    exact smaller.trans (List.toFinset_card_le _)
  · simpa only [Finset.toList_toFinset] using minimal

#print axioms find

end Erdos556External.TeamC68MinimalLists
