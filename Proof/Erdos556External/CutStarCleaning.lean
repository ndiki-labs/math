module
import all Erdos556.DistinctRepresentatives
import all Erdos556.Statement

/-! Private #556, Christian Hissibini.
r85 parity recruitment uses two successive cuts with no two disjoint
attachments. Such a bipartite edge family has a vertex cover of size<=1.
The absence of a matching remains explicit here; later graph returns must
derive it from cycle-freeness before this cleaning lemma is applied.
-/
namespace Erdos556External.CutStarCleaning

open Erdos556 Erdos556.DistinctRepresentatives
universe u v

theorem one_vertex_cover {A : Type u} {B : Type v} (edge : A → B → Prop)
    (noMatching : ∀ a b c d,edge a b → edge c d → a=c ∨ b=d) :
    ∃ (leftBan : List A) (rightBan : List B),leftBan.length+rightBan.length ≤ 1 ∧
      ∀ a b,edge a b → a ∈ leftBan ∨ b ∈ rightBan := by
  classical
  by_cases existsEdge : ∃ a b,edge a b
  · obtain ⟨a,b,ab⟩ := existsEdge
    by_cases star : ∀ x y,edge x y → x=a
    · refine ⟨[a],[],by simp,?_⟩
      intro x y xy
      exact Or.inl (by simp [star x y xy])
    · have other : ∃ x y,edge x y ∧ x ≠ a := by
        apply Classical.byContradiction
        intro absent
        apply star
        intro x y xy
        apply Classical.byContradiction
        intro different
        exact absent ⟨x,y,xy,different⟩
      obtain ⟨c,d,cd,different⟩ := other
      have same : d=b := (noMatching c d a b cd ab).resolve_left different
      subst d
      refine ⟨[],[b],by simp,?_⟩
      intro x y xy
      have equal : y=b := by
        apply Classical.byContradiction
        intro otherRight
        have xa := (noMatching x y a b xy ab).resolve_right otherRight
        have xc := (noMatching x y c b xy cd).resolve_right otherRight
        exact different (xc.symm.trans xa)
      exact Or.inr (by simp [equal])
  · refine ⟨[],[],by simp,?_⟩
    intro a b edge
    exact False.elim (existsEdge ⟨a,b,edge⟩)

theorem clean_bicoloured_cut {N : Nat} (left right : List (Fin N))
    (leftDistinct : left.Nodup) (rightDistinct : right.Nodup)
    (colour : EdgeColouring N) (removed retained : Fin 3)
    (palette : ∀ x ∈ left,∀ y ∈ right,colour x y=removed ∨ colour x y=retained)
    (noMatching : ∀ a ∈ left,∀ b ∈ right,∀ c ∈ left,∀ d ∈ right,
      colour a b=removed → colour c d=removed → a=c ∨ b=d) :
    ∃ cleanLeft cleanRight : List (Fin N),cleanLeft.Nodup ∧ cleanRight.Nodup ∧
      cleanLeft ⊆ left ∧ cleanRight ⊆ right ∧
      left.length ≤ cleanLeft.length+1 ∧ right.length ≤ cleanRight.length+1 ∧
      left.length+right.length ≤ cleanLeft.length+cleanRight.length+1 ∧
      ∀ x ∈ cleanLeft,∀ y ∈ cleanRight,colour x y=retained := by
  classical
  let edge := fun x y => x ∈ left ∧ y ∈ right ∧ colour x y=removed
  have matching : ∀ a b c d,edge a b → edge c d → a=c ∨ b=d := by
    intro a b c d ab cd
    exact noMatching a ab.1 b ab.2.1 c cd.1 d cd.2.1 ab.2.2 cd.2.2
  obtain ⟨leftBan,rightBan,few,covers⟩ := one_vertex_cover edge matching
  let cleanLeft := available left leftBan
  let cleanRight := available right rightBan
  have leftMember : ∀ x,x ∈ cleanLeft ↔ x ∈ left ∧ x ∉ leftBan := fun x => mem_available x left leftBan
  have rightMember : ∀ x,x ∈ cleanRight ↔ x ∈ right ∧ x ∉ rightBan := fun x => mem_available x right rightBan
  have leftBudget := available_budget left leftBan leftDistinct
  have rightBudget := available_budget right rightBan rightDistinct
  change left.length ≤ cleanLeft.length+leftBan.length at leftBudget
  change right.length ≤ cleanRight.length+rightBan.length at rightBudget
  refine ⟨cleanLeft,cleanRight,leftDistinct.filter _,rightDistinct.filter _,
    (fun _ hx => ((leftMember _).mp hx).1),
    (fun _ hx => ((rightMember _).mp hx).1),by omega,by omega,?_,?_⟩
  · have l := available_budget left leftBan leftDistinct
    have r := available_budget right rightBan rightDistinct
    change left.length+right.length ≤ (available left leftBan).length+(available right rightBan).length+1
    omega
  · intro x hx y hy
    have lx := (leftMember x).mp hx
    have ry := (rightMember y).mp hy
    rcases palette x lx.1 y ry.1 with bad | good
    · exact False.elim ((covers x y ⟨lx.1,ry.1,bad⟩).elim lx.2 ry.2)
    · exact good

#check one_vertex_cover
#print axioms one_vertex_cover
#check clean_bicoloured_cut
#print axioms clean_bicoloured_cut

end Erdos556External.CutStarCleaning
