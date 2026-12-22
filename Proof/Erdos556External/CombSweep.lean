module
import all Erdos556.OddWindows
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/-! Private candidate, Christian Hissibini. NOT YET KERNEL CHECKED.
Source: Brandt--Faudree--Goddard, Weakly Pancyclic Graphs (October1997
preprint), Lemma4.3. Selected by BFG-SHORT-DOMAIN-SELECTION-PLAN-R2.md.
Actual simple paths, actual contacts, prescribed ends and exact edge count.
The diagonal argument recruits the splice; it is not a caller premise.
-/
namespace Erdos556External.CombSweep
open Erdos556.OddWindows
universe u
set_option autoImplicit false

/-- Each actual edge from P to Q is counted once when the paths are
injective and disjoint. No graph enumeration or decidability is supplied. -/
noncomputable def contactCount {V : Type u} {edge : V→V→Prop} {p q : Nat}
    (P : Path edge (p+1)) (Q : Path edge (q+1)) : Nat := by
  classical
  exact Fintype.card {ij : Fin (p+1) × Fin (q+1) // edge (P.vertex ij.1) (Q.vertex ij.2)}

theorem recruit_diagonal {V : Type u} {edge : V→V→Prop} {p q : Nat}
    (P : Path edge (p+1)) (Q : Path edge (q+1))
    (dense : p+q+1 < contactCount P Q) :
    ∃ (i i' : Fin (p+1)) (j j' : Fin (q+1)),
      i.val < i'.val ∧ j.val < j'.val ∧ i'.val-i.val=j'.val-j.val ∧
      edge (P.vertex i) (Q.vertex j) ∧ edge (P.vertex i') (Q.vertex j') := by
  classical
  let C := {ij : Fin (p+1) × Fin (q+1) // edge (P.vertex ij.1) (Q.vertex ij.2)}
  let diagonal : C→Fin (p+q+1) := fun h =>
    ⟨h.val.1.val+q-h.val.2.val,by have := h.val.1.isLt;have := h.val.2.isLt;omega⟩
  have many : Fintype.card (Fin (p+q+1)) < Fintype.card C := by
    simpa only [Fintype.card_fin,contactCount,C] using dense
  have notInj := Fintype.not_injective_of_card_lt diagonal many
  have collision : ∃a b:C,diagonal a=diagonal b ∧ a≠b := by
    by_contra absent
    apply notInj
    intro a b equal
    by_contra different
    exact absent ⟨a,b,equal,different⟩
  obtain ⟨a,b,same,different⟩ := collision
  have code := congrArg Fin.val same
  change a.val.1.val+q-a.val.2.val=b.val.1.val+q-b.val.2.val at code
  have ai := a.val.1.isLt
  have aj := a.val.2.isLt
  have bi := b.val.1.isLt
  have bj := b.val.2.isLt
  have separate : a.val.2.val≠b.val.2.val := by
    intro equal
    apply different
    apply Subtype.ext
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext equal)
  by_cases order : a.val.2.val < b.val.2.val
  · exact ⟨a.val.1,b.val.1,a.val.2,b.val.2,by omega,order,by omega,a.property,b.property⟩
  · exact ⟨b.val.1,a.val.1,b.val.2,a.val.2,by omega,by omega,by omega,b.property,a.property⟩

private def detourVertex {V : Type u} {edge : V→V→Prop} {p q : Nat}
    (P : Path edge (p+1)) (Q : Path edge (q+1))
    (i i' : Fin (p+1)) (j j' : Fin (q+1))
    (ordered : i.val < i'.val) (qOrdered : j.val < j'.val)
    (gap : i'.val-i.val=j'.val-j.val) (t : Fin (p+3)) : V :=
  if before : t.val ≤ i.val then P.vertex ⟨t.val,by omega⟩
  else if middle : t.val ≤ i'.val+1 then Q.vertex ⟨j.val+t.val-i.val-1,by omega⟩
  else P.vertex ⟨t.val-2,by omega⟩

/-- The constructed path retains the two old ends and uses only the two
actual path supports. This consumer needs two equal-diagonal contacts;
the final theorem below recruits them from the actual edge budget. -/
private def detour {V : Type u} {edge : V→V→Prop} {p q : Nat}
    (symmetric : ∀ {x y},edge x y→edge y x)
    (P : Path edge (p+1)) (Q : Path edge (q+1))
    (apart : ∀i j,P.vertex i≠Q.vertex j)
    (i i' : Fin (p+1)) (j j' : Fin (q+1))
    (ordered : i.val < i'.val) (qOrdered : j.val < j'.val)
    (gap : i'.val-i.val=j'.val-j.val)
    (enter : edge (P.vertex i) (Q.vertex j))
    (exit : edge (P.vertex i') (Q.vertex j')) : Path edge (p+3) where
  vertex := detourVertex P Q i i' j j' ordered qOrdered gap
  injective := by
    intro t s same
    by_cases tl : t.val ≤ i.val
    · by_cases sl : s.val ≤ i.val
      · simp only [detourVertex,dif_pos tl,dif_pos sl] at same
        have values := congrArg (fun k : Fin (p+1) => k.val) (P.injective same)
        change t.val=s.val at values
        exact Fin.ext values
      · by_cases sm : s.val ≤ i'.val+1
        · simp only [detourVertex,dif_pos tl,dif_neg sl,dif_pos sm] at same
          exact False.elim (apart _ _ same)
        · simp only [detourVertex,dif_pos tl,dif_neg sl,dif_neg sm] at same
          have values := congrArg (fun k : Fin (p+1) => k.val) (P.injective same)
          change t.val=s.val-2 at values
          exact False.elim (by omega)
    · by_cases tm : t.val ≤ i'.val+1
      · by_cases sl : s.val ≤ i.val
        · simp only [detourVertex,dif_neg tl,dif_pos tm,dif_pos sl] at same
          exact False.elim (apart _ _ same.symm)
        · by_cases sm : s.val ≤ i'.val+1
          · simp only [detourVertex,dif_neg tl,dif_pos tm,dif_neg sl,dif_pos sm] at same
            have values := congrArg (fun k : Fin (q+1) => k.val) (Q.injective same)
            change j.val+t.val-i.val-1=j.val+s.val-i.val-1 at values
            exact Fin.ext (by omega)
          · simp only [detourVertex,dif_neg tl,dif_pos tm,dif_neg sl,dif_neg sm] at same
            exact False.elim (apart _ _ same.symm)
      · by_cases sl : s.val ≤ i.val
        · simp only [detourVertex,dif_neg tl,dif_neg tm,dif_pos sl] at same
          have values := congrArg (fun k : Fin (p+1) => k.val) (P.injective same)
          change t.val-2=s.val at values
          exact False.elim (by omega)
        · by_cases sm : s.val ≤ i'.val+1
          · simp only [detourVertex,dif_neg tl,dif_neg tm,dif_neg sl,dif_pos sm] at same
            exact False.elim (apart _ _ same)
          · simp only [detourVertex,dif_neg tl,dif_neg tm,dif_neg sl,dif_neg sm] at same
            have values := congrArg (fun k : Fin (p+1) => k.val) (P.injective same)
            change t.val-2=s.val-2 at values
            exact Fin.ext (by omega)
  step := by
    intro t
    by_cases before : t.val < i.val
    · have old := P.step ⟨t.val,by omega⟩
      simpa only [detourVertex,dif_pos (show t.val ≤ i.val by omega),
        dif_pos (show t.val+1 ≤ i.val by omega)] using old
    · by_cases first : t.val=i.val
      · have qIndex : j.val+(t.val+1)-i.val-1=j.val := by omega
        have pIndex : (⟨t.val,by omega⟩ : Fin (p+1))=i := Fin.ext first
        simpa only [detourVertex,dif_pos (show t.val ≤ i.val by omega),
          dif_neg (show ¬t.val+1 ≤ i.val by omega),dif_pos (show t.val+1 ≤ i'.val+1 by omega),
          qIndex,pIndex] using enter
      · by_cases middle : t.val ≤ i'.val
        · have next : j.val+(t.val+1)-i.val-1=(j.val+t.val-i.val-1)+1 := by omega
          have old := Q.step ⟨j.val+t.val-i.val-1,by omega⟩
          simpa only [detourVertex,dif_neg (show ¬t.val ≤ i.val by omega),
            dif_pos (show t.val ≤ i'.val+1 by omega),dif_neg (show ¬t.val+1 ≤ i.val by omega),
            dif_pos (show t.val+1 ≤ i'.val+1 by omega),next] using old
        · by_cases last : t.val=i'.val+1
          · have qIndex : j.val+t.val-i.val-1=j'.val := by omega
            have pIndex : t.val+1-2=i'.val := by omega
            simpa only [detourVertex,dif_neg (show ¬t.val ≤ i.val by omega),
              dif_pos (show t.val ≤ i'.val+1 by omega),dif_neg (show ¬t.val+1 ≤ i.val by omega),
              dif_neg (show ¬t.val+1 ≤ i'.val+1 by omega),qIndex,pIndex] using symmetric exit
          · have next : t.val+1-2=(t.val-2)+1 := by omega
            have old := P.step ⟨t.val-2,by omega⟩
            simpa only [detourVertex,dif_neg (show ¬t.val ≤ i.val by omega),
              dif_neg (show ¬t.val ≤ i'.val+1 by omega),dif_neg (show ¬t.val+1 ≤ i.val by omega),
              dif_neg (show ¬t.val+1 ≤ i'.val+1 by omega),next] using old

/-- Comb sweep on physical simple paths: exactly two additional edges,
the same prescribed endpoints, and no vertex outside P∪Q. -/
theorem extend_two {V : Type u} {edge : V→V→Prop} {p q : Nat}
    (symmetric : ∀ {x y},edge x y→edge y x)
    (P : Path edge (p+1)) (Q : Path edge (q+1))
    (apart : ∀i j,P.vertex i≠Q.vertex j)
    (dense : p+q+1 < contactCount P Q) :
    ∃R : Path edge (p+3),
      R.vertex ⟨0,by omega⟩=P.vertex ⟨0,by omega⟩ ∧
      R.vertex ⟨p+2,by omega⟩=P.vertex ⟨p,by omega⟩ ∧
      ∀t,(∃i,R.vertex t=P.vertex i) ∨ (∃j,R.vertex t=Q.vertex j) := by
  obtain ⟨i,i',j,j',ordered,qOrdered,gap,enter,exit⟩ := recruit_diagonal P Q dense
  let R := detour symmetric P Q apart i i' j j' ordered qOrdered gap enter exit
  refine ⟨R,?_,?_,?_⟩
  · simp only [R,detour,detourVertex,dif_pos (show 0 ≤ i.val by omega)]
  · simp only [R,detour,detourVertex,dif_neg (show ¬p+2 ≤ i.val by omega),
      dif_neg (show ¬p+2 ≤ i'.val+1 by omega),show p+2-2=p by omega]
  · intro t
    dsimp only [R,detour]
    by_cases before : t.val ≤ i.val
    · exact Or.inl ⟨⟨t.val,by omega⟩,by simp only [detourVertex,dif_pos before]⟩
    · by_cases middle : t.val ≤ i'.val+1
      · exact Or.inr ⟨⟨j.val+t.val-i.val-1,by omega⟩,
          by simp only [detourVertex,dif_neg before,dif_pos middle]⟩
      · exact Or.inl ⟨⟨t.val-2,by omega⟩,
          by simp only [detourVertex,dif_neg before,dif_neg middle]⟩

#check Erdos556External.CombSweep.extend_two
#print axioms Erdos556External.CombSweep.extend_two
end Erdos556External.CombSweep
