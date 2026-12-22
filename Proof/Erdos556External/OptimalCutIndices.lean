module
import all Erdos556External.OptimalWitnessOrder

/-! Private #556, Christian Hissibini.
Extract the three literal pieces at two indexed steps of a minimum-weak
order. A strong tail connection forbids an allowed head connection, by the
compiled reversal. This supplies the optimization premise of the matching
triangle argument rather than assuming that premise.
-/
namespace Erdos556External.OptimalCutIndices

open Erdos556Splices OptimalWitnessOrder
universe u

theorem split_at_two_steps {V : Type u} (vertices : List V) (i j : Nat)
    (ordered : i < j) (inside : j+1 < vertices.length) :
    ∃ left middle right : List V,
      left++middle++right=vertices ∧ left.head?=vertices.head? ∧ right.getLast?=vertices.getLast? ∧
      left.getLast?=some vertices[i] ∧ middle.head?=some vertices[i+1] ∧
      middle.getLast?=some vertices[j] ∧ right.head?=some vertices[j+1] := by
  let left := vertices.take (i+1)
  let middle := (vertices.drop (i+1)).take (j-i)
  let right := vertices.drop (j+1)
  have split : left++middle++right=vertices := by
    have mid := List.take_append_drop (j-i) (vertices.drop (i+1))
    rw [List.drop_drop,show i+1+(j-i)=j+1 by omega] at mid
    change vertices.take (i+1)++(vertices.drop (i+1)).take (j-i)++vertices.drop (j+1)=vertices
    rw [List.append_assoc,mid,List.take_append_drop]
  refine ⟨left,middle,right,split,?_,?_,?_,?_,?_,?_⟩
  · simp [left,List.head?_take]
  · simp [right,List.getLast?_drop,show ¬ vertices.length ≤ j+1 by omega]
  · simp [left,List.getLast?_take,List.getElem?_eq_getElem (show i < vertices.length by omega)]
  · rw [List.head?_take,if_neg (by omega),List.head?_drop,List.getElem?_eq_getElem (by omega)]
  · have index : i+1+(j-i-1)=j := by omega
    simp [middle,List.getLast?_take,show j-i ≠ 0 by omega,List.getElem?_drop,index,
      List.getElem?_eq_getElem (show j < vertices.length by omega)]
  · exact (List.head?_drop.trans (List.getElem?_eq_getElem inside))

theorem minimum_forbids_two_connections {V : Type u}
    (edge : V → V → Prop) (weak : V → V → Bool)
    (edgeSymm : ∀ {x y}, edge x y → edge y x)
    (weakSymm : ∀ x y, weak x y=weak y x)
    (family : List V) (first last : V) (order : List V)
    (good : Good edge family first last order)
    (minimal : ∀ other,Good edge family first last other → weakCount weak order ≤ weakCount weak other)
    (i j : Nat) (ordered : i < j) (inside : j+1 < order.length)
    (weakOne : weak order[i] order[i+1]=true)
    (weakTwo : weak order[j] order[j+1]=true)
    (strongTails : weak order[i] order[j]=false)
    (tailConnection : edge order[i] order[j]) :
    ¬ edge order[i+1] order[j+1] := by
  intro headConnection
  obtain ⟨left,middle,right,split,start,finish,leftEnd,midStart,midEnd,rightStart⟩ :=
    split_at_two_steps order i j ordered inside
  have simple : Simple edge (left++middle++right) := split ▸ good.2.1
  have firstEq : left.head?=some first := start.trans good.2.2.1
  have lastEq : right.getLast?=some last := finish.trans good.2.2.2
  obtain ⟨changedSimple,permutation,changedFirst,changedLast,improved⟩ :=
    two_cut_reversal edge weak edgeSymm weakSymm left middle right first last
      order[i] order[i+1] order[j] order[j+1] simple firstEq lastEq leftEnd midStart midEnd
      rightStart weakOne weakTwo strongTails tailConnection headConnection
  have changedGood : Good edge family first last (left++middle.reverse++right) :=
    ⟨permutation.trans (split ▸ good.1),changedSimple,changedFirst,changedLast⟩
  have bound := minimal _ changedGood
  rw [split] at improved
  omega

#check split_at_two_steps
#print axioms split_at_two_steps
#check minimum_forbids_two_connections
#print axioms minimum_forbids_two_connections

end Erdos556External.OptimalCutIndices
