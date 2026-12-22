module
import all C7NinePack
import all C7TenFinish
import all C7TenGift
namespace Erdos556External.C7TeamClosure
open Erdos556 RamseyC9 ExteriorBlockReduction C7NoGift C7CoreSecond
open C7OuterProfile C7OuterConditions C7NinePack
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3200000

theorem eliminate (G : Graph 25) (free : ¬ContainsExact G 7) (ng : NoGift G)
    (dense : 100≤G.edgeCount) : False := by
  obtain ⟨A,B,w⟩ := assembled free ng dense
  by_cases big : 10≤(grow G B A).card
  · exact C7TenFinish.contradiction (G:=G) (L:=grow G A B) (R:=grow G B A)
      w.small big w.upper w.disjoint w.independent w.independent' free ng (conditions w free dense)
  have high := w.reserve.2
  rw [Finset.card_compl,Fintype.card_fin,Finset.card_union_of_disjoint w.disjoint] at high
  have := w.ordered
  exact balanced w free ng dense (by omega)

private theorem count (l : List (Fin 3)) :
    l.count 0+l.count 1+l.count 2=l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have classify : x=0 ∨ x=1 ∨ x=2 := (by decide : ∀ i : Fin 3,i=0 ∨ i=1 ∨ i=2) x
    rcases classify with rfl | rfl | rfl <;> simp [List.count_cons] <;> omega

private theorem colour_sum (colour : Erdos556.EdgeColouring 25) (symm : ∀ u v,colour u v=colour v u) :
    (colourGraph colour symm 0).edgeCount+
      (colourGraph colour symm 1).edgeCount+
      (colourGraph colour symm 2).edgeCount=300 := by
  let word := (edgePairs 25).map (fun e=>colour e.1 e.2)
  have measure (c : Fin 3) : (colourGraph colour symm c).edgeCount=word.count c := by
    classical
    unfold RamseyC9.Graph.edgeCount word
    rw [List.count_eq_countP,List.countP_map]
    apply List.countP_congr
    intro edge member
    simp [colourGraph,Fin.ne_of_lt (edgePairs_lt_of_mem member)]
  simp_rw [measure]
  have counted := count word
  exact counted.trans (by simp only [word,List.length_map];decide +kernel)

theorem ramsey : Erdos556.RamseyProperty 7 25 := by
  classical
  intro colour symm
  by_contra avoid
  have few (c : Fin 3) : (colourGraph colour symm c).edgeCount<100 := by
    apply Nat.lt_of_not_ge
    refine eliminate _ ?_ (C7TenGift.noGift colour symm c avoid)
    rintro ⟨f,one,edges⟩
    exact avoid ⟨f,one,c,fun i=>(edges i).2⟩
  have s := colour_sum colour symm
  have a := few 0
  have b := few 1
  have c := few 2
  omega

#print axioms eliminate
#print axioms ramsey
end Erdos556External.C7TeamClosure
