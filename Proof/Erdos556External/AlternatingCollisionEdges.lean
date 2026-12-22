module
import all Erdos556External.AlternatingWindowClosure
import all Erdos556External.MaximalCycleClosingWindows

/-! Private #556, Christian Hissibini. Necessary singleton consumer:
the reserve-to-endpoint edges are derived, not supplied. Candidate.
-/
namespace Erdos556External.AlternatingCycleWindow
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

theorem Prepared.blue_edge_of_singleton_common_tail {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (u v : Fin N) (uIn : u∈P.E) (vIn : v∈P.E) (different : u≠v) (z : Fin 4)
    (unique : ∀ i : Fin 4,P.commonTail u v i → i=z) :
    (if P.red_first then H else G).Adj u v := by
  let R := if P.red_first then G else H
  let B := if P.red_first then H else G
  have cover : ∀ x y,x≠y → R.Adj x y ∨ B.Adj x y := by
    intro x y apart
    rcases covers x y apart with first | second
    · cases flag : P.red_first <;> simp [R,B,flag,first]
    · cases flag : P.red_first <;> simp [R,B,flag,second]
  have maximal : ¬R.HasCycleAtLeast (P.length+1) := by
    cases flag : P.red_first
    · simpa [R,flag] using P.max_second
    · simpa [R,flag] using P.max_first
  rcases cover u v different with red | blue
  · let start : Nat := if z.val<2 then 2 else 0
    have startSmall : start≤2 := by unfold start;split <;> omega
    have away : ∀ i : Fin 2,start+i.val≠z.val := by
      intro i
      have bound := i.isLt
      have zBound := z.isLt
      unfold start
      split <;> omega
    obtain ⟨i,edges⟩ := MaximalCycleClosingWindows.common_two_from_red_exterior_edge P.four R B cover
      P.cycle P.cycle_injective P.red_rim maximal (cycleStep P.window.base (P.window.lastOffset+1+start))
      u v (P.outside u uIn) (P.outside v vIn) different red
    let j : Fin 4 := ⟨start+i.val,by have := i.isLt;omega⟩
    have contact : P.commonTail u v j := by
      simpa only [Prepared.commonTail,Prepared.tailPosition,j,cycleStep_add,Nat.add_assoc] using edges
    have same := congrArg (fun k : Fin 4 => k.val) (unique j contact)
    exact False.elim (away i same)
  · exact blue

theorem recruit_closure_or_blue_reserve_edges_collision {m : Nat} (six : 6≤m) (G H : Graph (3*m+1))
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (noGodd : ¬ContainsExact G (2*m+1)) (noHodd : ¬ContainsExact H (2*m+1))
    (noGeven : ¬ContainsExact G (2*m+2)) (noHeven : ¬ContainsExact H (2*m+2)) :
    ∃ P : Prepared G H m,
      (P.window.anchors+1<m → P.length≤P.window.lastOffset+6 ∧
        (P.length=P.window.lastOffset+6 →
          ∃ k,P.path.vertex k=P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (P.length-1)))) ∧
      (P.window.lastOffset+5≤P.length → ∃ u∈P.E,(∀ k,u≠P.path.vertex k) ∧
        (ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4) ∨
          (if P.red_first then H else G).Adj u (P.window.outer 0) ∧
          (if P.red_first then H else G).Adj u (P.window.outer (Fin.last P.window.anchors)) ∧
          ∃ z : Fin 4,P.commonTail u (P.window.outer 0) z ∧
            P.commonTail u (P.window.outer (Fin.last P.window.anchors)) z ∧
            ∀ j : Fin 4,P.commonTail u (P.window.outer 0) j ∨
              P.commonTail u (P.window.outer (Fin.last P.window.anchors)) j → j=z)) := by
  obtain ⟨P,span,closing⟩ := recruit_closure_or_singleton_collision six G H covers noGodd noHodd noGeven noHeven
  refine ⟨P,span,?_⟩
  intro room
  obtain ⟨u,inE,avoid,either⟩ := closing room
  refine ⟨u,inE,avoid,?_⟩
  rcases either with cycle | ⟨z,first,last,unique⟩
  · exact Or.inl cycle
  · have notFirst : u≠P.window.outer 0 := by simpa only [P.path.first] using avoid ⟨0,by omega⟩
    have notLast : u≠P.window.outer (Fin.last P.window.anchors) := by
      simpa only [P.path.last] using avoid (Fin.last (2*P.window.anchors))
    have firstEdge := P.blue_edge_of_singleton_common_tail covers u _ inE (P.window.outer_mem 0) notFirst z
      (fun i common => unique i (Or.inl common))
    have lastEdge := P.blue_edge_of_singleton_common_tail covers u _ inE (P.window.outer_mem _) notLast z
      (fun i common => unique i (Or.inr common))
    exact Or.inr ⟨firstEdge,lastEdge,z,first,last,unique⟩

#check recruit_closure_or_blue_reserve_edges_collision
end Erdos556External.AlternatingCycleWindow
