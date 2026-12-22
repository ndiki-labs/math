module
import all Erdos556External.SingletonOrdinaryProfiles
import all Erdos556External.MaximalCycleChordForcing

/-! Private #556, Christian Hissibini. Actual exceptional-profile cycle
constructions for KR4.4 with four or more unused positions. Candidate.
No full closure or master claim until all cases and replay pass.
-/
namespace Erdos556External.AlternatingCycleWindow
open RamseyC9 ExteriorBlockReduction ClosureContactProfiles
set_option autoImplicit false

theorem Prepared.last_anchor_edge {N m : Nat} {G H : Graph N} (P : Prepared G H m) :
    (if P.red_first then H else G).Adj (P.cycle (cycleStep P.window.base P.window.lastOffset))
      (P.window.outer (Fin.last P.window.anchors)) := by
  have edge := P.window.right_edge P.window.lastIndex
  have index : P.window.lastIndex.succ=Fin.last P.window.anchors :=
    Fin.ext (show P.window.anchors-1+1=P.window.anchors by have := P.window.positive;omega)
  rw [index] at edge
  exact edge

theorem Prepared.first_anchor_edge {N m : Nat} {G H : Graph N} (P : Prepared G H m) :
    (if P.red_first then H else G).Adj (P.window.outer 0) (P.cycle P.window.base) := by
  have positive := P.window.positive
  have edge := P.path.consecutive ⟨0,by omega⟩
  change (if P.red_first then H else G).Adj (P.path.vertex ⟨0,by omega⟩) (P.path.vertex ⟨1,by omega⟩) at edge
  rw [P.path.first,P.path_first_interior] at edge
  exact edge

theorem Prepared.close_at_two_unused_positions {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (u : Fin N) (inside : u∈P.E) (avoid : ∀ k,u≠P.path.vertex k)
    (r s : Nat) (rAfter : P.window.lastOffset<r) (sAfter : P.window.lastOffset<s)
    (rSmall : r<P.length) (sSmall : s<P.length) (different : r≠s)
    (first : (if P.red_first then H else G).Adj u (P.cycle (cycleStep P.window.base r)) ∧
      (if P.red_first then H else G).Adj (P.window.outer 0) (P.cycle (cycleStep P.window.base r)))
    (last : (if P.red_first then H else G).Adj u (P.cycle (cycleStep P.window.base s)) ∧
      (if P.red_first then H else G).Adj (P.window.outer (Fin.last P.window.anchors))
        (P.cycle (cycleStep P.window.base s))) :
    ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4) := by
  let B := if P.red_first then H else G
  exact SimplePathClosure.close_through_three_clean_vertices B P.path (by have := P.window.positive;omega)
    (P.cycle (cycleStep P.window.base s)) u (P.cycle (cycleStep P.window.base r))
    (P.cycle_position_outside_path s sAfter sSmall) avoid (P.cycle_position_outside_path r rAfter rSmall)
    (Ne.symm (P.outside u inside _)) (P.cycle_positions_ne s r sSmall rSmall (Ne.symm different))
    (P.outside u inside _) last.2 (B.symmetric last.1) first.1 (B.symmetric first.2)

theorem Prepared.close_code10_code7_with_red_anchor {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (room : P.window.lastOffset+5≤P.length) (u : Fin N) (inside : u∈P.E)
    (avoid : ∀ k,u≠P.path.vertex k) (codeU : P.contactCode u=10)
    (codeA : P.contactCode (P.window.outer 0)=7)
    (lastEdge : (if P.red_first then H else G).Adj u (P.window.outer (Fin.last P.window.anchors)))
    (redAnchor : (if P.red_first then G else H).Adj u (P.cycle (cycleStep P.window.base P.window.lastOffset))) :
    ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4) := by
  let R := if P.red_first then G else H
  let B := if P.red_first then H else G
  let T := cycleStep P.window.base P.window.lastOffset
  let x0 := P.cycle (P.tailPosition (⟨0,by decide⟩ : Fin 4))
  let x2 := P.cycle (P.tailPosition (⟨2,by decide⟩ : Fin 4))
  let oldEnd := P.window.outer (Fin.last P.window.anchors)
  have zero : cycleStep T 0=T := by
    apply Fin.ext
    change (T.val+0)%P.length=T.val
    rw [Nat.add_zero,Nat.mod_eq_of_lt T.isLt]
  have u0 : R.Adj u (P.cycle (cycleStep T 0)) := by rw [zero];exact redAnchor
  have u2 := P.red_at_tail_code covers u inside 10 codeU (⟨1,by decide⟩ : Fin 4) (by decide)
  have chord := MaximalCycleChordForcing.forward_chord_blue P.four R B (P.cover_red_blue covers)
    P.cycle P.cycle_injective P.red_rim P.red_cycle_maximum T u (P.outside u inside) u0 u2
  have actualChord : B.Adj x0 x2 := by
    simpa only [x0,x2,Prepared.tailPosition,T,cycleStep_add,Nat.add_assoc] using chord
  have uNotEnd : u≠oldEnd := by simpa only [P.path.last] using avoid (Fin.last (2*P.window.anchors))
  have small0 : P.window.lastOffset+1<P.length := by omega
  have small2 : P.window.lastOffset+3<P.length := by omega
  have out0 : ∀ k,x0≠P.path.vertex k := P.cycle_position_outside_path _ (by omega) small0
  have out2 : ∀ k,x2≠P.path.vertex k := P.cycle_position_outside_path _ (by omega) small2
  have n02 : x0≠x2 := P.cycle_positions_ne (P.window.lastOffset+1) (P.window.lastOffset+3) small0 small2 (by omega)
  have off (v : Fin N) (outside : ∀ k,v≠P.path.vertex k) : ∀ k,v≠P.withoutLastOuter.vertex k := by
    intro k;rw [P.withoutLast_vertex];exact outside _
  have actual : ContainsExact B (2*P.window.anchors-1+5) := by
    apply FourConnectorCycle.cycle_from_four_fresh_vertices B P.withoutLastOuter
      (by have := P.window.positive;omega) oldEnd u x0 x2
    · exact Ne.symm uNotEnd
    · exact P.outside oldEnd (P.window.outer_mem _) _
    · exact P.outside oldEnd (P.window.outer_mem _) _
    · exact P.outside u inside _
    · exact P.outside u inside _
    · exact n02
    · exact P.withoutLast_old_end_fresh
    · exact off u avoid
    · exact off x0 out0
    · exact off x2 out2
    · exact P.last_anchor_edge
    · exact B.symmetric lastEdge
    · exact P.contact_code_blue u 10 codeU (⟨0,by decide⟩ : Fin 4) (by decide)
    · exact actualChord
    · exact B.symmetric (P.contact_code_blue _ 7 codeA (⟨2,by decide⟩ : Fin 4) (by decide))
  have length : 2*P.window.anchors-1+5=2*P.window.anchors+4 := by have := P.window.positive;omega
  rwa [length] at actual

theorem Prepared.close_code14_code5 {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (room : P.window.lastOffset+5≤P.length) (u : Fin N) (inside : u∈P.E)
    (avoid : ∀ k,u≠P.path.vertex k) (codeU : P.contactCode u=14)
    (codeA : P.contactCode (P.window.outer 0)=5)
    (codeB : P.contactCode (P.window.outer (Fin.last P.window.anchors))=5)
    (lastEdge : (if P.red_first then H else G).Adj u (P.window.outer (Fin.last P.window.anchors))) :
    ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4) := by
  let R := if P.red_first then G else H
  let B := if P.red_first then H else G
  let T := cycleStep P.window.base P.window.lastOffset
  let base := cycleStep T 1
  let x1 := P.cycle (P.tailPosition (⟨1,by decide⟩ : Fin 4))
  let x3 := P.cycle (P.tailPosition (⟨3,by decide⟩ : Fin 4))
  let oldEnd := P.window.outer (Fin.last P.window.anchors)
  have zero : cycleStep base 0=base := by
    apply Fin.ext
    change (base.val+0)%P.length=base.val
    rw [Nat.add_zero,Nat.mod_eq_of_lt base.isLt]
  have first : R.Adj (P.window.outer 0) (P.cycle (cycleStep base 0)) := by
    rw [zero]
    exact P.red_at_tail_code covers _ (P.window.outer_mem 0) 5 codeA (⟨0,by decide⟩ : Fin 4) (by decide)
  have second : R.Adj (P.window.outer 0) (P.cycle (cycleStep base 2)) := by
    have edge := P.red_at_tail_code covers _ (P.window.outer_mem 0) 5 codeA (⟨2,by decide⟩ : Fin 4) (by decide)
    simpa only [R,T,base,cycleStep_add,Nat.add_assoc] using edge
  have chord := MaximalCycleChordForcing.backward_chord_blue P.four R B (P.cover_red_blue covers)
    P.cycle P.cycle_injective P.red_rim P.red_cycle_maximum base (P.window.outer 0)
    (P.outside _ (P.window.outer_mem 0)) first second
  have turn : cycleStep base (P.length-1)=T := by
    change cycleStep (cycleStep T 1) (P.length-1)=T
    rw [cycleStep_add,show 1+(P.length-1)=P.length by have := P.four;omega,cycleStep_period]
  have actualChord : B.Adj (P.cycle T) x1 := by
    rw [turn] at chord
    simpa only [base,x1,Prepared.tailPosition,T,cycleStep_add,Nat.add_assoc] using chord
  have uNotEnd : u≠oldEnd := by simpa only [P.path.last] using avoid (Fin.last (2*P.window.anchors))
  have small1 : P.window.lastOffset+2<P.length := by omega
  have small3 : P.window.lastOffset+4<P.length := by omega
  have out1 : ∀ k,x1≠P.path.vertex k := P.cycle_position_outside_path _ (by omega) small1
  have out3 : ∀ k,x3≠P.path.vertex k := P.cycle_position_outside_path _ (by omega) small3
  have n13 : x1≠x3 := P.cycle_positions_ne (P.window.lastOffset+2) (P.window.lastOffset+4) small1 small3 (by omega)
  have off (v : Fin N) (outside : ∀ k,v≠P.path.vertex k) : ∀ k,v≠P.withoutLastOuter.vertex k := by
    intro k;rw [P.withoutLast_vertex];exact outside _
  have actual : ContainsExact B (2*P.window.anchors-1+5) := by
    apply FourConnectorCycle.cycle_from_four_fresh_vertices B P.withoutLastOuter
      (by have := P.window.positive;omega) x1 u oldEnd x3
    · exact Ne.symm (P.outside u inside _)
    · exact Ne.symm (P.outside oldEnd (P.window.outer_mem _) _)
    · exact n13
    · exact uNotEnd
    · exact P.outside u inside _
    · exact P.outside oldEnd (P.window.outer_mem _) _
    · exact off x1 out1
    · exact off u avoid
    · exact P.withoutLast_old_end_fresh
    · exact off x3 out3
    · exact actualChord
    · exact B.symmetric (P.contact_code_blue u 14 codeU (⟨1,by decide⟩ : Fin 4) (by decide))
    · exact lastEdge
    · exact P.contact_code_blue _ 5 codeB (⟨3,by decide⟩ : Fin 4) (by decide)
    · exact B.symmetric (P.contact_code_blue _ 5 codeA (⟨3,by decide⟩ : Fin 4) (by decide))
  have length : 2*P.window.anchors-1+5=2*P.window.anchors+4 := by have := P.window.positive;omega
  rwa [length] at actual

#check Prepared.close_code10_code7_with_red_anchor
#check Prepared.close_code14_code5
end Erdos556External.AlternatingCycleWindow
