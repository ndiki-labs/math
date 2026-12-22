module
import all Erdos556External.SingletonExceptionalProfiles

/-! Private #556, Christian Hissibini. Actual boundary profile U10/A13/B13.
Fifth unused position or cyclic return to the first anchor, q=1 included.
Candidate, not admitted.
-/
namespace Erdos556External.AlternatingCycleWindow
open RamseyC9 ExteriorBlockReduction ClosureContactProfiles
set_option autoImplicit false

theorem Prepared.close_code10_code13 {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (room : P.window.lastOffset+5≤P.length) (u : Fin N) (inside : u∈P.E)
    (avoid : ∀ k,u≠P.path.vertex k) (codeU : P.contactCode u=10)
    (codeA : P.contactCode (P.window.outer 0)=13)
    (codeB : P.contactCode (P.window.outer (Fin.last P.window.anchors))=13) :
    ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4) := by
  let R := if P.red_first then G else H
  let B := if P.red_first then H else G
  let T := cycleStep P.window.base P.window.lastOffset
  let p0 := P.tailPosition (⟨0,by decide⟩ : Fin 4)
  let p1 := P.tailPosition (⟨1,by decide⟩ : Fin 4)
  let p2 := P.tailPosition (⟨2,by decide⟩ : Fin 4)
  let p3 := P.tailPosition (⟨3,by decide⟩ : Fin 4)
  let oldStart := P.window.outer 0
  have r3 : R.Adj u (P.cycle p3) := P.contact_code_red covers u inside 10 codeU (⟨3,by decide⟩ : Fin 4) (by decide)
  have after3 := MaximalCycleClosingWindows.blue_next_to_red P.four R B (P.cover_red_blue covers)
    P.cycle P.cycle_injective P.red_rim P.red_cycle_maximum p3 u (P.outside u inside) r3
  have small0 : P.window.lastOffset+1<P.length := by omega
  have small3 : P.window.lastOffset+4<P.length := by omega
  by_cases short : P.length=P.window.lastOffset+5
  · have turn : cycleStep p3 1=P.window.base := by
      change cycleStep (cycleStep P.window.base (P.window.lastOffset+4)) 1=P.window.base
      rw [cycleStep_add,show P.window.lastOffset+4+1=P.length by omega,cycleStep_period]
    have uFirst : B.Adj u (P.cycle P.window.base) := by rw [turn] at after3;exact after3
    have out0 : ∀ k,P.cycle p0≠P.path.vertex k := P.cycle_position_outside_path _ (by omega) small0
    have out3 : ∀ k,P.cycle p3≠P.path.vertex k := P.cycle_position_outside_path _ (by omega) small3
    have n30 : P.cycle p3≠P.cycle p0 :=
      P.cycle_positions_ne (P.window.lastOffset+4) (P.window.lastOffset+1) small3 small0 (by omega)
    have uNotStart : u≠oldStart := by simpa only [P.path.first] using avoid ⟨0,by omega⟩
    have off (v : Fin N) (outside : ∀ k,v≠P.path.vertex k) : ∀ k,v≠P.withoutFirstOuter.vertex k := by
      intro k;rw [P.withoutFirst_vertex];exact outside _
    have actual : ContainsExact B (2*P.window.anchors-1+5) := by
      apply FourConnectorCycle.cycle_from_four_fresh_vertices B P.withoutFirstOuter
        (by have := P.window.positive;omega) (P.cycle p3) oldStart (P.cycle p0) u
      · exact Ne.symm (P.outside oldStart (P.window.outer_mem 0) _)
      · exact n30
      · exact Ne.symm (P.outside u inside _)
      · exact P.outside oldStart (P.window.outer_mem 0) _
      · exact Ne.symm uNotStart
      · exact Ne.symm (P.outside u inside _)
      · exact off _ out3
      · exact P.withoutFirst_old_start_fresh
      · exact off _ out0
      · exact off u avoid
      · exact P.contact_code_blue _ 13 codeB (⟨3,by decide⟩ : Fin 4) (by decide)
      · exact B.symmetric (P.contact_code_blue _ 13 codeA (⟨3,by decide⟩ : Fin 4) (by decide))
      · exact P.contact_code_blue _ 13 codeA (⟨0,by decide⟩ : Fin 4) (by decide)
      · exact B.symmetric (P.contact_code_blue u 10 codeU (⟨0,by decide⟩ : Fin 4) (by decide))
      · exact uFirst
    have length : 2*P.window.anchors-1+5=2*P.window.anchors+4 := by have := P.window.positive;omega
    rwa [length] at actual
  · have long : P.window.lastOffset+6≤P.length := by omega
    apply Classical.byContradiction
    intro noCycle
    let p4 := cycleStep T 5
    let extra := P.cycle p4
    have extraSmall : P.window.lastOffset+5<P.length := by omega
    have uExtra : B.Adj u extra := by
      simpa only [extra,p4,p3,Prepared.tailPosition,T,cycleStep_add,Nat.add_assoc] using after3
    have lastCommon : B.Adj u (P.cycle (cycleStep P.window.base (P.window.lastOffset+1))) ∧
        B.Adj (P.window.outer (Fin.last P.window.anchors))
          (P.cycle (cycleStep P.window.base (P.window.lastOffset+1))) :=
      ⟨P.contact_code_blue u 10 codeU (⟨0,by decide⟩ : Fin 4) (by decide),
       P.contact_code_blue _ 13 codeB (⟨0,by decide⟩ : Fin 4) (by decide)⟩
    have notAExtra : ¬B.Adj oldStart extra := by
      intro edge
      have firstCommon : B.Adj u (P.cycle (cycleStep P.window.base (P.window.lastOffset+5))) ∧
          B.Adj oldStart (P.cycle (cycleStep P.window.base (P.window.lastOffset+5))) := by
        simpa only [extra,p4,T,cycleStep_add] using (show B.Adj u extra ∧ B.Adj oldStart extra from ⟨uExtra,edge⟩)
      exact noCycle (P.close_at_two_unused_positions u inside avoid
        (P.window.lastOffset+5) (P.window.lastOffset+1) (by omega) (by omega) extraSmall small0
        (by omega) firstCommon lastCommon)
    have aExtra : R.Adj oldStart extra := by
      rcases P.cover_red_blue covers oldStart extra (P.outside oldStart (P.window.outer_mem 0) p4) with red | blue
      · exact red
      · exact False.elim (notAExtra blue)
    have a2 := P.contact_code_red covers oldStart (P.window.outer_mem 0) 13 codeA (⟨2,by decide⟩ : Fin 4) (by decide)
    have first : R.Adj oldStart (P.cycle (cycleStep p2 0)) := by
      simpa only [R,p2,Prepared.tailPosition,cycleStep_add,Nat.add_zero] using a2
    have second : R.Adj oldStart (P.cycle (cycleStep p2 2)) := by
      simpa only [R,extra,p4,T,p2,Prepared.tailPosition,cycleStep_add,Nat.add_assoc] using aExtra
    have middle : R.Adj u (P.cycle (cycleStep p2 1)) := by
      simpa only [R,p2,p3,Prepared.tailPosition,cycleStep_add,Nat.add_assoc] using r3
    have uNotStart : u≠oldStart := by simpa only [P.path.first] using avoid ⟨0,by omega⟩
    have forbidden := MaximalCycleReplacement.two_contacts_forbid_backward_contacts (by omega) R P.cycle
      P.cycle_injective P.red_rim P.red_cycle_maximum p2 oldStart u
      (P.outside oldStart (P.window.outer_mem 0)) (P.outside u inside) uNotStart
      first second middle 1 (Or.inl rfl)
    have turn : cycleStep p2 (P.length-1)=p1 := by
      change cycleStep (cycleStep P.window.base (P.window.lastOffset+3)) (P.length-1)=
        cycleStep P.window.base (P.window.lastOffset+2)
      calc
        cycleStep (cycleStep P.window.base (P.window.lastOffset+3)) (P.length-1)=
            cycleStep P.window.base (P.window.lastOffset+3+(P.length-1)) := cycleStep_add _ _ _
        _=cycleStep P.window.base ((P.window.lastOffset+2)+P.length) := congrArg (cycleStep P.window.base) (by omega)
        _=cycleStep (cycleStep P.window.base (P.window.lastOffset+2)) P.length := (cycleStep_add _ _ _).symm
        _=cycleStep P.window.base (P.window.lastOffset+2) := cycleStep_period _
    rw [turn] at forbidden
    have u1 : B.Adj u (P.cycle p1) := by
      rcases P.cover_red_blue covers u _ (P.outside u inside p1) with red | blue
      · exact False.elim (forbidden red)
      · exact blue
    have firstCommon : B.Adj u (P.cycle (cycleStep P.window.base (P.window.lastOffset+2))) ∧
        B.Adj oldStart (P.cycle (cycleStep P.window.base (P.window.lastOffset+2))) :=
      ⟨u1,P.contact_code_blue _ 13 codeA (⟨1,by decide⟩ : Fin 4) (by decide)⟩
    exact noCycle (P.close_at_two_unused_positions u inside avoid
      (P.window.lastOffset+2) (P.window.lastOffset+1) (by omega) (by omega) (by omega) small0
      (by omega) firstCommon lastCommon)

#check Prepared.close_code10_code13
end Erdos556External.AlternatingCycleWindow
