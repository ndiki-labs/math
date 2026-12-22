module
import all Erdos556External.ShortTailFidelity

/-! Private #556, Christian Hissibini. Actual geometric consumers of the
two direct and two singleton three-position profiles. Candidate only.+-/
namespace Erdos556External.AlternatingCycleWindow
open RamseyC9 ExteriorBlockReduction ShortTailProfiles
set_option autoImplicit false

theorem Prepared.short_values_two {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (w : Fin N) (code : P.shortCode w=2) :
    P.blueContact w 0=false ∧ P.blueContact w 1=true ∧ P.blueContact w 2=false :=
  (decode3 _ _ _).1 code

theorem Prepared.short_values_five {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (w : Fin N) (code : P.shortCode w=5) :
    P.blueContact w 0=true ∧ P.blueContact w 1=false ∧ P.blueContact w 2=true :=
  (decode3 _ _ _).2.1 code

theorem Prepared.short_values_seven {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (w : Fin N) (code : P.shortCode w=7) :
    P.blueContact w 0=true ∧ P.blueContact w 1=true ∧ P.blueContact w 2=true :=
  (decode3 _ _ _).2.2 code

private theorem short_step_zero {L : Nat} (base : Fin L) : cycleStep base 0=base := by
  apply Fin.ext
  change (base.val+0)%L=base.val
  rw [Nat.add_zero,Nat.mod_eq_of_lt base.isLt]

theorem Prepared.short_forced_middle_chord {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (w : Fin N) (inside : w∈P.E) (code : P.shortCode w=2) :
    (if P.red_first then H else G).Adj
      (P.cycle (cycleStep P.window.base P.window.lastOffset)) (P.cycle (P.tailPosition 1)) := by
  have values := P.short_values_two w code
  have first := P.short_red_contact covers w inside (0 : Fin 3) values.1
  have last := P.short_red_contact covers w inside (2 : Fin 3) values.2.2
  have far : cycleStep (P.tailPosition (0 : Fin 4)) 2=P.tailPosition (2 : Fin 4) := by
    unfold Prepared.tailPosition
    rw [cycleStep_add]
    apply congrArg (cycleStep P.window.base)
    change P.window.lastOffset+1+0+2=P.window.lastOffset+1+2
    omega
  have chord := MaximalCycleChordForcing.backward_chord_blue P.four
    (if P.red_first then G else H) (if P.red_first then H else G) (P.cover_red_blue covers)
    P.cycle P.cycle_injective P.red_rim P.red_cycle_maximum (P.tailPosition 0) w (P.outside w inside)
    (by rw [short_step_zero];exact first) (by rw [far];exact last)
  have before : cycleStep (P.tailPosition (0 : Fin 4)) (P.length-1)=
      cycleStep P.window.base P.window.lastOffset := by
    unfold Prepared.tailPosition
    rw [cycleStep_add]
    change cycleStep P.window.base (P.window.lastOffset+1+0+(P.length-1))=_
    rw [show P.window.lastOffset+1+0+(P.length-1)=P.window.lastOffset+P.length by have := P.four;omega,
      ←cycleStep_add,cycleStep_period]
  have after : cycleStep (P.tailPosition (0 : Fin 4)) 1=P.tailPosition (1 : Fin 4) := by
    unfold Prepared.tailPosition
    rw [cycleStep_add]
    apply congrArg (cycleStep P.window.base)
    change P.window.lastOffset+1+0+1=P.window.lastOffset+1+1
    omega
  rwa [before,after] at chord

theorem Prepared.close_short_direct_two_five {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (room : P.window.lastOffset+4≤P.length) (u : Fin N) (inside : u∈P.E)
    (avoid : ∀ k,u≠P.path.vertex k) (codeU : P.shortCode u=2)
    (codeA : P.shortCode (P.window.outer 0)=5)
    (codeB : P.shortCode (P.window.outer (Fin.last P.window.anchors))=5)
    (direct : (if P.red_first then H else G).Adj u (P.window.outer (Fin.last P.window.anchors))) :
    ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4) := by
  let B := if P.red_first then H else G
  let mid := P.cycle (P.tailPosition (1 : Fin 4))
  let far := P.cycle (P.tailPosition (2 : Fin 4))
  let oldEnd := P.window.outer (Fin.last P.window.anchors)
  have smallMid : P.window.lastOffset+2<P.length := by omega
  have smallFar : P.window.lastOffset+3<P.length := by omega
  have midOut : ∀ k,mid≠P.path.vertex k := P.cycle_position_outside_path _ (by omega) smallMid
  have farOut : ∀ k,far≠P.path.vertex k := P.cycle_position_outside_path _ (by omega) smallFar
  have off (w : Fin N) (outside : ∀ k,w≠P.path.vertex k) : ∀ k,w≠P.withoutLastOuter.vertex k := by
    intro k;rw [P.withoutLast_vertex];exact outside _
  have uEnd : u≠oldEnd := by simpa only [P.path.last] using avoid (Fin.last (2*P.window.anchors))
  have valuesU := P.short_values_two u codeU
  have valuesA := P.short_values_five _ codeA
  have valuesB := P.short_values_five _ codeB
  have actual : ContainsExact B (2*P.window.anchors-1+5) := by
    apply FourConnectorCycle.cycle_from_four_fresh_vertices B P.withoutLastOuter
      (by have := P.window.positive;omega) mid u oldEnd far
    · exact Ne.symm (P.outside u inside _)
    · exact Ne.symm (P.outside oldEnd (P.window.outer_mem _) _)
    · exact P.cycle_positions_ne (P.window.lastOffset+2) (P.window.lastOffset+3) smallMid smallFar (by omega)
    · exact uEnd
    · exact P.outside u inside _
    · exact P.outside oldEnd (P.window.outer_mem _) _
    · exact off mid midOut
    · exact off u avoid
    · exact P.withoutLast_old_end_fresh
    · exact off far farOut
    · exact P.short_forced_middle_chord covers u inside codeU
    · exact B.symmetric ((P.blueContact_true u 1).mp valuesU.2.1)
    · exact direct
    · exact (P.blueContact_true _ 2).mp valuesB.2.2
    · exact B.symmetric ((P.blueContact_true _ 2).mp valuesA.2.2)
  have length : 2*P.window.anchors-1+5=2*P.window.anchors+4 := by have := P.window.positive;omega
  rwa [length] at actual

theorem Prepared.close_short_direct_endpoints_two {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (room : P.window.lastOffset+4≤P.length) (u : Fin N) (inside : u∈P.E)
    (avoid : ∀ k,u≠P.path.vertex k)
    (codeA : P.shortCode (P.window.outer 0)=2)
    (codeB : P.shortCode (P.window.outer (Fin.last P.window.anchors))=2)
    (directFirst : (if P.red_first then H else G).Adj u (P.window.outer 0))
    (directLast : (if P.red_first then H else G).Adj u (P.window.outer (Fin.last P.window.anchors))) :
    ContainsExact (if P.red_first then H else G) (2*P.window.anchors+3) := by
  let B := if P.red_first then H else G
  let mid := P.cycle (P.tailPosition (1 : Fin 4))
  let oldEnd := P.window.outer (Fin.last P.window.anchors)
  have small : P.window.lastOffset+2<P.length := by omega
  have midOut : ∀ k,mid≠P.path.vertex k := P.cycle_position_outside_path _ (by omega) small
  have off (w : Fin N) (outside : ∀ k,w≠P.path.vertex k) : ∀ k,w≠P.withoutLastOuter.vertex k := by
    intro k;rw [P.withoutLast_vertex];exact outside _
  have uEnd : u≠oldEnd := by simpa only [P.path.last] using avoid (Fin.last (2*P.window.anchors))
  have actual := SimplePathClosure.close_through_three_clean_vertices B P.withoutLastOuter
    (by have := P.window.positive;omega) mid oldEnd u (off mid midOut)
    P.withoutLast_old_end_fresh (off u avoid)
    (Ne.symm (P.outside oldEnd (P.window.outer_mem _) _))
    (Ne.symm (P.outside u inside _)) (Ne.symm uEnd)
    (P.short_forced_middle_chord covers _ (P.window.outer_mem 0) codeA)
    (B.symmetric ((P.blueContact_true _ 1).mp (P.short_values_two _ codeB).2.1))
    (B.symmetric directLast) directFirst
  have length : 2*P.window.anchors-1+4=2*P.window.anchors+3 := by have := P.window.positive;omega
  rwa [length] at actual

end Erdos556External.AlternatingCycleWindow
