module
import all Erdos556External.ShortTailCycleConsumers

/-! Private #556, Christian Hissibini. Real singleton consumers for
exactly three unused cycle positions; cyclic opening andq1 included.+-/
namespace Erdos556External.AlternatingCycleWindow
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

theorem Prepared.close_short_singleton_two_seven {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (boundary : P.window.lastOffset+4=P.length) (u : Fin N) (inside : u∈P.E)
    (avoid : ∀ k,u≠P.path.vertex k) (codeU : P.shortCode u=2)
    (codeA : P.shortCode (P.window.outer 0)=7)
    (codeB : P.shortCode (P.window.outer (Fin.last P.window.anchors))=7) :
    ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4) := by
  let B := if P.red_first then H else G
  let x1 := P.cycle (P.tailPosition (1 : Fin 4))
  let x2 := P.cycle (P.tailPosition (2 : Fin 4))
  let oldStart := P.window.outer 0
  have valuesU := P.short_values_two u codeU
  have valuesA := P.short_values_seven _ codeA
  have valuesB := P.short_values_seven _ codeB
  have red := P.short_red_contact covers u inside (2 : Fin 3) valuesU.2.2
  have turn : cycleStep (P.tailPosition (2 : Fin 4)) 1=P.window.base := by
    unfold Prepared.tailPosition
    rw [cycleStep_add]
    change cycleStep P.window.base (P.window.lastOffset+1+2+1)=P.window.base
    rw [show P.window.lastOffset+1+2+1=P.length by omega,cycleStep_period]
  have next := MaximalCycleClosingWindows.blue_next_to_red P.four
    (if P.red_first then G else H) B (P.cover_red_blue covers) P.cycle P.cycle_injective
    P.red_rim P.red_cycle_maximum (P.tailPosition 2) u (P.outside u inside) red
  rw [turn] at next
  have small1 : P.window.lastOffset+2<P.length := by omega
  have small2 : P.window.lastOffset+3<P.length := by omega
  have out1 : ∀ k,x1≠P.path.vertex k := P.cycle_position_outside_path _ (by omega) small1
  have out2 : ∀ k,x2≠P.path.vertex k := P.cycle_position_outside_path _ (by omega) small2
  have off (w : Fin N) (outside : ∀ k,w≠P.path.vertex k) : ∀ k,w≠P.withoutFirstOuter.vertex k := by
    intro k;rw [P.withoutFirst_vertex];exact outside _
  have startU : oldStart≠u := by
    exact Ne.symm (by simpa only [P.path.first] using avoid ⟨0,by omega⟩)
  have actual : ContainsExact B (2*P.window.anchors-1+5) := by
    apply FourConnectorCycle.cycle_from_four_fresh_vertices B P.withoutFirstOuter
      (by have := P.window.positive;omega) x2 oldStart x1 u
    · exact Ne.symm (P.outside oldStart (P.window.outer_mem 0) _)
    · exact P.cycle_positions_ne (P.window.lastOffset+3) (P.window.lastOffset+2) small2 small1 (by omega)
    · exact Ne.symm (P.outside u inside _)
    · exact P.outside oldStart (P.window.outer_mem 0) _
    · exact startU
    · exact Ne.symm (P.outside u inside _)
    · exact off x2 out2
    · exact P.withoutFirst_old_start_fresh
    · exact off x1 out1
    · exact off u avoid
    · exact (P.blueContact_true _ 2).mp valuesB.2.2
    · exact B.symmetric ((P.blueContact_true _ 2).mp valuesA.2.2)
    · exact (P.blueContact_true _ 1).mp valuesA.2.1
    · exact B.symmetric ((P.blueContact_true u 1).mp valuesU.2.1)
    · exact next
  have length : 2*P.window.anchors-1+5=2*P.window.anchors+4 := by have := P.window.positive;omega
  rwa [length] at actual

theorem Prepared.short_singleton_endpoints_two_impossible {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (u : Fin N) (inside : u∈P.E) (avoid : ∀ k,u≠P.path.vertex k)
    (codeA : P.shortCode (P.window.outer 0)=2)
    (codeB : P.shortCode (P.window.outer (Fin.last P.window.anchors))=2)
    (redFirst : (if P.red_first then G else H).Adj u (P.window.outer 0))
    (redLast : (if P.red_first then G else H).Adj u (P.window.outer (Fin.last P.window.anchors))) : False := by
  let R := if P.red_first then G else H
  let A := P.window.outer 0
  let B := P.window.outer (Fin.last P.window.anchors)
  have Au : A≠u := by exact Ne.symm (by simpa only [P.path.first] using avoid ⟨0,by omega⟩)
  have uB : u≠B := by simpa only [P.path.last] using avoid (Fin.last (2*P.window.anchors))
  have AB : A≠B := by
    intro equal
    have indices := P.window.outer_injective equal
    have values := congrArg (fun i : Fin (P.window.anchors+1) => i.val) indices
    change 0=P.window.anchors at values
    have := P.window.positive
    omega
  have first := P.short_red_contact covers A (P.window.outer_mem 0) (0 : Fin 3)
    (P.short_values_two A codeA).1
  have last := P.short_red_contact covers B (P.window.outer_mem _) (2 : Fin 3)
    (P.short_values_two B codeB).2.2
  have far : cycleStep (P.tailPosition (0 : Fin 4)) 2=P.tailPosition (2 : Fin 4) := by
    unfold Prepared.tailPosition
    rw [cycleStep_add]
    apply congrArg (cycleStep P.window.base)
    change P.window.lastOffset+1+0+2=P.window.lastOffset+1+2
    omega
  exact ExteriorChainEar.forbid_three_exterior_vertices P.four R P.cycle P.cycle_injective
    P.red_rim P.red_cycle_maximum (P.tailPosition 0) A u B Au AB uB
    (P.outside A (P.window.outer_mem 0)) (P.outside u inside) (P.outside B (P.window.outer_mem _))
    (R.symmetric first) (R.symmetric redFirst) redLast (by rw [far];exact last)

end Erdos556External.AlternatingCycleWindow
