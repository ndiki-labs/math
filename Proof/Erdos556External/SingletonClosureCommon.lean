module
import all Erdos556External.AlternatingPathFrames
import all Erdos556External.ClosureProfileConsequences
import all Erdos556External.FourConnectorCycle

/-! Private #556, Christian Hissibini. Actual common KR4.4 singleton
consumer: if the reserve meets the last anchor in blue, construct the
cycle. The second common contact, trimmed path, fresh vertices and all
intersections are derived. Candidate, not admitted.
-/
namespace Erdos556External.AlternatingCycleWindow
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

theorem Prepared.close_singleton_when_reserve_blue_last_anchor {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (room : P.window.lastOffset+5≤P.length) (u : Fin N) (inside : u∈P.E)
    (avoid : ∀ k,u≠P.path.vertex k) (z : Fin 4)
    (first : P.commonTail u (P.window.outer 0) z)
    (last : P.commonTail u (P.window.outer (Fin.last P.window.anchors)) z)
    (unique : ∀ i : Fin 4,P.commonTail u (P.window.outer 0) i ∨
      P.commonTail u (P.window.outer (Fin.last P.window.anchors)) i → i=z)
    (anchor : (if P.red_first then H else G).Adj u (P.cycle (cycleStep P.window.base P.window.lastOffset))) :
    ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4) := by
  obtain ⟨w,different,common⟩ := P.secondary_common_tail covers u inside z first last unique
  let B := if P.red_first then H else G
  let xz := P.cycle (P.tailPosition z)
  let xw := P.cycle (P.tailPosition w)
  let oldEnd := P.window.outer (Fin.last P.window.anchors)
  have zSmall : P.window.lastOffset+1+z.val<P.length := by have := z.isLt;omega
  have wSmall : P.window.lastOffset+1+w.val<P.length := by have := w.isLt;omega
  have zOutside : ∀ k,xz≠P.path.vertex k := P.cycle_position_outside_path _ (by omega) zSmall
  have wOutside : ∀ k,xw≠P.path.vertex k := P.cycle_position_outside_path _ (by omega) wSmall
  have zNeW : xz≠xw := P.cycle_positions_ne _ _ zSmall wSmall (by
    intro equal
    exact different (Fin.ext (show w.val=z.val by omega)))
  have uNeEnd : u≠oldEnd := by simpa only [P.path.last] using avoid (Fin.last (2*P.window.anchors))
  have offTrim (v : Fin N) (outside : ∀ k,v≠P.path.vertex k) : ∀ k,v≠P.withoutLastOuter.vertex k := by
    intro k
    rw [P.withoutLast_vertex]
    exact outside _
  have actual : ContainsExact B (2*P.window.anchors-1+5) := by
    apply FourConnectorCycle.cycle_from_four_fresh_vertices B P.withoutLastOuter
      (by have := P.window.positive;omega) u xz oldEnd xw
    · exact P.outside u inside _
    · exact uNeEnd
    · exact P.outside u inside _
    · exact Ne.symm (P.outside oldEnd (P.window.outer_mem _) _)
    · exact zNeW
    · exact P.outside oldEnd (P.window.outer_mem _) _
    · exact offTrim u avoid
    · exact offTrim xz zOutside
    · exact P.withoutLast_old_end_fresh
    · exact offTrim xw wOutside
    · exact B.symmetric anchor
    · exact first.1
    · exact B.symmetric last.2
    · exact common.2
    · exact B.symmetric common.1
  have length : 2*P.window.anchors-1+5=2*P.window.anchors+4 := by have := P.window.positive;omega
  rwa [length] at actual

#check Prepared.close_singleton_when_reserve_blue_last_anchor
end Erdos556External.AlternatingCycleWindow
