module

import all TeamC58Core
import all TeamC58Rows
import all TeamC58Bicycle
import all TeamC58Cap114
import all Erdos556.RamseyBridge

/-! Private Erdős #556 collaboration under Christian Hissibini.
The order-229 Ramsey root from the certified order profile. -/
namespace Erdos556External.TeamC58Ramsey

open SimpleGraph Erdos556 Erdos556.OddWindows
open ActualCoreComponents Even47Numerics TwoPathExtension
set_option autoImplicit false

theorem from_schedule (schedule : TeamC58Rows.Schedule 29) : RamseyProperty 58 229 := by
  classical
  change RamseyProperty (2*29) (order 29)
  intro colour symmetric
  by_contra absence
  obtain ⟨c,K,triangle,closing⟩ :=
    TeamC58Core.recruit rfl TeamC58Cap114.exceptional_cap TeamC58Base.exceptional_cap
      schedule.core colour symmetric absence
  let V := {v : Fin (order 29) // v∈K.vertices}
  let δ := schedule.core.degree K.vertices.length
  let links := schedule.core.links K.vertices.length
  have size : Fintype.card V=K.vertices.length := family_order K.vertices K.distinct
  have orderLower : 4*29-2<Fintype.card V := by rw [size];exact K.lower
  have plan : C58ChargedDetourNumbers.OrderPlan 29 (Fintype.card V) δ links := by
    rw [size]
    exact schedule.plans K.vertices.length K.lower K.upper K.regular
  have minimum (v : V) : δ≤degree K.graph.Adj v := by
    have reference := family_degree (RamseyC9.colourGraph colour symmetric c) K.vertices K.distinct v
    have degreeEq : degree K.graph.Adj v=(RamseyC9.colourGraph colour symmetric c).degreeIn K.vertices v.val := by
      refine Eq.trans ?_ reference
      exact Fintype.card_congr (Equiv.refl _)
    rw [degreeEq]
    exact K.degree v.val v.property
  have cycle := TeamC58Bicycle.cycle_of_triangle K.graph (by decide : 29≤29)
    plan minimum orderLower (K.connected_after_deletion (by decide)) triangle closing
  exact absence (K.cycle_to_colour cycle)

#print axioms from_schedule

end Erdos556External.TeamC58Ramsey
