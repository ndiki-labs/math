module

import all TeamC46Core
import all TeamC46Rows
import all TeamC46Bicycle
import all Erdos556.RamseyBridge

/-! Private Erdős #556 collaboration under Christian Hissibini.
The order-181 Ramsey root from the certified order profile. -/
namespace Erdos556External.TeamC46Ramsey

open SimpleGraph Erdos556 Erdos556.OddWindows
open ActualCoreComponents Even47Numerics TwoPathExtension
set_option autoImplicit false

theorem from_schedule (cut : TeamC46Core.CutEngine)
    (cap90 : TeamC46Core.GraphCap 90 2002) (cap91 : TeamC46Core.GraphCap 91 2026)
    (schedule : TeamC46Rows.Schedule 23) : RamseyProperty 46 181 := by
  classical
  change RamseyProperty (2*23) (order 23)
  intro colour symmetric
  by_contra absence
  obtain ⟨c,K,triangle,closing⟩ :=
    TeamC46Core.recruit rfl cap90 cap91
      schedule.core colour symmetric absence
  let V := {v : Fin (order 23) // v∈K.vertices}
  let δ := schedule.core.degree K.vertices.length
  let links := schedule.core.links K.vertices.length
  have size : Fintype.card V=K.vertices.length := family_order K.vertices K.distinct
  have orderLower : 4*23-2<Fintype.card V := by rw [size];exact K.lower
  have plan : C46CyclicOrderNumbers.OrderPlan (Fintype.card V) δ links := by
    rw [size]
    exact schedule.plans K.vertices.length K.lower K.upper K.regular
  have minimum (v : V) : δ≤degree K.graph.Adj v := by
    have reference := family_degree (RamseyC9.colourGraph colour symmetric c) K.vertices K.distinct v
    have degreeEq : degree K.graph.Adj v=(RamseyC9.colourGraph colour symmetric c).degreeIn K.vertices v.val := by
      refine Eq.trans ?_ reference
      exact Fintype.card_congr (Equiv.refl _)
    rw [degreeEq]
    exact K.degree v.val v.property
  have cycle := TeamC46Bicycle.cycle_of_triangle K.graph
    plan minimum orderLower (TeamC46Core.Core.connected_after_deletion (by decide) cut K) triangle closing
  exact absence (K.cycle_to_colour cycle)

#print axioms from_schedule

end Erdos556External.TeamC46Ramsey
