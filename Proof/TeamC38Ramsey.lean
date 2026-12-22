module

import all TeamC38Core
import all TeamC38Rows
import all TeamC38Bicycle
import all Erdos556.RamseyBridge

/-! Private Erdős #556 collaboration under Christian Hissibini.
The order-149 Ramsey root from the certified order profile. -/
namespace Erdos556External.TeamC38Ramsey

open SimpleGraph Erdos556 Erdos556.OddWindows
open ActualCoreComponents Even47Numerics TwoPathExtension
set_option autoImplicit false

theorem from_schedule (cut : TeamC38Core.CutEngine)
    (shortAdvance : TeamC38Bicycle.Short) (ordinaryClose : TeamC38Bicycle.Closer)
    (cap74 : TeamC38Core.GraphCap 74 1350) (cap75 : TeamC38Core.GraphCap 75 1370)
    (schedule : TeamC38Rows.Schedule 19)
    (budget : ∀ s,76≤s → s≤149 → s+34≤4*schedule.core.degree s+schedule.core.links s) : RamseyProperty 38 149 := by
  classical
  change RamseyProperty (2*19) (order 19)
  intro colour symmetric
  by_contra absence
  obtain ⟨c,K,triangle,closing⟩ :=
    TeamC38Core.recruit rfl cap74 cap75
      schedule.core colour symmetric absence
  let V := {v : Fin (order 19) // v∈K.vertices}
  let δ := schedule.core.degree K.vertices.length
  let links := schedule.core.links K.vertices.length
  have size : Fintype.card V=K.vertices.length := family_order K.vertices K.distinct
  have orderLower : 4*19-2<Fintype.card V := by rw [size];exact K.lower
  have plan : C38CyclicOrderNumbers.OrderPlan (Fintype.card V) δ links := by
    rw [size]
    exact schedule.plans K.vertices.length K.lower K.upper K.regular
  have minimum (v : V) : δ≤degree K.graph.Adj v := by
    have reference := family_degree (RamseyC9.colourGraph colour symmetric c) K.vertices K.distinct v
    have degreeEq : degree K.graph.Adj v=(RamseyC9.colourGraph colour symmetric c).degreeIn K.vertices v.val := by
      refine Eq.trans ?_ reference
      exact Fintype.card_congr (Equiv.refl _)
    rw [degreeEq]
    exact K.degree v.val v.property
  have rowLo : 76≤K.vertices.length := by
    have lower := K.lower
    have regular := K.regular
    change 74<K.vertices.length at lower
    omega
  have cycle := TeamC38Bicycle.cycle_of_triangle K.graph shortAdvance ordinaryClose
    plan minimum orderLower
    (by rw [size]; exact budget _ rowLo K.upper)
    (TeamC38Core.Core.connected_after_deletion (by decide) cut K) triangle closing
  exact absence (K.cycle_to_colour cycle)

#print axioms from_schedule

end Erdos556External.TeamC38Ramsey
