module

import all TeamC36Core
import all TeamC36Rows
import all TeamC36Bicycle
import all Erdos556.RamseyBridge

/-! Private Erdős #556 collaboration under Christian Hissibini.
The order-141 Ramsey root from the certified order profile. -/
namespace Erdos556External.TeamC36Ramsey

open SimpleGraph Erdos556 Erdos556.OddWindows
open ActualCoreComponents Even47Numerics TwoPathExtension
set_option autoImplicit false

theorem from_schedule (cut : TeamC36Core.CutEngine)
    (shortAdvance : TeamC36Bicycle.Short) (ordinaryClose : TeamC36Bicycle.Closer)
    (cap70 : TeamC36Core.GraphCap 70 1207) (cap71 : TeamC36Core.GraphCap 71 1226)
    (schedule : TeamC36Rows.Schedule 18)
    (budget : ∀ s,72≤s → s≤141 → TeamC36Bicycle.Budget s (schedule.core.degree s) (schedule.core.links s)) :
    RamseyProperty 36 141 := by
  classical
  change RamseyProperty (2*18) (order 18)
  intro colour symmetric
  by_contra absence
  obtain ⟨c,K,triangle,closing⟩ :=
    TeamC36Core.recruit rfl cap70 cap71
      schedule.core colour symmetric absence
  let V := {v : Fin (order 18) // v∈K.vertices}
  let δ := schedule.core.degree K.vertices.length
  let links := schedule.core.links K.vertices.length
  have size : Fintype.card V=K.vertices.length := family_order K.vertices K.distinct
  have orderLower : 4*18-2<Fintype.card V := by rw [size];exact K.lower
  have plan : TeamC36CyclicNumbers.OrderPlan (Fintype.card V) δ links := by
    rw [size]
    exact schedule.plans K.vertices.length K.lower K.upper K.regular
  have minimum (v : V) : δ≤degree K.graph.Adj v := by
    have reference := family_degree (RamseyC9.colourGraph colour symmetric c) K.vertices K.distinct v
    have degreeEq : degree K.graph.Adj v=(RamseyC9.colourGraph colour symmetric c).degreeIn K.vertices v.val := by
      refine Eq.trans ?_ reference
      exact Fintype.card_congr (Equiv.refl _)
    rw [degreeEq]
    exact K.degree v.val v.property
  have cycle := TeamC36Bicycle.cycle_of_triangle K.graph shortAdvance ordinaryClose
    plan minimum orderLower
    (by
      rw [size]
      apply budget _ _ K.upper
      have lower := K.lower
      have regular := K.regular
      change 70<K.vertices.length at lower
      omega)
    (TeamC36Core.Core.connected_after_deletion (by decide) cut K) triangle closing
  exact absence (K.cycle_to_colour cycle)

#print axioms from_schedule

end Erdos556External.TeamC36Ramsey
