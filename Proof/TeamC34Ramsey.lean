module

import all TeamC34Core
import all TeamC34Rows
import all TeamC34Bicycle
import all Erdos556.RamseyBridge

/-! Private Erdős #556 collaboration under Christian Hissibini.
The order-133 Ramsey root from the certified order profile. -/
namespace Erdos556External.TeamC34Ramsey

open SimpleGraph Erdos556 Erdos556.OddWindows
open ActualCoreComponents Even47Numerics TwoPathExtension
set_option autoImplicit false

theorem from_schedule (cut : TeamC34Core.CutEngine)
    (shortAdvance : TeamC34Bicycle.Short) (ordinaryClose : TeamC34Bicycle.Closer)
    (cap70 : TeamC34Core.GraphCap 66 1072) (cap71 : TeamC34Core.GraphCap 67 1090)
    (schedule : TeamC34Rows.Schedule 17)
    (budget : ∀ s,68≤s → s≤133 → TeamC34Bicycle.Budget s (schedule.core.degree s) (schedule.core.links s)) :
    RamseyProperty 34 133 := by
  classical
  change RamseyProperty (2*17) (order 17)
  intro colour symmetric
  by_contra absence
  obtain ⟨c,K,triangle,closing⟩ :=
    TeamC34Core.recruit rfl cap70 cap71
      schedule.core colour symmetric absence
  let V := {v : Fin (order 17) // v∈K.vertices}
  let δ := schedule.core.degree K.vertices.length
  let links := schedule.core.links K.vertices.length
  have size : Fintype.card V=K.vertices.length := family_order K.vertices K.distinct
  have orderLower : 4*17-2<Fintype.card V := by rw [size];exact K.lower
  have plan : TeamC34CyclicNumbers.OrderPlan (Fintype.card V) δ links := by
    rw [size]
    exact schedule.plans K.vertices.length K.lower K.upper K.regular
  have minimum (v : V) : δ≤degree K.graph.Adj v := by
    have reference := family_degree (RamseyC9.colourGraph colour symmetric c) K.vertices K.distinct v
    have degreeEq : degree K.graph.Adj v=(RamseyC9.colourGraph colour symmetric c).degreeIn K.vertices v.val := by
      refine Eq.trans ?_ reference
      exact Fintype.card_congr (Equiv.refl _)
    rw [degreeEq]
    exact K.degree v.val v.property
  have cycle := TeamC34Bicycle.cycle_of_triangle K.graph shortAdvance ordinaryClose
    plan minimum orderLower
    (by
      rw [size]
      apply budget _ _ K.upper
      have lower := K.lower
      have regular := K.regular
      change 66<K.vertices.length at lower
      omega)
    (TeamC34Core.Core.connected_after_deletion (by decide) cut K) triangle closing
  exact absence (K.cycle_to_colour cycle)

#print axioms from_schedule

end Erdos556External.TeamC34Ramsey
