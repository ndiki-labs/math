module

import all TeamC42Core
import all TeamC42Rows
import all TeamC42Bicycle
import all Erdos556.RamseyBridge

/-! Private Erdős #556 collaboration under Christian Hissibini.
The order-165 Ramsey root from the certified order profile. -/
namespace Erdos556External.TeamC42Ramsey

open SimpleGraph Erdos556 Erdos556.OddWindows
open ActualCoreComponents Even47Numerics TwoPathExtension
set_option autoImplicit false

theorem from_schedule (cut : TeamC42Core.CutEngine)
    (shortAdvance : TeamC42Bicycle.Short) (ordinaryClose : TeamC42Bicycle.Closer)
    (cap82 : TeamC42Core.GraphCap 82 1660) (cap83 : TeamC42Core.GraphCap 83 1682)
    (schedule : TeamC42Rows.Schedule 21)
    (budget : ∀ s,84≤s → s≤165 → s+35≤4*schedule.core.degree s+schedule.core.links s)
    (weakLinks : ∀ s,84≤s → s≤165 → 4*schedule.core.degree s<s+13 → 26≤schedule.core.links s) : RamseyProperty 42 165 := by
  classical
  change RamseyProperty (2*21) (order 21)
  intro colour symmetric
  by_contra absence
  obtain ⟨c,K,triangle,closing⟩ :=
    TeamC42Core.recruit rfl cap82 cap83
      schedule.core colour symmetric absence
  let V := {v : Fin (order 21) // v∈K.vertices}
  let δ := schedule.core.degree K.vertices.length
  let links := schedule.core.links K.vertices.length
  have size : Fintype.card V=K.vertices.length := family_order K.vertices K.distinct
  have orderLower : 4*21-2<Fintype.card V := by rw [size];exact K.lower
  have plan : C42CyclicOrderNumbers.OrderPlan (Fintype.card V) δ links := by
    rw [size]
    exact schedule.plans K.vertices.length K.lower K.upper K.regular
  have minimum (v : V) : δ≤degree K.graph.Adj v := by
    have reference := family_degree (RamseyC9.colourGraph colour symmetric c) K.vertices K.distinct v
    have degreeEq : degree K.graph.Adj v=(RamseyC9.colourGraph colour symmetric c).degreeIn K.vertices v.val := by
      refine Eq.trans ?_ reference
      exact Fintype.card_congr (Equiv.refl _)
    rw [degreeEq]
    exact K.degree v.val v.property
  have rowLo : 84≤K.vertices.length := by
    have lower := K.lower
    have regular := K.regular
    change 82<K.vertices.length at lower
    omega
  have cycle := TeamC42Bicycle.cycle_of_triangle K.graph shortAdvance ordinaryClose
    plan minimum orderLower
    (by rw [size]; exact budget _ rowLo K.upper)
    (by rw [size];exact weakLinks _ rowLo K.upper)
    (TeamC42Core.Core.connected_after_deletion (by decide) cut K) triangle closing
  exact absence (K.cycle_to_colour cycle)

#print axioms from_schedule

end Erdos556External.TeamC42Ramsey
