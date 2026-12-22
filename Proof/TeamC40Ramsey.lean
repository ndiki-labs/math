module

import all TeamC40Core
import all TeamC40Rows
import all TeamC40Bicycle
import all Erdos556.RamseyBridge

/-! Private Erdős #556 collaboration under Christian Hissibini.
The order-157 Ramsey root from the certified order profile. -/
namespace Erdos556External.TeamC40Ramsey

open SimpleGraph Erdos556 Erdos556.OddWindows
open ActualCoreComponents Even47Numerics TwoPathExtension
set_option autoImplicit false

theorem from_schedule (cut : TeamC40Core.CutEngine)
    (shortAdvance : TeamC40Bicycle.Short) (ordinaryClose : TeamC40Bicycle.Closer)
    (cap78 : TeamC40Core.GraphCap 78 1501) (cap79 : TeamC40Core.GraphCap 79 1522)
    (schedule : TeamC40Rows.Schedule 20)
    (budget : ∀ s,80≤s → s≤157 → s+35≤4*schedule.core.degree s+schedule.core.links s)
    (weakLinks : ∀ s,80≤s → s≤157 → 4*schedule.core.degree s<s+13 → 26≤schedule.core.links s) : RamseyProperty 40 157 := by
  classical
  change RamseyProperty (2*20) (order 20)
  intro colour symmetric
  by_contra absence
  obtain ⟨c,K,triangle,closing⟩ :=
    TeamC40Core.recruit rfl cap78 cap79
      schedule.core colour symmetric absence
  let V := {v : Fin (order 20) // v∈K.vertices}
  let δ := schedule.core.degree K.vertices.length
  let links := schedule.core.links K.vertices.length
  have size : Fintype.card V=K.vertices.length := family_order K.vertices K.distinct
  have orderLower : 4*20-2<Fintype.card V := by rw [size];exact K.lower
  have plan : C40CyclicOrderNumbers.OrderPlan (Fintype.card V) δ links := by
    rw [size]
    exact schedule.plans K.vertices.length K.lower K.upper K.regular
  have minimum (v : V) : δ≤degree K.graph.Adj v := by
    have reference := family_degree (RamseyC9.colourGraph colour symmetric c) K.vertices K.distinct v
    have degreeEq : degree K.graph.Adj v=(RamseyC9.colourGraph colour symmetric c).degreeIn K.vertices v.val := by
      refine Eq.trans ?_ reference
      exact Fintype.card_congr (Equiv.refl _)
    rw [degreeEq]
    exact K.degree v.val v.property
  have rowLo : 80≤K.vertices.length := by
    have lower := K.lower
    have regular := K.regular
    change 78<K.vertices.length at lower
    omega
  have cycle := TeamC40Bicycle.cycle_of_triangle K.graph shortAdvance ordinaryClose
    plan minimum orderLower
    (by rw [size]; exact budget _ rowLo K.upper)
    (by rw [size];exact weakLinks _ rowLo K.upper)
    (TeamC40Core.Core.connected_after_deletion (by decide) cut K) triangle closing
  exact absence (K.cycle_to_colour cycle)

#print axioms from_schedule

end Erdos556External.TeamC40Ramsey
