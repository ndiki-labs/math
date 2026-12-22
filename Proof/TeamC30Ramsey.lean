module
import all TeamC30Core
import all TeamC30Seeds
import all TeamC30Bicycle
import all TeamC30PathCells
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC30Ramsey

open SimpleGraph Erdos556 Erdos556.OddWindows
open ActualCoreComponents Even47Numerics TwoPathExtension
open TeamC30Profile (Payment)
set_option autoImplicit false
set_option maxHeartbeats 0

theorem from_profile {paid : Payment} (cut : TeamC30Core.CutEngine paid)
    (profile : TeamC30Profile.Profile 15 paid)
    (stockMatches : ∀ s, profile.degree s=TeamC30PathCells.stock s)
    (linksMatch : ∀ s, profile.links s=TeamC30PathCells.links s)
    (ordinaryClose : TeamC30Bicycle.Closer) : RamseyProperty 30 117 := by
  classical
  intro colour symmetric
  by_contra absence
  obtain ⟨c,K,triangle,closing⟩ := TeamC30Core.recruit rfl TeamC30Seeds.order58 TeamC30Seeds.order59 profile colour symmetric absence
  let V := {v : Fin 117 // v∈K.vertices}
  letI : Fintype V := List.Subtype.fintype K.vertices
  let δ := profile.degree K.vertices.length
  let links := profile.links K.vertices.length
  have size : Fintype.card V=K.vertices.length := family_order K.vertices K.distinct
  have lo : 60≤Fintype.card V := by
    rw [size]
    have lower := K.lower
    have regular := K.regular
    change 58<K.vertices.length at lower
    omega
  have hi : Fintype.card V<118 := by
    rw [size]
    have upper := K.upper
    change K.vertices.length≤117 at upper
    omega
  have plan : TeamC30CyclicNumbers.OrderPlan (Fintype.card V) δ links := by
    simpa only [δ,links,size,stockMatches,linksMatch] using TeamC30PathCells.plan (Fintype.card V) lo hi
  have minimum (v : V) : δ≤degree K.graph.Adj v := by
    have reference := family_degree (RamseyC9.colourGraph colour symmetric c) K.vertices K.distinct v
    have degreeEq : degree K.graph.Adj v=(RamseyC9.colourGraph colour symmetric c).degreeIn K.vertices v.val := by
      have sameCard {α : Type} (left right : Fintype α) :
          @Fintype.card α left = @Fintype.card α right :=
        (@Nat.card_eq_fintype_card α left).symm.trans (@Nat.card_eq_fintype_card α right)
      exact Eq.trans (sameCard _ _) reference
    rw [degreeEq]
    exact K.degree v.val v.property
  have cycle := TeamC30Bicycle.cycle_of_triangle K.graph ordinaryClose plan minimum
    (TeamC30Core.Core.connected_after_deletion (by decide) cut K) triangle closing
  exact absence (K.cycle_to_colour cycle)

#print axioms from_profile

end Erdos556External.TeamC30Ramsey
