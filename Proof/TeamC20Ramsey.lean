module
import all TeamC20Core
import all TeamC20Seeds
import all TeamC20Bicycle
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC20Ramsey

open SimpleGraph Erdos556 Erdos556.OddWindows
open ActualCoreComponents Even47Numerics TwoPathExtension
open TeamC20Profile (Payment)
set_option autoImplicit false
set_option maxHeartbeats 0

theorem from_profile {paid : Payment} (cut : TeamC20Core.CutEngine paid)
    (profile : TeamC20Profile.Profile 10 paid)
    (stockMatches : ∀ s, profile.degree s=C20ProfileTables.degree s)
    (linksMatch : ∀ s, profile.links s=C20ProfileTables.links s)
    (ordinaryClose : TeamC20Bicycle.Closer) (advanceLong : TeamC20Bicycle.LongDetours) : RamseyProperty 20 77 := by
  classical
  intro colour symmetric
  by_contra absence
  obtain ⟨c,K,triangle,closing⟩ := TeamC20Core.recruit (k:=10) rfl TeamC20Seeds.order38 TeamC20Seeds.order39 profile colour symmetric absence
  let V := {v : Fin 77 // v∈K.vertices}
  letI : Fintype V := List.Subtype.fintype K.vertices
  let δ := profile.degree K.vertices.length
  let links := profile.links K.vertices.length
  have size : Fintype.card V=K.vertices.length := family_order K.vertices K.distinct
  have lo : 40≤Fintype.card V := by
    rw [size]
    have lower := K.lower
    have regular := K.regular
    change 38<K.vertices.length at lower
    omega
  have hi : Fintype.card V<78 := by
    rw [size]
    have upper := K.upper
    change K.vertices.length≤77 at upper
    omega
  let order : Fin 78 := ⟨Fintype.card V,hi⟩
  have lower : 40≤order.val := lo
  have minimum (v : V) : δ≤degree K.graph.Adj v := by
    have reference := family_degree (RamseyC9.colourGraph colour symmetric c) K.vertices K.distinct v
    have degreeEq : degree K.graph.Adj v=(RamseyC9.colourGraph colour symmetric c).degreeIn K.vertices v.val := by
      have sameCard {α : Type} (left right : Fintype α) :
          @Fintype.card α left = @Fintype.card α right :=
        (@Nat.card_eq_fintype_card α left).symm.trans (@Nat.card_eq_fintype_card α right)
      exact Eq.trans (sameCard _ _) reference
    rw [degreeEq]
    exact K.degree v.val v.property
  have actualMinimum (v : V) : C20ProfileTables.degree order.val≤degree K.graph.Adj v := by
    simpa only [order,←size,←stockMatches,δ] using minimum v
  have actualConnectivity (D : Set V) (few : D.ncard<C20ProfileTables.links order.val) :
      (K.graph.induce Dᶜ).Connected := by
    have indexed : order.val=K.vertices.length := size
    have available : D.ncard<profile.links K.vertices.length := by
      rw [linksMatch,←indexed]
      exact few
    exact TeamC20Core.Core.connected_after_deletion (by decide) cut K D available
  have cycle := TeamC20Bicycle.cycle_of_triangle K.graph ordinaryClose advanceLong order lower rfl actualMinimum
    actualConnectivity triangle closing
  exact absence (K.cycle_to_colour cycle)

#print axioms from_profile

end Erdos556External.TeamC20Ramsey
