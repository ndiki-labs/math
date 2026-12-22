module
import all TeamC32PathBook
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC32Ramsey

open SimpleGraph Erdos556 Erdos556.OddWindows
open ActualCoreComponents Even47Numerics TwoPathExtension
open TeamC32CutData (profile)
set_option autoImplicit false
set_option maxHeartbeats 0

theorem from_closer (ordinaryClose : TeamC32Bicycle.Closer) : RamseyProperty 32 125 := by
  classical
  intro colour symmetric
  by_contra absence
  obtain ⟨c,K,triangle,closing⟩ := TeamC32CutAssembly.recruit colour symmetric absence
  let V := {v : Fin 125 // v∈K.vertices}
  letI : Fintype V := List.Subtype.fintype K.vertices
  let δ := profile.degree K.vertices.length
  let links := profile.links K.vertices.length
  have size : Fintype.card V=K.vertices.length := family_order K.vertices K.distinct
  have lo : 64≤Fintype.card V := by
    rw [size]
    have lower := K.lower
    have regular := K.regular
    change 62<K.vertices.length at lower
    omega
  have hi : Fintype.card V<126 := by
    rw [size]
    have upper := K.upper
    change K.vertices.length≤125 at upper
    omega
  obtain ⟨plan⟩ : Nonempty (TeamC32CyclicNumbers.OrderPlan (Fintype.card V) δ links) := by
    simpa only [δ,links,size] using TeamC32PathBook.plan (Fintype.card V) lo hi
  have stockMatches : TeamC32SeedProfileAudit.stock (Fintype.card V)=δ := by
    rw [size]
    rfl
  have linksMatch : TeamC32ShortBook.links (Fintype.card V)=links := by
    rw [size]
    rfl
  have minimum (v : V) : δ≤degree K.graph.Adj v := by
    have reference := family_degree (RamseyC9.colourGraph colour symmetric c) K.vertices K.distinct v
    have degreeEq : degree K.graph.Adj v=(RamseyC9.colourGraph colour symmetric c).degreeIn K.vertices v.val := by
      have sameCard {α : Type} (left right : Fintype α) :
          @Fintype.card α left = @Fintype.card α right :=
        (@Nat.card_eq_fintype_card α left).symm.trans (@Nat.card_eq_fintype_card α right)
      exact Eq.trans (sameCard _ _) reference
    rw [degreeEq]
    exact K.degree v.val v.property
  have cycle := TeamC32Bicycle.cycle_of_triangle K.graph ordinaryClose plan minimum lo hi stockMatches linksMatch
    (TeamC32CutAssembly.connected K) triangle closing
  exact absence (K.cycle_to_colour cycle)

#print axioms from_closer

end Erdos556External.TeamC32Ramsey
