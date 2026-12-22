module
import all Erdos556External.Odd123TripleCheck
import all Erdos556External.OddAdaptiveTripleCut

/-! Christian Hissibini, private. Transport the three-part check to
the actual three grouped components. All edges are counted in the
original colouring. The selected isolated source revision supplies
the common component recruitment theorem. -/
namespace Erdos556External.Odd123TripleCut

open SimpleGraph RamseyC9 Erdos556 VariableHereditaryCore VariableInitialPaths
open EvenThreeGroups AdaptiveCutCaps
set_option autoImplicit false

private theorem group_budget {m : Nat} (large : 123≤m) (checked : Odd123TripleCheck.verify m=true)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    (absence : ¬MonochromaticCycle (2*m+1) colour) (K : Core m (max 14 (m/8)-1) colour sym c)
    (groups : Groups (colourGraph colour sym c) K.vertices) (few : groups.removed.length≤30)
    (sorted : groups.first.length≤groups.middle.length ∧ groups.middle.length≤groups.last.length) :
    False := by
  let G := colourGraph colour sym c
  let s := K.vertices.length
  let C := max 14 (m/8)-1
  have same : max 14 (m/8)=m/8 := Nat.max_eq_right (by omega)
  have offset : C=m/8-1 := by dsimp only [C];rw [same]
  let t := groups.removed.length
  let A := groups.first++groups.removed
  let B := groups.middle++groups.removed
  let W := groups.removed++groups.last
  have room : 2*C+1≤m := by dsimp only [C];omega
  have order := groups.complete.length_eq
  simp only [List.length_append] at order
  have aSize : A.length=groups.first.length+t := List.length_append
  have bSize : B.length=groups.middle.length+t := List.length_append
  have wSize : W.length=t+groups.last.length := List.length_append
  have aNonempty := List.length_pos_iff.mpr groups.first_nonempty
  have bNonempty := List.length_pos_iff.mpr groups.middle_nonempty
  have wNonempty := List.length_pos_iff.mpr groups.last_nonempty
  have aSmall : A.length<s := by omega
  have bSmall : B.length<s := by omega
  have wSmall : W.length<s := by omega
  obtain ⟨aOnce,bOnce,wOnce⟩ := EvenThreeGroups.distinct_lists groups K.distinct
  have sizes := EvenThreeGroups.side_orders groups ((s+3)/4+(C+1)) K.minimum
  rw [show C+1=m/8 by rw [offset];omega] at sizes
  have aLower : (s+3)/4+m/8+1≤A.length := sizes.1
  have bLower : (s+3)/4+m/8+1≤B.length := sizes.2
  have wLower : (s+3)/4+m/8+1≤W.length := by omega
  have each (xs : List (Fin (8*m+1))) (once : xs.Nodup) (proper : xs.length<s) :
      G.edgeCountIn xs≤cap m C xs.length := by
    by_cases small : xs.length≤4*m
    · exact actual_small_cap (by omega : 2≤m) colour sym c absence xs once small
    rw [cap_ramp room (by omega : 4*m≤xs.length)]
    exact K.proper xs once proper
  have numbers := Odd123TripleCheck.verified_groups large checked K.lower K.upper few
    (by omega : A.length+B.length+W.length=s+2*t)
    (by exact ⟨by omega,by omega⟩ : A.length≤B.length ∧ A.length≤W.length)
    ⟨aLower,aSmall⟩ ⟨bLower,bSmall⟩ ⟨wLower,wSmall⟩
  have strict := K.above
  have budget := EvenThreeGroups.edge_budget groups
  have eA := each A aOnce aSmall
  have eB := each B bOnce bSmall
  have eW := each W wOnce wSmall
  have numeric : cap m C A.length+cap m C B.length+cap m C W.length≤cap m C s := by
    rw [offset]
    exact numbers
  rw [cap_ramp room (by have enough:=K.lower;omega : 4*m≤s)] at numeric
  exact (not_lt_of_ge (budget.trans ((Nat.add_le_add (Nat.add_le_add eA eB) eW).trans numeric))) strict

theorem no_three_components {m : Nat} (large : 123≤m) (checked : Odd123TripleCheck.verify m=true)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    (absence : ¬MonochromaticCycle (2*m+1) colour) (K : Core m (max 14 (m/8)-1) colour sym c)
    (removed : Set {v : Fin (8*m+1) // v∈K.vertices}) (few : removed.ncard≤30)
    (a b d : ((coreGraph K).induce removedᶜ).ConnectedComponent)
    (ab : a≠b) (ad : a≠d) (bd : b≠d) : False :=
  OddAdaptiveTripleCut.from_budget K (group_budget large checked absence K) removed few a b d ab ad bd

#print axioms no_three_components

end Erdos556External.Odd123TripleCut
