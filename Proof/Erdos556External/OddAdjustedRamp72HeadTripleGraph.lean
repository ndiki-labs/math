module
import all Erdos556External.OddAdjustedRamp72Cuts
import all Erdos556External.OddAdjustedRamp72HeadTriple
import all Erdos556External.Odd104TripleCut

/-! Christian Hissibini, private. Exclude three real components of the
fixed head by the two best credits of their actual shared cut. -/
namespace Erdos556External.OddAdjustedRamp72HeadTripleGraph

open SimpleGraph RamseyC9 Erdos556 VariableHereditaryCore VariableInitialPaths
open EvenThreeGroups AdaptiveCutCaps OddAdaptiveTwoCutFrontier
open OddAdjustedRamp72Cuts (headSurplus headSurplus_bounds)
set_option autoImplicit false

private theorem group_budget {m : Nat} (room : 2*(headSurplus m-1)+1≤m)
    (checked : OddAdjustedRamp72HeadTriple.verify m=true)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    (absence : ¬MonochromaticCycle (2*m+1) colour) (K : Core m (headSurplus m-1) colour sym c) (head : K.vertices.length<4*m+4)
    (groups : Groups (colourGraph colour sym c) K.vertices) (few : groups.removed.length≤30)
    (sorted : groups.first.length≤groups.middle.length ∧ groups.middle.length≤groups.last.length) :
    False := by
  let C := headSurplus m-1
  let G := colourGraph colour sym c
  let s := K.vertices.length
  let t := groups.removed.length
  let A := groups.first++groups.removed
  let B := groups.middle++groups.removed
  let W := groups.removed++groups.last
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
  have once := groups.complete.nodup_iff.mpr K.distinct
  have aOnce : A.Nodup := (List.nodup_append.mp once).1
  have bOnce : B.Nodup := (List.nodup_append.mp (groups.middle_cover.nodup_iff.mpr K.distinct)).1
  have after : (groups.removed++(groups.middle++groups.last)).Nodup :=
    (List.nodup_append.mp (by simpa only [List.append_assoc] using once :
      (groups.first++(groups.removed++(groups.middle++groups.last))).Nodup)).2.1
  have wOnce : W.Nodup := after.sublist ((List.sublist_append_right _ _).append_left _)
  have bounds := headSurplus_bounds m
  have same : C+1=headSurplus m := by dsimp only [C];omega
  have sizes := EvenThreeGroups.side_orders groups ((s+3)/4+(C+1)) K.minimum
  have aLower : (s+3)/4+(C+1)+1≤A.length := sizes.1
  have bLower : (s+3)/4+(C+1)+1≤B.length := sizes.2
  have wLower : (s+3)/4+(C+1)+1≤W.length := by omega
  have each (xs : List (Fin (8*m+1))) (once : xs.Nodup) (proper : xs.length<s) :
      G.edgeCountIn xs≤cap m C xs.length := by
    by_cases small : xs.length≤4*m
    · exact actual_small_cap (by omega : 2≤m) colour sym c absence xs once small
    rw [cap_ramp room (by omega : 4*m≤xs.length)]
    exact K.proper xs once proper
  rw [same] at aLower bLower wLower
  have numbers := OddAdjustedRamp72HeadTriple.groups room checked K.lower head few
    ⟨aLower,aSmall⟩ ⟨bLower,bSmall⟩ ⟨wLower,wSmall⟩
    (by omega : A.length≤B.length) (by omega : B.length≤W.length)
    (by omega : A.length+B.length+W.length=s+2*t)
  have strict := K.above
  change ceiling m C s<G.edgeCountIn K.vertices at strict
  have eA := each A aOnce aSmall
  have eB := each B bOnce bSmall
  have eW := each W wOnce wSmall
  have joined := SeparatorCreditActual.three_with_credits (m := m) groups K.distinct eA eB eW
  have aCredit := Odd112CreditFormula.matches (m := m) (C := C) (r := A.length) (t := t) (by omega)
  have bCredit := Odd112CreditFormula.matches (m := m) (C := C) (r := B.length) (t := t) (by omega)
  change G.edgeCountIn K.vertices+SeparatorCreditActual.sizeCredit m A.length t (cap m C A.length)+
    SeparatorCreditActual.sizeCredit m B.length t (cap m C B.length)≤_ at joined
  rw [aCredit,bCredit] at joined
  rw [cap_ramp room (by have large:=K.lower;omega : 4*m≤s)] at numbers
  change cap m C A.length+cap m C B.length+cap m C W.length≤
    ceiling m C s+Odd112CreditFormula.formula m t A.length+Odd112CreditFormula.formula m t B.length at numbers
  change G.edgeCountIn K.vertices+Odd112CreditFormula.formula m t A.length+
    Odd112CreditFormula.formula m t B.length≤cap m C A.length+cap m C B.length+cap m C W.length at joined
  omega

theorem no_three_components {m : Nat} (room : 2*(headSurplus m-1)+1≤m)
    (checked : OddAdjustedRamp72HeadTriple.verify m=true)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    (absence : ¬MonochromaticCycle (2*m+1) colour) (K : Core m (headSurplus m-1) colour sym c) (head : K.vertices.length<4*m+4)
    (removed : Set {v : Fin (8*m+1) // v∈K.vertices}) (few : removed.ncard≤30)
    (a b d : ((coreGraph K).induce removedᶜ).ConnectedComponent)
    (ab : a≠b) (ad : a≠d) (bd : b≠d) : False :=
  OddAdaptiveTripleCut.from_budget K (group_budget room checked absence K head) removed few a b d ab ad bd

#print axioms no_three_components

end Erdos556External.OddAdjustedRamp72HeadTripleGraph
