module
import all Erdos556External.Odd112TwoCutCertificate
import all Erdos556External.OddSmallCutDeficit
import all Erdos556External.PanconnectedByDeficit
import all Erdos556External.CleanedPrescribedPath

/-! Christian Hissibini, private. The exceptional configurations use
at most five deletions. Returned paths still have the original two
endpoints, even when either endpoint was deleted by the cleaning. -/
namespace Erdos556External.Odd112ExceptionalCut

open SimpleGraph Erdos556 VariableHereditaryCore VariableInitialPaths
open OddAdaptiveSeparator OddAdaptiveTwoCutFrontier Odd112TwoCutCertificate
open SeparatorGeometry (ComponentPath)
set_option autoImplicit false
set_option maxHeartbeats 0

private theorem path_of_deficit {V : Type} [Fintype V] (G : SimpleGraph V)
    (small : Gᶜ.edgeSet.ncard+4≤Fintype.card V) {x y : V} {q : Nat}
    (distinct : x≠y) (long : 2≤q) (short : q<Fintype.card V) :
    Nonempty (ComponentPath G q x y) := by
  classical
  refine PanconnectedByDeficit.prescribed G ?_ distinct long short
  simpa only [←Set.ncard_coe_finset,coe_edgeFinset] using small

private theorem clean_of_deficit {V : Type} [Fintype V] (G : SimpleGraph V) (r : Nat)
    (room : r+5≤Fintype.card V)
    (small : Gᶜ.edgeSet.ncard+Nat.choose (r+1) 2<
      (r+1)*(GraphDeficitCleaning.limit (Fintype.card V) r+1)) :
    Nonempty (GraphDeficitCleaning.Clean G r) := by
  classical
  refine GraphDeficitCleaning.recruit G r room ?_
  simpa only [←Set.ncard_coe_finset,coe_edgeFinset] using small

theorem plan {m : Nat} (large : 111≤m) (upper : m≤122)
    {colour : EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    (absence : ¬MonochromaticCycle (2*m+1) colour)
    {K : Core m ((max 14 (m/8))-1) colour sym c} (cut : FirstSeparator K)
    (special : exceptional m K.vertices.length cut.removed.ncard (Nat.card cut.A)) :
    let a := Nat.card cut.A
    let z := Nat.card cut.B
    let d := degreeAfter K.vertices.length ((max 14 (m/8))) cut.removed.ncard
    ∃ r : Nat,r≤5 ∧ a<2*m+1 ∧ z<3*(d+1) ∧ central z d≤a-r-4 ∧ lowerPath m (a-r)≤d ∧
      ∀ {x y : cut.A},x≠y → ∀ {q : Nat},4≤q → q+r<a →
        Nonempty (ComponentPath cut.A.toSimpleGraph q x y) := by
  dsimp only
  classical
  letI inst : Fintype cut.A := Fintype.ofFinite cut.A
  let A := cut.A.toSimpleGraph
  let a := Nat.card cut.A
  let z := Nat.card cut.B
  let t := cut.removed.ncard
  let d := degreeAfter K.vertices.length ((max 14 (m/8))) t
  let α := 2*m-a
  let j := t-α
  let r := if j=2 then 0 else if j=3 then 3 else 5
  have total := cut.mass
  obtain ⟨size,tMin,tMax,aMin,aMax,largeGlued⟩ := special
  change 27≤t at tMin
  change t≤29 at tMax
  change 2*m-27≤a at aMin
  change a≤2*m-25 at aMax
  change 2*m+2≤a+t at largeGlued
  have αBound : 25≤α ∧ α≤27 := by dsimp only [α];omega
  have left : a=2*m-α := by dsimp only [α];omega
  have jBound : 2≤j ∧ j≤4 := by dsimp only [j];omega
  have rBound : r≤5 := by dsimp only [r];split <;> (try split) <;> omega
  have off : 14≤(max 14 (m/8)) := by omega
  have zForm : z=2*m+1-t+α := by dsimp only [a,z,t,α] at *;omega
  have minimum : m-14≤d := by dsimp only [d,degreeAfter];omega
  have smallSide : a<2*m+1 := by omega
  have direct : z<3*(d+1) := by omega
  have centralRoom : central z d≤a-r-4 := by unfold central;omega
  have lengthRoom : lowerPath m (a-r)≤d := by unfold lowerPath;omega
  have actual : Fintype.card cut.A=a := (Nat.card_eq_fintype_card (α := cut.A)).symm
  have highDegree (v : cut.A) : r+2≤A.degree v := by
    have bound := cut.aDegree v
    change (K.vertices.length+3)/4+((max 14 (m/8))-1+1)≤TwoPathExtension.degree A.Adj v+t at bound
    have card : TwoPathExtension.degree A.Adj v=A.degree v := by
      rw [←A.card_neighborSet_eq_degree]
      exact Fintype.card_congr (Equiv.refl _)
    rw [card] at bound
    dsimp only [d,degreeAfter] at minimum
    omega
  have missing := OddSmallCutDeficit.missing_bound large αBound.2 absence cut size left
  simp only [←Set.ncard_coe_finset,coe_edgeFinset] at missing
  refine ⟨r,rBound,smallSide,direct,centralRoom,lengthRoom,?_⟩
  intro x y different q long short
  by_cases two : j=2
  · have exactJ : (t : Int)-(α : Int)=2 := by dsimp only [j] at two;omega
    change (Aᶜ.edgeSet.ncard : Int)≤_ at missing
    rw [exactJ] at missing
    norm_num at missing
    have small : Aᶜ.edgeSet.ncard+4≤Fintype.card cut.A := by rw [actual];omega
    have shorter : q<Fintype.card cut.A := by rw [actual];omega
    change Nonempty (ComponentPath A q x y)
    have atLeastTwo : 2≤q := (show 2≤4 from by decide).trans long
    exact @path_of_deficit (↥cut.A) inst A small x y q different atLeastTwo shorter
  by_cases three : j=3
  · have exactJ : (t : Int)-(α : Int)=3 := by dsimp only [j] at three;omega
    change (Aᶜ.edgeSet.ncard : Int)≤_ at missing
    rw [exactJ] at missing
    norm_num at missing
    have rVal : r=3 := by simp only [r,if_neg two,if_pos three]
    have good : Aᶜ.edgeSet.ncard+Nat.choose (r+1) 2<
        (r+1)*(GraphDeficitCleaning.limit (Fintype.card cut.A) r+1) := by
      rw [rVal,actual,GraphDeficitCleaning.limit,show Nat.choose (3+1) 2=6 by decide]
      omega
    have room : r+5≤Fintype.card cut.A := by rw [actual];omega
    obtain ⟨clean⟩ := @clean_of_deficit (↥cut.A) inst A r room good
    have fit : q+r<Fintype.card cut.A := by rw [actual];exact short
    exact @CleanedPrescribedPath.prescribed (↥cut.A) inst A r q clean room highDegree x y different long fit
  have exactJ : (t : Int)-(α : Int)=4 := by dsimp only [j] at jBound two three;omega
  change (Aᶜ.edgeSet.ncard : Int)≤_ at missing
  rw [exactJ] at missing
  norm_num at missing
  have rVal : r=5 := by simp only [r,if_neg two,if_neg three]
  have good : Aᶜ.edgeSet.ncard+Nat.choose (r+1) 2<
      (r+1)*(GraphDeficitCleaning.limit (Fintype.card cut.A) r+1) := by
    rw [rVal,actual,GraphDeficitCleaning.limit,show Nat.choose (5+1) 2=15 by decide]
    omega
  have room : r+5≤Fintype.card cut.A := by rw [actual];omega
  obtain ⟨clean⟩ := @clean_of_deficit (↥cut.A) inst A r room good
  have fit : q+r<Fintype.card cut.A := by rw [actual];exact short
  exact @CleanedPrescribedPath.prescribed (↥cut.A) inst A r q clean room highDegree x y different long fit

#print axioms plan

end Erdos556External.Odd112ExceptionalCut
