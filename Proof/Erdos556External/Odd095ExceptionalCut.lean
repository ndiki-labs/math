module
import all Erdos556External.Odd095TwoCutCertificate
import all Erdos556External.OddFirstRowsDeficit
import all Erdos556External.PanconnectedByDeficit
import all Erdos556External.CleanedPrescribedPath

/-! Christian Hissibini, private. The first two hereditary rows use
the exact missing-edge budget and at most thirteen removals. The path
construction preserves both designated original endpoints. -/
namespace Erdos556External.Odd095ExceptionalCut

open SimpleGraph Erdos556 VariableHereditaryCore VariableInitialPaths
open OddAdaptiveSeparator OddAdaptiveTwoCutFrontier Odd095TwoCutCertificate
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

private def removeCount (g j : Nat) : Nat :=
  if j=2 then 0 else if g=2 then 2 else
    if j=3 then 3 else if j=4 then 5 else if j=5 then 7 else if j=6 then 10 else 13

theorem plan {m : Nat} (large : 95≤m) (upper : m≤103)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    (absence : ¬MonochromaticCycle (2*m+1) colour)
    {K : Core m 11 colour sym c} (cut : FirstSeparator K)
    (special : exceptional m K.vertices.length cut.removed.ncard (Nat.card cut.A)) :
    let a := Nat.card cut.A
    let z := Nat.card cut.B
    let d := degreeAfter K.vertices.length 12 cut.removed.ncard
    ∃ r : Nat,r≤13 ∧ a<2*m+1 ∧ z<3*(d+1) ∧ central z d≤a-r-4 ∧ lowerPath m (a-r)≤d ∧
      ∀ {x y : cut.A},x≠y → ∀ {q : Nat},4≤q → q+r<a →
        Nonempty (ComponentPath cut.A.toSimpleGraph q x y) := by
  dsimp only
  classical
  letI inst : Fintype cut.A := Fintype.ofFinite cut.A
  let A := cut.A.toSimpleGraph
  let a := Nat.card cut.A
  let z := Nat.card cut.B
  let t := cut.removed.ncard
  let d := degreeAfter K.vertices.length 12 t
  let α := 2*m-a
  let g := K.vertices.length-4*m
  let j := t-α
  let r := removeCount g j
  obtain ⟨glued,shapes⟩ := exceptional_shapes large special
  change 2*m+2≤a+t at glued
  have data :
      (g=1 ∧ 25≤t ∧ t≤29 ∧ 2*m-27≤a ∧ a≤2*m-22) ∨
      (g=2 ∧ 28≤t ∧ t≤29 ∧ 2*m-27≤a ∧ a≤2*m-26) := by
    rcases shapes with ⟨host,tl,th,al,ah⟩ | ⟨host,tl,th,al,ah⟩
    · exact Or.inl ⟨by dsimp only [g];omega,tl,th,al,ah⟩
    exact Or.inr ⟨by dsimp only [g];omega,tl,th,al,ah⟩
  have inputs : (g=1 ∨ g=2) ∧ 22≤α ∧ α≤27 ∧ 2≤j ∧ j≤7 ∧
      (g=2 → 26≤α ∧ j≤3) := by
    dsimp only [α,j] at *
    rcases data with first | second <;> omega
  obtain ⟨row,alphaLow,alphaHigh,jLow,jHigh,secondRestricted⟩ := inputs
  have size : K.vertices.length=4*m+g := by have h:=K.lower;dsimp only [g];omega
  have left : a=2*m-α := by dsimp only [α];omega
  have cutSize : t≤29 := cut.few
  have total := cut.mass
  have zForm : z=2*m+g-t+α := by dsimp only [z,a,t,α] at *;omega
  have minD : m-16≤d := by dsimp only [d,degreeAfter];omega
  have rBound : r≤13 := by dsimp only [r,removeCount];split_ifs <;> omega
  have smallSide : a<2*m+1 := by omega
  have direct : z<3*(d+1) := by omega
  have centralRoom : central z d≤a-r-4 := by unfold central;omega
  have lengthRoom : lowerPath m (a-r)≤d := by unfold lowerPath;omega
  have actual : Fintype.card cut.A=a := (Nat.card_eq_fintype_card (α := cut.A)).symm
  have highDegree (v : cut.A) : r+2≤A.degree v := by
    have bound := cut.aDegree v
    change (K.vertices.length+3)/4+12≤TwoPathExtension.degree A.Adj v+t at bound
    have card : TwoPathExtension.degree A.Adj v=A.degree v := by
      rw [←A.card_neighborSet_eq_degree]
      exact Fintype.card_congr (Equiv.refl _)
    rw [card] at bound
    dsimp only [d,degreeAfter] at minD
    omega
  have missing := OddFirstRowsDeficit.missing_bound (C := 11) (by omega) (by omega) alphaHigh absence cut row size left
  simp only [←Set.ncard_coe_finset,coe_edgeFinset] at missing
  have realJ : (j : Int)=(t : Int)-(α : Int) := by dsimp only [j];omega
  change (Aᶜ.edgeSet.ncard : Int)≤(2*((t : Int)-(α : Int))-(g : Int)-2)*(m : Int)-
    (((t : Int)-(α : Int))-(g : Int)-1)*(α : Int)+(if g=1 then 0 else 2)-(g : Int)*(12 : Nat) at missing
  rw [←realJ] at missing
  have budget :
      (r=0 ∧ Aᶜ.edgeSet.ncard+4≤Fintype.card cut.A) ∨
        Aᶜ.edgeSet.ncard+Nat.choose (r+1) 2<
          (r+1)*(GraphDeficitCleaning.limit (Fintype.card cut.A) r+1) := by
    rw [actual]
    rcases row with first | second
    · have cases : j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
      rcases cases with eq | eq | eq | eq | eq | eq <;>
        norm_num [r,removeCount,first,eq,GraphDeficitCleaning.limit,
          show Nat.choose 3 2=3 by decide,show Nat.choose 4 2=6 by decide,
          show Nat.choose 6 2=15 by decide,show Nat.choose 8 2=28 by decide,
          show Nat.choose 11 2=55 by decide,show Nat.choose 14 2=91 by decide] at missing ⊢ <;> omega
    obtain ⟨alphaNarrow,jNarrow⟩ := secondRestricted second
    have cases : j=2 ∨ j=3 := by omega
    rcases cases with eq | eq <;>
      norm_num [r,removeCount,second,eq,GraphDeficitCleaning.limit,
          show Nat.choose 3 2=3 by decide,show Nat.choose 4 2=6 by decide,
          show Nat.choose 6 2=15 by decide,show Nat.choose 8 2=28 by decide,
          show Nat.choose 11 2=55 by decide,show Nat.choose 14 2=91 by decide] at missing ⊢ <;> omega
  refine ⟨r,rBound,smallSide,direct,centralRoom,lengthRoom,?_⟩
  intro x y different q long short
  rcases budget with ⟨none,dense⟩ | sparse
  · have shorter : q<Fintype.card cut.A := by rw [actual];omega
    change Nonempty (ComponentPath A q x y)
    have atLeastTwo : 2≤q := (show 2≤4 from by decide).trans long
    exact @path_of_deficit (↥cut.A) inst A dense x y q different atLeastTwo shorter
  have stock : r+5≤Fintype.card cut.A := by rw [actual];omega
  obtain ⟨clean⟩ := @clean_of_deficit (↥cut.A) inst A r stock sparse
  have fit : q+r<Fintype.card cut.A := by rw [actual];exact short
  exact @CleanedPrescribedPath.prescribed (↥cut.A) inst A r q clean stock highDegree x y different long fit

#print axioms plan

end Erdos556External.Odd095ExceptionalCut
