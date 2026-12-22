module
import all Erdos556External.ActualCoupledReturns798
import all Erdos556External.CoupledWindowIterations798

/-! Private selected candidate, Christian Hissibini. r85 coupled798..1322.
The colouring alone recruits the same actual J/W/R0, both reserves,
first paths/B and three genuine F/U rounds with disjoint final families.
This is an upstream reduction; seed/forest closure is still separate.
-/
namespace Erdos556External.ActualIteratedWindows798
open Erdos556 BipartiteLayerTransport ActualBipartiteLayers
open DominantBudgetRecruitment
set_option autoImplicit false

theorem recruit {m : Nat} (largeM : 798≤m) (upperM : m≤1322)
    (colour : EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) :
    ∃ blue red green : Fin 3,red≠green ∧ red≠blue ∧ green≠blue ∧
      CoreBudgetTail.dominantFloor m≤(RamseyC9.colourGraph colour symmetric blue).edgeCount ∧
      ∃ initial : Bool → List (Fin (8*m+1)),
        ExactPaths (fun x y => colour x y=blue) initial 6 (2*m-1) ∧
        (∀ i,(initial i).Nodup) ∧
        (∀ i,∀ x∈initial i,∀ y∈initial (!i),x≠y) ∧
        (∀ i,∀ x∈initial i,∀ y∈initial i,x≠y → colour x y≠blue) ∧
        4*m+1≤(pool initial).length ∧
        ∃ j : Nat,j≤CoupledLayerLengths798.sourceSteps m ∧
          147*m<25*(pool (stage initial colour blue j)).length ∧
          32*(m*m)<9*(((pool (stage initial colour blue j)).length-4*m)*
            ((pool (stage initial colour blue j)).length-4*m)) ∧
          (pool (stage initial colour blue j)).length<7*m-4 ∧
          (pool (stage initial colour blue j)).Nodup ∧
          ExactPaths (fun x y => colour x y=blue) (stage initial colour blue j) (6+2*j) (2*m-1) ∧
          ExactPaths (fun x y => colour x y=blue) (stage initial colour blue j) (2*m-4) (2*m-3) ∧
          ((pool (stage initial colour blue (j+1))).length-
            (pool (stage initial colour blue j)).length≤1) ∧
          (∀ side : Bool,23*m<10*(stage initial colour blue j side).length) ∧
          ∃ frame : CleanCut colour red green blue (stage initial colour blue j)
            (exterior (stage initial colour blue j)) (CoreBudgetTail.cutoff m),
            (∀ i,72*m<25*(frame.clean i).length+50) ∧
            (∀ i,(frame.clean i).length≤3*m+1) ∧ CoreBudgetTail.cutoff m+2≤frame.order ∧
            ∃ F : CoupledReturnFactory798.Factory frame,∃ first : CoupledFirstWindow798.FirstData F,
              Nonempty (CoupledWindowIterations798.Data first) := by
  obtain ⟨blue,red,green,rg,rb,gb,density,initial,initialPaths,initialDistinct,initialApart,
    initialIndependent,initialLower,j,budget,cutLarge,threshold,cutCap,cutDistinct,fullPaths,
    shortPaths,sparse,both,frame,cleanLower,cleanUpper,jLower,⟨F⟩⟩ :=
    ActualCoupledReturns798.recruit largeM upperM colour symmetric cycleFree
  obtain ⟨_,sideLower,_,_⟩ := ActualCleanedProfile798.bounds largeM upperM frame cutLarge threshold cleanUpper
  obtain ⟨first⟩ := CoupledFirstWindow798.recruit largeM upperM colour symmetric red green blue rg
    (stage initial colour blue j) (exterior (stage initial colour blue j)) frame F cycleFree
  have windows := CoupledWindowIterations798.recruit largeM upperM colour symmetric red green blue
    (stage initial colour blue j) (exterior (stage initial colour blue j)) frame F first sideLower cycleFree
  exact ⟨blue,red,green,rg,rb,gb,density,initial,initialPaths,initialDistinct,initialApart,
    initialIndependent,initialLower,j,budget,cutLarge,threshold,cutCap,cutDistinct,fullPaths,
    shortPaths,sparse,both,frame,cleanLower,cleanUpper,jLower,F,first,windows⟩

#check recruit
#print axioms recruit
end Erdos556External.ActualIteratedWindows798
