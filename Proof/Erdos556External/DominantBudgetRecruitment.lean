module
import all Erdos556External.SingleMultipleSurplus
import all Erdos556External.SourceBudgetCleanCut

/-! Private #556, Christian Hissibini.
Recruit a real J and cleaned sides from the GLOBAL actual edge budget.
The record contains objects and proved properties, not premises to assume.
Source saturation, initial cut paths, side sizes and strict global numeric
comparison remain explicit. There is no supplied simple-domain surplus.
-/
namespace Erdos556External.DominantBudgetRecruitment

open Erdos556 BipartiteLayerTransport SaturatedExterior ExteriorPartitionBudget

structure CleanCut {N : Nat} (colour : EdgeColouring N) (red green blue : Fin 3)
    (sides : Bool → List (Fin N)) (exterior : List (Fin N)) (cutoff : Nat) where
  order : Nat
  labels : Fin order → Fin N
  injective : Function.Injective labels
  exteriorMember : ∀ i,labels i ∈ exterior
  many : cutoff+2 ≤ order
  size : order ≤ exterior.length
  dense : order+2 < 2*(cutoff+1)
  minimum : ∀ i,cutoff+1 ≤ (DenseCorePaths.neighbours
    (fun a b => a ≠ b ∧ colour (labels a) (labels b)=blue) i).length
  banned : List (Fin N)
  banDistinct : banned.Nodup
  banSubset : banned ⊆ pool sides
  banSize : banned.length ≤ 1
  clean : Bool → List (Fin N)
  actual : ∀ i,clean i=DistinctRepresentatives.available (sides i) banned
  eachDistinct : ∀ i,(clean i).Nodup
  distinct : (pool clean).Nodup
  subset : ∀ i,clean i ⊆ sides i
  eachLoss : ∀ i,(sides i).length ≤ (clean i).length+1
  totalLoss : (pool sides).length ≤ (pool clean).length+1
  outside : ∀ x ∈ pool clean,∀ i,x ≠ labels i
  internalPalette : ∀ i,∀ x ∈ clean i,∀ y ∈ clean i,x ≠ y → colour x y=red ∨ colour x y=green
  cutPalette : ∀ i,∀ x ∈ clean i,∀ j,colour x (labels j)=red ∨ colour x (labels j)=green

theorem recruit_from_global_budget {N m lower upper : Nat} (three : 3 ≤ m)
    (sides : Bool → List (Fin N)) (exterior : List (Fin N))
    (partition : (pool sides++exterior).Perm (List.finRange N))
    (cutDistinct : (pool sides).Nodup) (extDistinct : exterior.Nodup)
    (apart : ∀ i,∀ a ∈ sides i,∀ b ∈ sides (!i),a ≠ b)
    (outside : ∀ x ∈ exterior,x ∉ pool sides)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (rg : red ≠ green) (rb : red ≠ blue) (gb : green ≠ blue)
    (independent : ∀ i,∀ x ∈ sides i,∀ y ∈ sides i,x ≠ y → colour x y ≠ blue)
    (paths : ExactPaths (fun x y => colour x y=blue) sides lower upper)
    (low : lower ≤ 2*m-4) (high : 2*m-1 ≤ upper)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour)
    (sideCap cutoff : Nat) (sideSizes : ∀ i,(sides i).length ≤ sideCap)
    (few : (multipleDomain sides exterior colour blue).length ≤ 1)
    (positive : 1 ≤ exterior.length) (slack : cutoff+2 ≤ exterior.length+sideCap)
    (strict : (sides false).length*(sides true).length+2*exterior.length+sideCap-2+
      RamseyC9.deletionBudget cutoff (exterior.length-1) < (RamseyC9.colourGraph colour symmetric blue).edgeCount)
    (denseProfile : exterior.length+2 < 2*(cutoff+1)) :
    Nonempty (CleanCut colour red green blue sides exterior cutoff) := by
  have actualSurplus := SingleMultipleSurplus.surplus_from_global_budget (by omega) sides exterior
    partition cutDistinct extDistinct apart outside colour symmetric blue independent paths (by omega) high
    cycleFree sideCap cutoff sideSizes few positive slack strict
  obtain ⟨hostDistinct,_,_,_,_⟩ := simple_domain_data (by omega) sides exterior extDistinct apart outside
    colour symmetric blue paths (by omega) high cycleFree
  let G := RamseyC9.colourGraph colour symmetric blue
  obtain ⟨vertices,nodup,subset,many,_⟩ := AcceptedDenseCore.core_from_edge_surplus G cutoff
    (simpleDomain sides exterior colour blue) hostDistinct actualSurplus
  have hostSize := nodup.length_le_of_subset subset
  have cutoffBound : cutoff ≤ (simpleDomain sides exterior colour blue).length := by omega
  have sourceSurplus : cutoff*(simpleDomain sides exterior colour blue).length-cutoff*(cutoff+1)/2 <
      G.edgeCountIn (simpleDomain sides exterior colour blue) := by
    rw [← PeelingBudgetIdentity.budget_formula cutoff _ cutoffBound]
    exact actualSurplus
  obtain ⟨s,labels,banned,clean,inj,inExt,sizeLower,sizeUpper,dense,minimum,banDistinct,banSubset,banSize,
    actual,eachDistinct,distinct,cleanSubset,eachLoss,totalLoss,cutOutside,internalPalette,cutPalette⟩ :=
      SourceBudgetCleanCut.recruit_clean_cut three sides exterior cutDistinct extDistinct apart outside
        colour symmetric red green blue rg rb gb independent paths low high cycleFree cutoff cutoffBound
        sourceSurplus denseProfile
  exact ⟨⟨s,labels,inj,inExt,sizeLower,sizeUpper,dense,minimum,banned,banDistinct,banSubset,banSize,
    clean,actual,eachDistinct,distinct,cleanSubset,eachLoss,totalLoss,cutOutside,internalPalette,cutPalette⟩⟩

#check recruit_from_global_budget
#print axioms recruit_from_global_budget

end Erdos556External.DominantBudgetRecruitment
