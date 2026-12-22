module
import all Erdos556External.SmallBlockCycle798
import all Erdos556External.RecruitmentSmallBlock798

/-! Private #556, Christian Hissibini.
Both low-family caps are deduced from the explicit cleaned-side graph
premises, including the full-cut upper bound6m+2, distinct colours and
the monochromatic-clique ceiling. These premises are still to be proved
from an arbitrary colouring. No low-family cap is a premise here.
-/
namespace Erdos556External.LowCaps798

open Erdos556 Erdos556Splices CommonNeighbourPools ReserveWindow798
open LowBandStructure798 LowBandDichotomy798 JWitnessRecruitment798 SourceParityAttachments798

theorem cycle_from_failure_family {N m : Nat} (lower : 798 ≤ m) (upper : m ≤ 1322)
    (sides : Fin 2 → List (Fin N)) (family : List (Fin N))
    (sidesDistinct : ∀ i,(sides i).Nodup) (familyDistinct : family.Nodup)
    (disjointSides : Disjoint (sides 0) (sides 1)) (familySize : family.length=m+5)
    (sideSizes : ∀ i,minimumOrder m+134 ≤ (sides i).length)
    (cutUpper : (sides 0++sides 1).length ≤ 6*m+2)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3) (different : red ≠ green)
    (outside : ∀ i,∀ w ∈ family,∀ x ∈ sides i,w ≠ x)
    (palette : ∀ i,∀ x ∈ sides i,∀ y ∈ sides i,x ≠ y → colour x y=red ∨ colour x y=green)
    (cutPalette : ∀ i,∀ x ∈ sides i,∀ w ∈ family,colour x w=red ∨ colour x w=green)
    (cliqueBound : ∀ i (xs : List (Fin N)) c,c=red ∨ c=green → xs.Nodup → xs ⊆ sides i →
      (∀ x ∈ xs,∀ y ∈ xs,x ≠ y → colour x y=c) → xs.length < cliqueCeiling m)
    (band : ∀ w ∈ family,1000*(sides 0++sides 1).length ≤
      2000*(neighbours (sides 0++sides 1) colour green w).length+740*m) :
    MonochromaticCycle (2*m+1) colour := by
  by_cases cycle : MonochromaticCycle (2*m+1) colour
  · exact cycle
  obtain ⟨removed,A,B,sep,ad,bd,apart,subset,many,internal,small⟩ :=
    RecruitmentSmallBlock798.only_initial_small_block lower upper sides family sidesDistinct familyDistinct
      disjointSides outside familySize sideSizes colour symmetric red green palette cutPalette cliqueBound band cycle
  have actualCut : ∀ w ∈ family,∀ x ∈ sides 0++sides 1,colour w x=red ∨ colour w x=green := by
    intro w hw x hx
    rw [symmetric w x]
    rcases List.mem_append.mp hx with s | t
    · exact cutPalette 0 x s w hw
    · exact cutPalette 1 x t w hw
  have actualOutside : ∀ w ∈ family,∀ x ∈ sides 0++sides 1,w ≠ x := by
    intro w hw x hx
    rcases List.mem_append.mp hx with s | t
    · exact outside 0 w hw x s
    · exact outside 1 w hw x t
  have weak : ∀ u ∈ A,∀ v ∈ B,(common (sides 0++sides 1) colour green u v).length ≤ 305 := by
    intro u hu v hv
    apply Nat.le_of_not_lt
    intro strong
    exact sep.2.2.2.2 u hu v hv ⟨apart u hu v hv,by omega⟩
  rcases small with smallA | smallB
  · have swapped : B++A ⊆ family := by
      intro w hw
      apply subset
      simpa only [List.mem_append,or_comm] using hw
    exact SmallBlockCycle798.cycle_from_big_block lower upper sides B A sidesDistinct bd disjointSides
      (by omega) sep.2.2.1 sideSizes cutUpper colour symmetric red green different
      (fun w hw x hx => actualOutside w (swapped hw) x hx) palette
      (fun w hw => actualCut w (swapped hw)) cliqueBound (fun w hw => band w (swapped hw))
      (by intro u hu v hv; simpa only [common,Bool.and_comm] using weak v hv u hu)
      (fun u hu v hv diff => internal u v ⟨diff,Or.inr ⟨hu,hv⟩⟩)
  · exact SmallBlockCycle798.cycle_from_big_block lower upper sides A B sidesDistinct ad disjointSides
      (by omega) sep.2.2.2.1 sideSizes cutUpper colour symmetric red green different
      (fun w hw x hx => actualOutside w (subset hw) x hx) palette
      (fun w hw => actualCut w (subset hw)) cliqueBound (fun w hw => band w (subset hw)) weak
      (fun u hu v hv diff => internal u v ⟨diff,Or.inl ⟨hu,hv⟩⟩)

theorem low_family_cap {N m : Nat} (lower : 798 ≤ m) (upper : m ≤ 1322)
    (sides : Fin 2 → List (Fin N)) (witnesses : List (Fin N))
    (sidesDistinct : ∀ i,(sides i).Nodup) (disjointSides : Disjoint (sides 0) (sides 1))
    (sideSizes : ∀ i,minimumOrder m+134 ≤ (sides i).length)
    (cutUpper : (sides 0++sides 1).length ≤ 6*m+2)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3) (different : red ≠ green)
    (outside : ∀ i,∀ w ∈ witnesses,∀ x ∈ sides i,w ≠ x)
    (palette : ∀ i,∀ x ∈ sides i,∀ y ∈ sides i,x ≠ y → colour x y=red ∨ colour x y=green)
    (cutPalette : ∀ i,∀ x ∈ sides i,∀ w ∈ witnesses,colour x w=red ∨ colour x w=green)
    (cliqueBound : ∀ i (xs : List (Fin N)) c,c=red ∨ c=green → xs.Nodup → xs ⊆ sides i →
      (∀ x ∈ xs,∀ y ∈ xs,x ≠ y → colour x y=c) → xs.length < cliqueCeiling m)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour) :
    LowFamilyCap (sides 0++sides 1) witnesses colour green m := by
  apply Classical.byContradiction
  intro failure
  obtain ⟨family,distinct,subset,size,band⟩ := failure_family m (sides 0++sides 1) witnesses colour green failure
  exact cycleFree (cycle_from_failure_family lower upper sides family sidesDistinct distinct disjointSides size
    sideSizes cutUpper colour symmetric red green different
    (fun i w hw x hx => outside i w (subset hw) x hx) palette
    (fun i x hx w hw => cutPalette i x hx w (subset hw)) cliqueBound band)

theorem both_low_family_caps {N m : Nat} (lower : 798 ≤ m) (upper : m ≤ 1322)
    (sides : Fin 2 → List (Fin N)) (witnesses : List (Fin N))
    (sidesDistinct : ∀ i,(sides i).Nodup) (disjointSides : Disjoint (sides 0) (sides 1))
    (sideSizes : ∀ i,minimumOrder m+134 ≤ (sides i).length)
    (cutUpper : (sides 0++sides 1).length ≤ 6*m+2)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3) (different : red ≠ green)
    (outside : ∀ i,∀ w ∈ witnesses,∀ x ∈ sides i,w ≠ x)
    (palette : ∀ i,∀ x ∈ sides i,∀ y ∈ sides i,x ≠ y → colour x y=red ∨ colour x y=green)
    (cutPalette : ∀ i,∀ x ∈ sides i,∀ w ∈ witnesses,colour x w=red ∨ colour x w=green)
    (cliqueBound : ∀ i (xs : List (Fin N)) c,c=red ∨ c=green → xs.Nodup → xs ⊆ sides i →
      (∀ x ∈ xs,∀ y ∈ xs,x ≠ y → colour x y=c) → xs.length < cliqueCeiling m)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour) :
    LowFamilyCap (sides 0++sides 1) witnesses colour red m ∧
      LowFamilyCap (sides 0++sides 1) witnesses colour green m := by
  constructor
  · exact low_family_cap lower upper sides witnesses sidesDistinct disjointSides sideSizes cutUpper
      colour symmetric green red different.symm outside
      (fun i x hx y hy diff => (palette i x hx y hy diff).symm)
      (fun i x hx w hw => (cutPalette i x hx w hw).symm)
      (fun i xs c hc nd sub mono => cliqueBound i xs c hc.symm nd sub mono) cycleFree
  · exact low_family_cap lower upper sides witnesses sidesDistinct disjointSides sideSizes cutUpper
      colour symmetric red green different outside palette cutPalette cliqueBound cycleFree

#check cycle_from_failure_family
#print axioms cycle_from_failure_family
#check low_family_cap
#print axioms low_family_cap
#check both_low_family_caps
#print axioms both_low_family_caps

end Erdos556External.LowCaps798
