module
import all Erdos556External.LowerAbsorption701

/-! Private necessary R66 actual low-family caps, Christian Hissibini.
The three-connected, initial-small-block and retained-block cases close
DIRECTLY. Intermediate residual/singleton-only wrappers are not copied.
Every actual witness, parity edge, path, class and reserve is recruited.
These caps still require actual side/clique premises, to be discharged
by the selected final colouring-only root. No helper admission is claimed.
-/
namespace Erdos556External.LowerLowCaps701
open Erdos556 Erdos556Splices CommonNeighbourPools ReserveWindow798
open LowBandStructure798 LowBandDichotomy798 LowerCoupledOrder701 SourceParityAttachments798
set_option autoImplicit false
set_option maxRecDepth 16384

private theorem cycle_from_failure_family {N m : Nat} (lower : 701 ≤ m) (upper : m ≤ 797)
    (sides : Fin 2 → List (Fin N))
    (totalSize : LowerCoupledProfiles701.cutSum m≤(sides 0++sides 1).length) (family : List (Fin N))
    (sidesDistinct : ∀ i,(sides i).Nodup) (familyDistinct : family.Nodup)
    (disjointSides : Disjoint (sides 0) (sides 1)) (familySize : family.length=m+5)
    (sideSizes : ∀ i,LowerCoupledProfiles701.L m ≤ (sides i).length)
    (cutUpper : (sides 0++sides 1).length ≤ 6*m+2)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3) (different : red ≠ green)
    (outside : ∀ i,∀ w ∈ family,∀ x ∈ sides i,w ≠ x)
    (palette : ∀ i,∀ x ∈ sides i,∀ y ∈ sides i,x ≠ y → colour x y=red ∨ colour x y=green)
    (cutPalette : ∀ i,∀ x ∈ sides i,∀ w ∈ family,colour x w=red ∨ colour x w=green)
    (cliqueBound : ∀ i (xs : List (Fin N)) c,c=red ∨ c=green → xs.Nodup → xs ⊆ sides i →
      (∀ x ∈ xs,∀ y ∈ xs,x ≠ y → colour x y=c) → xs.length < cliqueCeiling m)
    (band : ∀ w ∈ family,1000*(sides 0++sides 1).length ≤
      2000*(neighbours (sides 0++sides 1) colour green w).length+780*m) :
    MonochromaticCycle (2*m+1) colour := by
  classical
  by_cases cycle : MonochromaticCycle (2*m+1) colour
  · exact cycle
  have actualCut : ∀ w∈family,∀ x∈sides 0++sides 1,colour w x=red ∨ colour w x=green := by
    intro w hw x hx
    rw [symmetric w x]
    rcases List.mem_append.mp hx with left|right
    · exact cutPalette 0 x left w hw
    · exact cutPalette 1 x right w hw
  have cutOrder : LowerCoupledProfiles701.cutSum m≤(sides 0++sides 1).length := totalSize
  rcases LowerBand701.recruitment_split m lower upper (sides 0++sides 1) family
    colour red green familyDistinct familySize band actualCut cutOrder with connected|separated
  · exact LowerParity701.cycle_from_cleaned_sides m lower upper sides totalSize family sidesDistinct familyDistinct
      disjointSides outside (by omega) sideSizes colour symmetric red green palette cutPalette cliqueBound band connected
  · obtain ⟨removed,A,B,sep,many,internalA,internalB⟩ := separated
    have allDistinct := sep.2.1.symm.nodup familyDistinct
    have tailDistinct : (A++B).Nodup :=
      (List.nodup_append.mp (by simpa only [List.append_assoc] using allDistinct)).2.1
    have info := List.nodup_append.mp tailDistinct
    have subset : A++B⊆family := by
      intro w hw
      apply sep.2.1.mem_iff.mp
      simpa only [List.append_assoc] using List.mem_append_right removed hw
    have internal : ∀ w z,BridgeOrders.Internal A B w z →
        m+8≤(common (sides 0++sides 1) colour red w z).length ∧
          m+8≤(common (sides 0++sides 1) colour green w z).length := by
      intro w z h
      rcases h.2 with left|right
      · exact (internalA w left.1 z left.2).symm
      · exact (internalB w right.1 z right.2).symm
    have weak : ∀ u∈A,∀ v∈B,(common (sides 0++sides 1) colour green u v).length≤239 := by
      intro u hu v hv
      apply Nat.le_of_not_lt
      intro large
      exact sep.2.2.2.2 u hu v hv ⟨info.2.2 u hu v hv,by omega⟩
    have actualOutside : ∀ w∈family,∀ x∈sides 0++sides 1,w≠x := by
      intro w hw x hx
      rcases List.mem_append.mp hx with left|right
      · exact outside 0 w hw x left
      · exact outside 1 w hw x right
    by_cases smallA : A.length≤6
    · have swapped : B++A⊆family := by
        intro w hw
        apply subset
        simpa only [List.mem_append,or_comm] using hw
      exact LowerAbsorption701.cycle_from_big_block lower upper sides totalSize B A sidesDistinct info.2.1 disjointSides
        (by omega) sep.2.2.1 sideSizes cutUpper colour symmetric red green different
        (fun w hw x hx => actualOutside w (swapped hw) x hx) palette
        (fun w hw => actualCut w (swapped hw)) cliqueBound (fun w hw => band w (swapped hw))
        (by intro u hu v hv;simpa only [common,Bool.and_comm] using weak v hv u hu)
        (fun u hu v hv diff => internal u v ⟨diff,Or.inr ⟨hu,hv⟩⟩)
    by_cases smallB : B.length≤6
    · exact LowerAbsorption701.cycle_from_big_block lower upper sides totalSize A B sidesDistinct info.1 disjointSides
        (by omega) sep.2.2.2.1 sideSizes cutUpper colour symmetric red green different
        (fun w hw x hx => actualOutside w (subset hw) x hx) palette
        (fun w hw => actualCut w (subset hw)) cliqueBound (fun w hw => band w (subset hw)) weak
        (fun u hu v hv diff => internal u v ⟨diff,Or.inl ⟨hu,hv⟩⟩)
    obtain ⟨f,g,shared⟩ := SharedParityFrames.shared_frames_from_sides (by omega) sides A B
      sidesDistinct info.1 info.2.1 disjointSides info.2.2 (by omega) (by omega)
      (fun i w hw x hx => outside i w (subset hw) x hx) many
      (fun i => (((LowerCoupledProfiles701.valid_profile lower upper).2.1).2.2.2.2).trans (sideSizes i))
      colour symmetric red green palette (fun i x hx w hw => cutPalette i x hx w (subset hw)) cliqueBound
      (by intro w z h;have both := internal w z h;constructor <;> omega) cycle
    obtain ⟨P,Q,retained⟩ := SeparatedConcentration798.concentrate_shared (sides 0++sides 1) A B colour red green
      f g shared cycle
    exact LowerSeparated701.cycle_from_retained lower upper sides totalSize A B P Q sidesDistinct disjointSides sideSizes
      colour symmetric red green palette cliqueBound
      (fun i x hx w hw => cutPalette i x hx w (subset hw))
      (fun i w hw x hx => outside i w (subset hw) x hx)
      (fun w hw => band w (subset hw)) retained

private theorem low_family_cap {N m : Nat} (lower : 701 ≤ m) (upper : m ≤ 797)
    (sides : Fin 2 → List (Fin N))
    (totalSize : LowerCoupledProfiles701.cutSum m≤(sides 0++sides 1).length) (witnesses : List (Fin N))
    (sidesDistinct : ∀ i,(sides i).Nodup) (disjointSides : Disjoint (sides 0) (sides 1))
    (sideSizes : ∀ i,LowerCoupledProfiles701.L m ≤ (sides i).length)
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
  obtain ⟨family,distinct,subset,size,band⟩ := LowerCoupledOrder701.failure_family m (sides 0++sides 1) witnesses colour green failure
  exact cycleFree (cycle_from_failure_family lower upper sides totalSize family sidesDistinct distinct disjointSides size
    sideSizes cutUpper colour symmetric red green different
    (fun i w hw x hx => outside i w (subset hw) x hx) palette
    (fun i x hx w hw => cutPalette i x hx w (subset hw)) cliqueBound band)

theorem both_low_family_caps {N m : Nat} (lower : 701 ≤ m) (upper : m ≤ 797)
    (sides : Fin 2 → List (Fin N))
    (totalSize : LowerCoupledProfiles701.cutSum m≤(sides 0++sides 1).length) (witnesses : List (Fin N))
    (sidesDistinct : ∀ i,(sides i).Nodup) (disjointSides : Disjoint (sides 0) (sides 1))
    (sideSizes : ∀ i,LowerCoupledProfiles701.L m ≤ (sides i).length)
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
  · exact low_family_cap lower upper sides totalSize witnesses sidesDistinct disjointSides sideSizes cutUpper
      colour symmetric green red different.symm outside
      (fun i x hx y hy diff => (palette i x hx y hy diff).symm)
      (fun i x hx w hw => (cutPalette i x hx w hw).symm)
      (fun i xs c hc nd sub mono => cliqueBound i xs c hc.symm nd sub mono) cycleFree
  · exact low_family_cap lower upper sides totalSize witnesses sidesDistinct disjointSides sideSizes cutUpper
      colour symmetric red green different outside palette cutPalette cliqueBound cycleFree


#check both_low_family_caps
#print axioms both_low_family_caps
end Erdos556External.LowerLowCaps701
