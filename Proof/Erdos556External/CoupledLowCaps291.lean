module
import all Erdos556External.CoupledParity291
import all Erdos556External.CoupledAbsorption291
import all Erdos556External.CoupledSeparation291

/-! Private R70 necessary actual low-family caps, Christian Hissibini.
Source r85 coupled recruitment. Exhaust all actual failure-family cases:
three connected, either small initial block, both retained blocks, either
singleton after concentration. Every actual path, class and reserve is
recruited by the selected consumers. Pure numeric guards remain explicit;
actual side/clique and finite guard coverage are upstream of the final
colouring-only root. No helper admission or Ramsey-domain claim.
-/
namespace Erdos556External.CoupledLowCaps291
open Erdos556 Erdos556Splices CommonNeighbourPools ReserveWindow798
open LowBandStructure798 LowBandDichotomy798 SourceParityAttachments798
set_option autoImplicit false
set_option maxRecDepth 16384

structure Valid (m rho b0 t q delta prune L n : Nat) : Prop where
  band : CoupledBand291.Valid m rho b0 t q n
  absorption : CoupledAbsorption291.Valid m rho q delta prune L n
  separation : CoupledSeparation291.Valid m rho L n
  sideParity : m+cliqueCeiling m+2≤L
  qPositive : 1≤q

def LowFamilyCap {N : Nat} (vertices witnesses : List (Fin N)) (colour : EdgeColouring N)
    (c : Fin 3) (m rho : Nat) : Prop :=
  ∀ xs : List (Fin N),xs.Nodup → xs⊆witnesses →
    (∀ w∈xs,1000*vertices.length≤2000*(neighbours vertices colour c w).length+2*rho*m) → xs.length≤m+4

theorem failure_family {N : Nat} (m rho : Nat) (vertices witnesses : List (Fin N))
    (colour : EdgeColouring N) (c : Fin 3)
    (failure : ¬ LowFamilyCap vertices witnesses colour c m rho) :
    ∃ family : List (Fin N), family.Nodup ∧ family ⊆ witnesses ∧ family.length=m+5 ∧
      ∀ u ∈ family, 1000*vertices.length ≤ 2000*(neighbours vertices colour c u).length+2*rho*m := by
  classical
  have found : ∃ xs : List (Fin N), xs.Nodup ∧ xs ⊆ witnesses ∧
      (∀ u ∈ xs, 1000*vertices.length ≤ 2000*(neighbours vertices colour c u).length+2*rho*m) ∧
      m+4 < xs.length := by
    apply Classical.byContradiction
    intro absent
    apply failure
    intro xs distinct subset band
    apply Nat.le_of_not_lt
    intro many
    exact absent ⟨xs, distinct, subset, band, many⟩
  obtain ⟨xs, distinct, subset, band, many⟩ := found
  refine ⟨xs.take (m+5), (List.take_sublist _ xs).nodup distinct,
    (fun _ hx => subset (List.mem_of_mem_take hx)), ?_, ?_⟩
  · simp
    omega
  · intro u hu
    exact band u (List.mem_of_mem_take hu)

private theorem cycle_from_failure_family {N m : Nat} (rho b0 t q delta prune L : Nat)
    (sides : Fin 2 → List (Fin N))
    (profile : Valid m rho b0 t q delta prune L (sides 0++sides 1).length) (family : List (Fin N))
    (sidesDistinct : ∀ i,(sides i).Nodup) (familyDistinct : family.Nodup)
    (disjointSides : Disjoint (sides 0) (sides 1)) (familySize : family.length=m+5)
    (sideSizes : ∀ i,L ≤ (sides i).length)
    (cutUpper : (sides 0++sides 1).length ≤ 6*m+2)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3) (different : red ≠ green)
    (outside : ∀ i,∀ w ∈ family,∀ x ∈ sides i,w ≠ x)
    (palette : ∀ i,∀ x ∈ sides i,∀ y ∈ sides i,x ≠ y → colour x y=red ∨ colour x y=green)
    (cutPalette : ∀ i,∀ x ∈ sides i,∀ w ∈ family,colour x w=red ∨ colour x w=green)
    (cliqueBound : ∀ i (xs : List (Fin N)) c,c=red ∨ c=green → xs.Nodup → xs ⊆ sides i →
      (∀ x ∈ xs,∀ y ∈ xs,x ≠ y → colour x y=c) → xs.length < cliqueCeiling m)
    (band : ∀ w ∈ family,1000*(sides 0++sides 1).length ≤
      2000*(neighbours (sides 0++sides 1) colour green w).length+2*rho*m) :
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
  have lowerM := profile.band.large
  rcases CoupledBand291.recruitment_split m rho b0 t q (sides 0++sides 1) family
    colour red green familyDistinct familySize band actualCut profile.band with connected|separated
  · exact CoupledParity291.cycle_from_cleaned_sides m rho b0 t q profile.qPositive sides profile.band family sidesDistinct familyDistinct
      disjointSides outside (by omega) (fun i => profile.sideParity.trans (sideSizes i)) colour symmetric red green palette cutPalette cliqueBound band connected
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
    have weak : ∀ u∈A,∀ v∈B,(common (sides 0++sides 1) colour green u v).length≤q := by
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
      exact CoupledAbsorption291.cycle_from_big_block rho q delta prune L sides profile.absorption B A sidesDistinct info.2.1 disjointSides
        (by omega) sep.2.2.1 sideSizes cutUpper colour symmetric red green different
        (fun w hw x hx => actualOutside w (swapped hw) x hx) palette
        (fun w hw => actualCut w (swapped hw)) cliqueBound (fun w hw => band w (swapped hw))
        (by intro u hu v hv;simpa only [common,Bool.and_comm] using weak v hv u hu)
        (fun u hu v hv diff => internal u v ⟨diff,Or.inr ⟨hu,hv⟩⟩)
    by_cases smallB : B.length≤6
    · exact CoupledAbsorption291.cycle_from_big_block rho q delta prune L sides profile.absorption A B sidesDistinct info.1 disjointSides
        (by omega) sep.2.2.2.1 sideSizes cutUpper colour symmetric red green different
        (fun w hw x hx => actualOutside w (subset hw) x hx) palette
        (fun w hw => actualCut w (subset hw)) cliqueBound (fun w hw => band w (subset hw)) weak
        (fun u hu v hv diff => internal u v ⟨diff,Or.inl ⟨hu,hv⟩⟩)
    obtain ⟨f,g,shared⟩ := SharedParityFrames.shared_frames_from_sides (by omega) sides A B
      sidesDistinct info.1 info.2.1 disjointSides info.2.2 (by omega) (by omega)
      (fun i w hw x hx => outside i w (subset hw) x hx) many
      (fun i => profile.sideParity.trans (sideSizes i))
      colour symmetric red green palette (fun i x hx w hw => cutPalette i x hx w (subset hw)) cliqueBound
      (by intro w z h;have both := internal w z h;constructor <;> omega) cycle
    obtain ⟨P,Q,retained⟩ := SeparatedConcentration798.concentrate_shared (sides 0++sides 1) A B colour red green
      f g shared cycle
    exact CoupledSeparation291.cycle_from_retained rho L sides profile.separation A B P Q sidesDistinct disjointSides sideSizes
      colour symmetric red green palette cliqueBound
      (fun i x hx w hw => cutPalette i x hx w (subset hw))
      (fun i w hw x hx => outside i w (subset hw) x hx)
      (fun w hw => band w (subset hw)) retained

private theorem low_family_cap {N m : Nat} (rho b0 t q delta prune L : Nat)
    (sides : Fin 2 → List (Fin N))
    (profile : Valid m rho b0 t q delta prune L (sides 0++sides 1).length) (witnesses : List (Fin N))
    (sidesDistinct : ∀ i,(sides i).Nodup) (disjointSides : Disjoint (sides 0) (sides 1))
    (sideSizes : ∀ i,L ≤ (sides i).length)
    (cutUpper : (sides 0++sides 1).length ≤ 6*m+2)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3) (different : red ≠ green)
    (outside : ∀ i,∀ w ∈ witnesses,∀ x ∈ sides i,w ≠ x)
    (palette : ∀ i,∀ x ∈ sides i,∀ y ∈ sides i,x ≠ y → colour x y=red ∨ colour x y=green)
    (cutPalette : ∀ i,∀ x ∈ sides i,∀ w ∈ witnesses,colour x w=red ∨ colour x w=green)
    (cliqueBound : ∀ i (xs : List (Fin N)) c,c=red ∨ c=green → xs.Nodup → xs ⊆ sides i →
      (∀ x ∈ xs,∀ y ∈ xs,x ≠ y → colour x y=c) → xs.length < cliqueCeiling m)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour) :
    LowFamilyCap (sides 0++sides 1) witnesses colour green m rho := by
  apply Classical.byContradiction
  intro failure
  obtain ⟨family,distinct,subset,size,band⟩ := failure_family m rho (sides 0++sides 1) witnesses colour green failure
  exact cycleFree (cycle_from_failure_family rho b0 t q delta prune L sides profile family sidesDistinct distinct disjointSides size
    sideSizes cutUpper colour symmetric red green different
    (fun i w hw x hx => outside i w (subset hw) x hx) palette
    (fun i x hx w hw => cutPalette i x hx w (subset hw)) cliqueBound band)

theorem both_low_family_caps {N m : Nat} (rho b0 t q delta prune L : Nat)
    (sides : Fin 2 → List (Fin N))
    (profile : Valid m rho b0 t q delta prune L (sides 0++sides 1).length) (witnesses : List (Fin N))
    (sidesDistinct : ∀ i,(sides i).Nodup) (disjointSides : Disjoint (sides 0) (sides 1))
    (sideSizes : ∀ i,L ≤ (sides i).length)
    (cutUpper : (sides 0++sides 1).length ≤ 6*m+2)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3) (different : red ≠ green)
    (outside : ∀ i,∀ w ∈ witnesses,∀ x ∈ sides i,w ≠ x)
    (palette : ∀ i,∀ x ∈ sides i,∀ y ∈ sides i,x ≠ y → colour x y=red ∨ colour x y=green)
    (cutPalette : ∀ i,∀ x ∈ sides i,∀ w ∈ witnesses,colour x w=red ∨ colour x w=green)
    (cliqueBound : ∀ i (xs : List (Fin N)) c,c=red ∨ c=green → xs.Nodup → xs ⊆ sides i →
      (∀ x ∈ xs,∀ y ∈ xs,x ≠ y → colour x y=c) → xs.length < cliqueCeiling m)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour) :
    LowFamilyCap (sides 0++sides 1) witnesses colour red m rho ∧
      LowFamilyCap (sides 0++sides 1) witnesses colour green m rho := by
  constructor
  · exact low_family_cap rho b0 t q delta prune L sides profile witnesses sidesDistinct disjointSides sideSizes cutUpper
      colour symmetric green red different.symm outside
      (fun i x hx y hy diff => (palette i x hx y hy diff).symm)
      (fun i x hx w hw => (cutPalette i x hx w hw).symm)
      (fun i xs c hc nd sub mono => cliqueBound i xs c hc.symm nd sub mono) cycleFree
  · exact low_family_cap rho b0 t q delta prune L sides profile witnesses sidesDistinct disjointSides sideSizes cutUpper
      colour symmetric red green different outside palette cutPalette cliqueBound cycleFree


#check both_low_family_caps
#print axioms both_low_family_caps
end Erdos556External.CoupledLowCaps291
