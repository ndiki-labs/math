module
import all Erdos556External.AssignedDefectPruning
import all Erdos556External.ClassSizeFromPartition
import all Erdos556External.GoodClassesCycle
import all Erdos556External.SmallBlockMargins798

/-! Private #556, Christian Hissibini.
r85 initial small-block absorption. The m-5 actual witnesses have strong
internal codegrees in both colours. Ambiguous anchors, assigned classes,
defective witnesses, cliques, paths and returns are constructed. The cleaned
side and clique bounds, the full-cut upper bound6m+2 and the two degree
bands are explicit premises. The fixed choice d=floor(m/10) is checked
independently here, not misidentified with the source optimizer d_*.
-/
namespace Erdos556External.AssignedAbsorption798

open Erdos556 Erdos556Splices CommonNeighbourPools DistinctRepresentatives ReserveWindow798
open SourceParityAttachments798 AnchorAssignment TwoColourAmbiguity

theorem cycle {N m : Nat} (lower : 798 ≤ m) (upper : m ≤ 1322)
    (sides : Fin 2 → List (Fin N)) (family : List (Fin N))
    (sidesDistinct : ∀ i,(sides i).Nodup) (familyDistinct : family.Nodup)
    (apart : Disjoint (sides 0) (sides 1)) (familySize : family.length=m-5)
    (sideSizes : ∀ i,minimumOrder m+134 ≤ (sides i).length)
    (cutUpper : (sides 0++sides 1).length ≤ 6*m+2)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3) (different : red ≠ green)
    (outside : ∀ w ∈ family,∀ x ∈ sides 0++sides 1,w ≠ x)
    (palette : ∀ i,∀ x ∈ sides i,∀ y ∈ sides i,x ≠ y → colour x y=red ∨ colour x y=green)
    (cutPalette : ∀ x ∈ sides 0++sides 1,∀ w ∈ family,colour x w=red ∨ colour x w=green)
    (cliqueBound : ∀ i (xs : List (Fin N)) c,c=red ∨ c=green → xs.Nodup → xs ⊆ sides i →
      (∀ x ∈ xs,∀ y ∈ xs,x ≠ y → colour x y=c) → xs.length < cliqueCeiling m)
    (bands : ∀ w ∈ family,
      1000*(sides 0++sides 1).length ≤ 2000*(neighbours (sides 0++sides 1) colour red w).length+740*m+610000 ∧
      1000*(sides 0++sides 1).length ≤ 2000*(neighbours (sides 0++sides 1) colour green w).length+740*m+610000)
    (internal : ∀ u ∈ family,∀ v ∈ family,u ≠ v →
      m+8 ≤ (common (sides 0++sides 1) colour red u v).length ∧
      m+8 ≤ (common (sides 0++sides 1) colour green u v).length) :
    MonochromaticCycle (2*m+1) colour := by
  classical
  by_cases found : MonochromaticCycle (2*m+1) colour
  · exact found
  let vertices := sides 0++sides 1
  have verticesDistinct : vertices.Nodup := List.nodup_append.mpr ⟨sidesDistinct 0,sidesDistinct 1,apart⟩
  have sideSubset : ∀ i : Fin 2,sides i ⊆ vertices := by
    intro i x hx
    have hi := i.isLt
    have cases : i.val=0 ∨ i.val=1 := by omega
    rcases cases with first | second
    · have eq : i=0 := Fin.ext first
      subst i
      exact List.mem_append_left _ hx
    · have eq : i=1 := Fin.ext second
      subst i
      exact List.mem_append_right _ hx
  have ambiguousBounds : ∀ i,(ambiguous (sides i) family colour red green).length ≤ 22 := by
    intro i
    exact ambiguity_bound (D := 11) (k := m-5) (by omega) (by omega) (by omega)
      vertices (sides i) family verticesDistinct (sidesDistinct i) familyDistinct (by omega) (sideSubset i)
      colour symmetric red green outside (palette i)
      (by
        intro u hu v hv diff
        have both := internal u hu v hv diff
        change m+8 ≤ (common vertices colour red u v).length ∧
          m+8 ≤ (common vertices colour green u v).length at both
        constructor <;> omega) found
  let D := ambiguous vertices family colour red green
  have dBound : D.length ≤ 44 := by
    have first := ambiguousBounds 0
    have second := ambiguousBounds 1
    have split : D=ambiguous (sides 0) family colour red green++ambiguous (sides 1) family colour red green := by
      simp [D,vertices,ambiguous,List.filter_append]
    rw [split,List.length_append]
    omega
  let X := low vertices family colour green
  let Y := low vertices family colour red
  have partition : (X++Y++D).Perm vertices :=
    three_way_partition vertices family verticesDistinct (by omega) colour red green cutPalette
  have split := List.nodup_append.mp (partition.symm.nodup verticesDistinct)
  have xyDistinct : (X++Y).Nodup := split.1
  let d := m/10
  obtain ⟨kept,keptDistinct,keptSubset,keptBudget,degrees⟩ :=
    AssignedDefectPruning.prune_assigned vertices family verticesDistinct familyDistinct (by omega)
      colour symmetric red green cutPalette d 60 (SmallBlockMargins798.pruning_margin m vertices.length cutUpper)
  have keptUpper := keptDistinct.length_le_of_subset keptSubset
  have kBounds : m-65 ≤ kept.length ∧ kept.length ≤ m-5 := by omega
  have keptNonempty : kept ≠ [] := by intro empty; simp only [empty,List.length_nil] at kBounds; omega
  let w0 := kept.head keptNonempty
  have w0In : w0 ∈ kept := List.head_mem _
  have w0Bands := bands w0 (keptSubset w0In)
  change 1000*vertices.length ≤ 2000*(neighbours vertices colour red w0).length+740*m+610000 ∧
    1000*vertices.length ≤ 2000*(neighbours vertices colour green w0).length+740*m+610000 at w0Bands
  have w0Degrees := degrees w0 w0In
  change X.length ≤ (neighbours X colour red w0).length+d ∧
    Y.length ≤ (neighbours Y colour green w0).length+d at w0Degrees
  have classSizes := ClassSizeFromPartition.class_size_bounds vertices X Y D verticesDistinct partition
    colour red green different w0 d (740*m+610000) (by omega) (by omega) w0Degrees.1 w0Degrees.2
  have sourceMargins := SmallBlockMargins798.margins m lower upper
  have cutOrder : 2*(minimumOrder m+134) ≤ vertices.length := by
    have first := sideSizes 0
    have second := sideSizes 1
    change 2*(minimumOrder m+134) ≤ (sides 0++sides 1).length
    rw [List.length_append]
    omega
  have margin : 2000*(m+111+3*d)+740*m+610000 < 1000*vertices.length := by dsimp only [d]; omega
  have xSize : m+67+2*d ≤ X.length := by omega
  have ySize : m+67+2*d ≤ Y.length := by omega
  let side := available (sides 0) D
  have sideInfo : ∀ x,x ∈ side ↔ x ∈ sides 0 ∧ x ∉ D := fun x => mem_available x _ _
  have sideInOriginal : side ⊆ sides 0 := fun _ hx => ((sideInfo _).mp hx).1
  have sideInXY : side ⊆ X++Y := by
    intro x hx
    have info := (sideInfo x).mp hx
    have member := partition.mem_iff.mpr (sideSubset 0 info.1)
    exact (List.mem_append.mp member).resolve_right info.2
  have sideBudget := available_budget (sides 0) D (sidesDistinct 0)
  change (sides 0).length ≤ side.length+D.length at sideBudget
  let h := 2*m+1-2*kept.length
  have hArithmetic : 1 ≤ h ∧ h ≤ 131 ∧ 2*kept.length+h=2*m+1 ∧ h+1 ≤ kept.length/2 := by dsimp [h]; omega
  have sideSize : cliqueCeiling m+4*(h-1)+max 3 (h-1) ≤ side.length := by
    have originalSize := sideSizes 0
    omega
  have xySubset : X++Y ⊆ vertices := fun _ hx => partition.mem_iff.mp (List.mem_append_left _ hx)
  exact GoodClassesCycle.cycle hArithmetic.1 hArithmetic.2.2.1 hArithmetic.2.2.2
    (X++Y) side X Y kept xyDistinct ((sidesDistinct 0).filter _) keptDistinct rfl sideInXY (List.Perm.refl _)
    sideSize (by omega) (by omega) colour symmetric red green
    (fun w hw x hx => outside w (keptSubset hw) x (xySubset hx))
    (fun x hx y hy diff => palette 0 x (sideInOriginal hx) y (sideInOriginal hy) diff)
    (fun xs c hc nd sub mono => cliqueBound 0 xs c hc nd (List.Subset.trans sub sideInOriginal) mono)
    (fun w hw => (degrees w hw).1) (fun w hw => (degrees w hw).2)
    (by intro x hx y hy
        have overlap := common_after_restriction vertices family kept keptDistinct keptSubset colour red green cutPalette x y hx hy
        omega)
    (by intro x hx y hy
        have overlap := common_after_restriction vertices family kept keptDistinct keptSubset colour green red
          (fun x hx w hw => (cutPalette x hx w hw).symm) x y hx hy
        omega)

#check cycle
#print axioms cycle

end Erdos556External.AssignedAbsorption798
