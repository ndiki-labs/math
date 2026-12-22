module
import all Erdos556External.ExtendedBand1498

/-! Private necessary R65 three-connected recruitment closure.
Christian Hissibini. Actual parity edge and distinct attachments are
recruited from the same cleaned frame, followed by the actual exact-m
witness order, weak anchor allocation and simple odd cycle. Generic
parity recruitment and attachment/allocation constructors are reused.
-/
namespace Erdos556External.ExtendedParity1498
open Erdos556 Erdos556Splices CommonNeighbourPools LowBandStructure798 ReserveWindow798
open SourceParityAttachments798 (cliqueCeiling)
set_option autoImplicit false
set_option maxRecDepth 16384

theorem cycle_from_parity_edge {N : Nat} (m : Nat) (lower : 1323 ≤ m) (upper : m ≤ 1498)
    (vertices family : List (Fin N)) (verticesDistinct : vertices.Nodup) (familyDistinct : family.Nodup)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (enough : m ≤ family.length)
    (band : ∀ u ∈ family,1000*vertices.length ≤
      2000*(neighbours vertices colour c u).length+740*m)
    (cutOrder : 2*(ExtendedCoupledProfiles1498.L m) ≤ vertices.length)
    (connected : LowBandDichotomy798.ThreeConnected (Strong vertices colour c 306) family)
    (outside : ∀ u ∈ family,∀ x ∈ vertices,u ≠ x)
    (a b u v : Fin N) (aIn : a ∈ vertices) (bIn : b ∈ vertices) (marksDistinct : a ≠ b)
    (parityEdge : colour a b=c) (uIn : u ∈ family) (vIn : v ∈ family) (endsDistinct : u ≠ v)
    (startAttach : colour b u=c) (endAttach : colour v a=c) :
    MonochromaticCycle (2*m+1) colour := by
  have positive : 0 < m := by omega
  obtain ⟨order,distinct,chain,size,subset,first,last,budget⟩ := ExtendedBand1498.exists_order_budget304
    m lower upper vertices family colour c familyDistinct enough band cutOrder connected u v uIn vIn endsDistinct
  obtain ⟨allocated,witnessEq,anchorFresh⟩ := AnchoredWitnessChain798.allocate_chain m positive
    vertices verticesDistinct colour symmetric c order distinct size chain budget
    (fun w hw x hx => outside w (subset hw) x hx) a b
  have witnessFirst : allocated.witness ⟨0,positive⟩=u := by
    rw [witnessEq]
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at first
    exact Option.some.inj first
  have witnessLast : allocated.witness ⟨m-1,by omega⟩=v := by
    rw [witnessEq]
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at last
    simpa only [size] using Option.some.inj last
  have witnessIn : ∀ i,allocated.witness i ∈ family := by
    intro i
    rw [witnessEq]
    exact subset (List.getElem_mem _)
  let inside : OddWindows.Path (fun x y => colour x y=c) 2 :=
    IndexedPaths.ofList [a,b] ⟨by simp [marksDistinct],.cons parityEdge (.single b)⟩ rfl
  have witnessFresh : ∀ i j,inside.vertex i ≠ allocated.witness j := by
    intro i j
    have hi := i.isLt
    have cases : i.val=0 ∨ i.val=1 := by omega
    rcases cases with zero | one
    · have equal : i=(⟨0,by decide⟩ : Fin 2) := Fin.ext zero
      subst i
      change a ≠ allocated.witness j
      exact (outside _ (witnessIn j) a aIn).symm
    · have equal : i=(⟨1,by decide⟩ : Fin 2) := Fin.ext one
      subst i
      change b ≠ allocated.witness j
      exact (outside _ (witnessIn j) b bIn).symm
  have anchorsFresh : ∀ i j,inside.vertex i ≠ allocated.anchor j := by
    intro i j
    have hi := i.isLt
    have cases : i.val=0 ∨ i.val=1 := by omega
    rcases cases with zero | one
    · have equal : i=(⟨0,by decide⟩ : Fin 2) := Fin.ext zero
      subst i
      change a ≠ allocated.anchor j
      exact (anchorFresh j).2.1.symm
    · have equal : i=(⟨1,by decide⟩ : Fin 2) := Fin.ext one
      subst i
      change b ≠ allocated.anchor j
      exact (anchorFresh j).2.2.symm
  have exit : colour (inside.vertex ⟨1,by decide⟩) (allocated.witness ⟨0,positive⟩)=c := by
    rw [witnessFirst]
    exact startAttach
  have enter : colour (allocated.witness ⟨m-1,by omega⟩) (inside.vertex ⟨0,by decide⟩)=c := by
    rw [witnessLast]
    exact endAttach
  let back : OddReturn.ReturnFor colour c inside allocated.witness := {
    chain := allocated
    witnessesInFamily := fun i => ⟨i,rfl⟩
    positiveWitnesses := positive
    positivePath := by decide
    witnessFresh := witnessFresh
    anchorFresh := anchorsFresh
    exit := exit
    enter := enter }
  exact OddReturn.ReturnFor.closeOdd (D := 1) back (by omega)


theorem cycle_from_cleaned_sides {N : Nat} (m : Nat) (lower : 1323 ≤ m) (upper : m ≤ 1498)
    (sides : Fin 2 → List (Fin N)) (family : List (Fin N))
    (sidesDistinct : ∀ i,(sides i).Nodup) (familyDistinct : family.Nodup)
    (disjointSides : ∀ a ∈ sides 0,∀ b ∈ sides 1,a ≠ b)
    (witnessesOutside : ∀ i,∀ w ∈ family,∀ a ∈ sides i,w ≠ a)
    (manyWitnesses : m+3 ≤ family.length)
    (manySides : ∀ i,ExtendedCoupledProfiles1498.L m ≤ (sides i).length)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3)
    (internalPalette : ∀ i,∀ a ∈ sides i,∀ b ∈ sides i,a ≠ b → colour a b=red ∨ colour a b=green)
    (cutPalette : ∀ i,∀ a ∈ sides i,∀ w ∈ family,colour a w=red ∨ colour a w=green)
    (cliqueBound : ∀ i (xs : List (Fin N)) c,c=red ∨ c=green → xs.Nodup → xs ⊆ sides i →
      (∀ a ∈ xs,∀ b ∈ xs,a ≠ b → colour a b=c) → xs.length < cliqueCeiling m)
    (band : ∀ u ∈ family,1000*(sides 0++sides 1).length ≤
      2000*(neighbours (sides 0++sides 1) colour green u).length+740*m)
    (connected : LowBandDichotomy798.ThreeConnected (Strong (sides 0++sides 1) colour green 306) family) :
    MonochromaticCycle (2*m+1) colour := by
  classical
  by_cases cycle : MonochromaticCycle (2*m+1) colour
  · exact cycle
  · have sideSizes : ∀ i,m+cliqueCeiling m+2 ≤ (sides i).length := by
      intro i
      exact Nat.le_trans (((ExtendedCoupledProfiles1498.valid_profile lower upper).2.1).2.2.2.2) (manySides i)
    obtain ⟨i,a,aIn,b,bIn,different,edge,aDegree,bDegree⟩ :=
      SourceParityRecruitment.exists_parity_edge (by omega) sides family sidesDistinct familyDistinct
        disjointSides witnessesOutside manyWitnesses sideSizes colour symmetric red green
        internalPalette cutPalette cliqueBound cycle
    obtain ⟨u,uIn,v,vIn,endsDistinct,startAttach,endAttach⟩ :=
      SourceParityAttachments798.distinct_attachments family familyDistinct colour symmetric green a b aDegree bDegree
    have fullCutDistinct : (sides 0++sides 1).Nodup :=
      List.nodup_append.mpr ⟨sidesDistinct 0,sidesDistinct 1,disjointSides⟩
    have cutOrder : 2*(ExtendedCoupledProfiles1498.L m) ≤ (sides 0++sides 1).length := by
      have first := manySides 0
      have second := manySides 1
      rw [List.length_append]
      omega
    have sideIncluded : ∀ j : Fin 2,sides j ⊆ sides 0++sides 1 := by
      intro j x hx
      have hj := j.isLt
      have cases : j.val=0 ∨ j.val=1 := by omega
      rcases cases with zero | one
      · have eq : j=0 := Fin.ext zero
        subst j
        exact List.mem_append_left _ hx
      · have eq : j=1 := Fin.ext one
        subst j
        exact List.mem_append_right _ hx
    have fullOutside : ∀ w ∈ family,∀ x ∈ sides 0++sides 1,w ≠ x := by
      intro w hw x hx
      rcases List.mem_append.mp hx with first | second
      · exact witnessesOutside 0 w hw x first
      · exact witnessesOutside 1 w hw x second
    exact cycle_from_parity_edge m lower upper
      (sides 0++sides 1) family fullCutDistinct familyDistinct colour symmetric green
      (by omega) band cutOrder connected fullOutside
      a b u v (sideIncluded i aIn) (sideIncluded i bIn) different edge
      uIn vIn endsDistinct startAttach endAttach


#check cycle_from_cleaned_sides
#print axioms cycle_from_cleaned_sides
end Erdos556External.ExtendedParity1498
