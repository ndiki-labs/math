module
import all Erdos556External.AnchoredWitnessChain798

/-! Private #556, Christian Hissibini.
Close the actual three-connected recruitment branch once a real parity
edge and its two distinct witness attachments have been supplied. The
order, weak catalogue, all internal anchors and the exact simple odd cycle
are constructed. Recruiting this parity edge from the cleaned frame is a
separate, still-open theorem; it is not hidden in the conclusion.
-/
namespace Erdos556External.ParityEdgeCycle798

open Erdos556 Erdos556Splices CommonNeighbourPools LowBandStructure798 ReserveWindow798

theorem cycle_from_parity_edge {N : Nat} (m : Nat) (lower : 798 ≤ m) (upper : m ≤ 1322)
    (vertices family : List (Fin N)) (verticesDistinct : vertices.Nodup) (familyDistinct : family.Nodup)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (enough : m ≤ family.length)
    (band : ∀ u ∈ family,1000*vertices.length ≤
      2000*(neighbours vertices colour c u).length+740*m)
    (cutOrder : 2*(minimumOrder m+134) ≤ vertices.length)
    (connected : LowBandDichotomy798.ThreeConnected (Strong vertices colour c 306) family)
    (outside : ∀ u ∈ family,∀ x ∈ vertices,u ≠ x)
    (a b u v : Fin N) (aIn : a ∈ vertices) (bIn : b ∈ vertices) (marksDistinct : a ≠ b)
    (parityEdge : colour a b=c) (uIn : u ∈ family) (vIn : v ∈ family) (endsDistinct : u ≠ v)
    (startAttach : colour b u=c) (endAttach : colour v a=c) :
    MonochromaticCycle (2*m+1) colour := by
  have positive : 0 < m := by omega
  obtain ⟨order,distinct,chain,size,subset,first,last,budget⟩ := BoundedWitnessOrder798.exists_order_budget304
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

#check cycle_from_parity_edge
#print axioms cycle_from_parity_edge

end Erdos556External.ParityEdgeCycle798
