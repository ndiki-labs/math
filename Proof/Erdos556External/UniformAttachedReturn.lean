module
import all Erdos556External.UniformAlternating
import all Erdos556External.CutStarCleaning

/-! Private #556, Christian Hissibini.
r85 parity recruitment: two disjoint attachments from a monochromatic
clique into a uniformly linked reserve construct the forbidden cycle.
The no-matching premise of the subsequent star cleaning is derived here.
Actual cliques, codegrees and the cleaned frame remain explicit inputs.
-/
namespace Erdos556External.UniformAttachedReturn

open Erdos556 Erdos556Splices CommonNeighbourPools

theorem cycle_from_attached_edge {N m : Nat} (two : 2 ≤ m)
    (vertices family : List (Fin N)) (verticesDistinct : vertices.Nodup)
    (familyDistinct : family.Nodup) (enough : m ≤ family.length)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (outside : ∀ u ∈ family,∀ x ∈ vertices,u ≠ x)
    (codegrees : ∀ u ∈ family,∀ v ∈ family,u ≠ v →
      m-1 ≤ (common vertices colour c u v).length)
    (a b u v : Fin N) (marksDistinct : a ≠ b) (parityEdge : colour a b=c)
    (uIn : u ∈ family) (vIn : v ∈ family) (endsDistinct : u ≠ v)
    (marksOutsideFamily : ∀ w ∈ family,a ≠ w ∧ b ≠ w)
    (marksOutsideVertices : ∀ x ∈ vertices,a ≠ x ∧ b ≠ x)
    (startAttach : colour b u=c) (endAttach : colour v a=c) :
    MonochromaticCycle (2*m+1) colour := by
  have positive : 0 < m := by omega
  obtain ⟨order,distinct,size,subset,first,last⟩ := UniformAlternating.prescribed_order
    family familyDistinct m two enough u v uIn vIn endsDistinct
  obtain ⟨chain,witnessEq,anchorsIn⟩ := UniformAlternating.allocate_chain positive
    vertices order verticesDistinct distinct size colour symmetric c
    (fun w hw x hx => outside w (subset hw) x hx)
    (fun x hx y hy diff => codegrees x (subset hx) y (subset hy) diff)
  have chainFirst : chain.witness ⟨0,positive⟩=u := by
    rw [witnessEq]
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at first
    exact Option.some.inj first
  have chainLast : chain.witness ⟨m-1,by omega⟩=v := by
    rw [witnessEq]
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at last
    simpa only [size] using Option.some.inj last
  have witnessIn : ∀ i,chain.witness i ∈ family := by
    intro i
    rw [witnessEq]
    exact subset (List.getElem_mem _)
  let inside : OddWindows.Path (fun x y => colour x y=c) 2 :=
    IndexedPaths.ofList [a,b] ⟨by simp [marksDistinct],.cons parityEdge (.single b)⟩ rfl
  have witnessFresh : ∀ i j,inside.vertex i ≠ chain.witness j := by
    intro i j
    have hi := i.isLt
    have cases : i.val=0 ∨ i.val=1 := by omega
    rcases cases with zero | one
    · have eq : i=(⟨0,by decide⟩ : Fin 2) := Fin.ext zero
      subst i
      exact (marksOutsideFamily _ (witnessIn j)).1
    · have eq : i=(⟨1,by decide⟩ : Fin 2) := Fin.ext one
      subst i
      exact (marksOutsideFamily _ (witnessIn j)).2
  have anchorFresh : ∀ i j,inside.vertex i ≠ chain.anchor j := by
    intro i j
    have hi := i.isLt
    have cases : i.val=0 ∨ i.val=1 := by omega
    rcases cases with zero | one
    · have eq : i=(⟨0,by decide⟩ : Fin 2) := Fin.ext zero
      subst i
      exact (marksOutsideVertices _ (anchorsIn j)).1
    · have eq : i=(⟨1,by decide⟩ : Fin 2) := Fin.ext one
      subst i
      exact (marksOutsideVertices _ (anchorsIn j)).2
  have exit : colour (inside.vertex ⟨1,by decide⟩) (chain.witness ⟨0,positive⟩)=c := by
    rw [chainFirst]
    exact startAttach
  have enter : colour (chain.witness ⟨m-1,by omega⟩) (inside.vertex ⟨0,by decide⟩)=c := by
    rw [chainLast]
    exact endAttach
  let back : OddReturn.ReturnFor colour c inside chain.witness := {
    chain := chain
    witnessesInFamily := fun i => ⟨i,rfl⟩
    positiveWitnesses := positive
    positivePath := by decide
    witnessFresh := witnessFresh
    anchorFresh := anchorFresh
    exit := exit
    enter := enter }
  exact OddReturn.ReturnFor.closeOdd (D := 1) back (by omega)

theorem no_disjoint_attachments {N m : Nat} (two : 2 ≤ m)
    (vertices family clique : List (Fin N)) (verticesDistinct : vertices.Nodup)
    (familyDistinct : family.Nodup) (enough : m ≤ family.length)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (outside : ∀ u ∈ family,∀ x ∈ vertices,u ≠ x)
    (codegrees : ∀ u ∈ family,∀ v ∈ family,u ≠ v →
      m-1 ≤ (common vertices colour c u v).length)
    (complete : ∀ a ∈ clique,∀ b ∈ clique,a ≠ b → colour a b=c)
    (cliqueOutsideFamily : ∀ a ∈ clique,∀ w ∈ family,a ≠ w)
    (cliqueOutsideVertices : ∀ a ∈ clique,∀ x ∈ vertices,a ≠ x)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour) :
    ∀ a ∈ clique,∀ u ∈ family,∀ b ∈ clique,∀ v ∈ family,
      colour a u=c → colour b v=c → a=b ∨ u=v := by
  intro a ha u hu b hb v hv au bv
  by_cases marksSame : a=b
  · exact Or.inl marksSame
  · by_cases endsSame : u=v
    · exact Or.inr endsSame
    · apply False.elim
      apply cycleFree
      exact cycle_from_attached_edge two vertices family verticesDistinct familyDistinct enough
        colour symmetric c outside codegrees a b v u marksSame (complete a ha b hb marksSame)
        hv hu (Ne.symm endsSame)
        (fun w hw => ⟨cliqueOutsideFamily a ha w hw,cliqueOutsideFamily b hb w hw⟩)
        (fun x hx => ⟨cliqueOutsideVertices a ha x hx,cliqueOutsideVertices b hb x hx⟩)
        bv ((symmetric u a).trans au)

#check cycle_from_attached_edge
#print axioms cycle_from_attached_edge
#check no_disjoint_attachments
#print axioms no_disjoint_attachments

end Erdos556External.UniformAttachedReturn
