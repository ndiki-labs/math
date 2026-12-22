module
import all Erdos556External.BicycleAdvance

/-! Private selected consumer, Christian Hissibini. From each actual
large-m counterexample colouring, recruit the dominant core with a real
proper two-colouring of all its vertices. The other case constructs the
exact forbidden cycle. Initial prescribed blue paths remain separate.
-/
namespace Erdos556External.ActualInitialBipartition
open Erdos556External.ActualCoreComponents Erdos556External.ActualOddBase
open scoped Classical
set_option autoImplicit false

theorem cycle_to_colouring {N m n:Nat} (colour:Erdos556.EdgeColouring N)
    (symmetric:∀x y,colour x y=colour y x) (blue:Fin 3)
    (H:InitialHereditaryCore.Core m colour symmetric blue)
    (cycle:(labelled (coreGraph H)).HasCycleLength n):
    Erdos556.MonochromaticCycle n colour := by
  classical
  obtain ⟨vertices,distinct,edges⟩:=cycle
  let V:={v:Fin N // v∈H.vertices}
  let e:=Fintype.equivFin V
  let label:Fin (Fintype.card V) → Fin N:=fun v=>(e.symm v).val
  have injective:Function.Injective label:=Subtype.val_injective.comp e.symm.injective
  refine ⟨label ∘ vertices,injective.comp distinct,blue,?_⟩
  intro i
  have edge:=edges i
  change (coreGraph H).Adj (e.symm (vertices i))
    (e.symm (vertices (RamseyC9.cycleStep i 1))) at edge
  change (e.symm (vertices i)).val≠(e.symm (vertices (RamseyC9.cycleStep i 1))).val ∧
    colour (e.symm (vertices i)).val (e.symm (vertices (RamseyC9.cycleStep i 1))).val=blue at edge
  change colour (label (vertices i)) (label (vertices (Erdos556.next i)))=blue
  exact edge.2

theorem recruit {m:Nat} (tail:1499 ≤ m)
    (colour:Erdos556.EdgeColouring (8*m+1)) (symmetric:∀x y,colour x y=colour y x)
    (cycleFree:¬Erdos556.MonochromaticCycle (2*m+1) colour):
    ∃blue:Fin 3,CoreBudgetTail.dominantFloor m ≤
      (RamseyC9.colourGraph colour symmetric blue).edgeCount ∧
    ∃H:InitialHereditaryCore.Core m colour symmetric blue,
      ∃part:{v:Fin (8*m+1) // v∈H.vertices} → Bool,
        ∀x y,(coreGraph H).Adj x y → part x≠part y := by
  classical
  obtain ⟨blue,density,H,connected⟩:=InitialCoreConnectivity.recruit tail colour symmetric cycleFree
  let δ:=(H.vertices.length+3)/4+250
  have minimum:∀x,δ ≤ TwoPathExtension.degree (coreGraph H).Adj x := by
    intro x
    have same:TwoPathExtension.degree (coreGraph H).Adj x=
        TwoPathExtension.degree
          ((InitialCoreConnectivity.actualGraph (RamseyC9.colourGraph colour symmetric blue)).induce
            {v|v∈H.vertices}).Adj x:=Fintype.card_congr (Equiv.refl _)
    rw [same,family_degree _ H.vertices H.distinct x]
    exact H.minimum x.val x.property
  have order:=family_order H.vertices H.distinct
  have dense:Fintype.card {v:Fin (8*m+1) // v∈H.vertices}+1000 ≤ 4*δ:=by
    rw [order]
    dsimp only [δ]
    omega
  have enough:2*m+1 ≤ min (Fintype.card {v:Fin (8*m+1) // v∈H.vertices}-4) (2*δ-12) := by
    rw [order]
    dsimp only [δ]
    have lower:=H.lower
    omega
  rcases BicycleAdvance.cycle_or_bipartite (coreGraph H) minimum dense connected
      (target:=2*m+1) (by omega) enough with proper|cycle
  · exact ⟨blue,density,H,proper⟩
  · exact False.elim (cycleFree (cycle_to_colouring colour symmetric blue H cycle))

#check recruit
#print axioms recruit
end Erdos556External.ActualInitialBipartition
