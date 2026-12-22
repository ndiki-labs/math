module
import all Erdos556External.CoupledCoreConnectivity
import all Erdos556External.CoupledBicycleAdvance

/-! Private candidate, Christian Hissibini. Selected upstream root for the
actual coupled odd frame. Every graph parameter and every structural
witness is recruited from the actual counterexample colouring. The final
coupled J/profile/reserve closure is a separate remaining obligation. -/
namespace Erdos556External.VariableInitialRecruitment
open SimpleGraph Erdos556 Erdos556.OddWindows GraphBicycles ActualOddBase ActualCoreComponents
open VariableHereditaryCore
open scoped Classical
set_option autoImplicit false

theorem cycle_to_colouring {N m C n:Nat} (colour:Erdos556.EdgeColouring N)
    (symmetric:∀x y,colour x y=colour y x) (blue:Fin 3)
    (H:Core m C colour symmetric blue)
    (cycle:(labelled (VariableInitialPaths.coreGraph H)).HasCycleLength n):
    MonochromaticCycle n colour := by
  classical
  obtain ⟨vertices,distinct,edges⟩:=cycle
  let V:={v:Fin N//v∈H.vertices}
  let e:=Fintype.equivFin V
  let label:Fin (Fintype.card V) → Fin N:=fun v=>(e.symm v).val
  have injective:Function.Injective label:=Subtype.val_injective.comp e.symm.injective
  refine ⟨label ∘ vertices,injective.comp distinct,blue,?_⟩
  intro i
  have edge:=edges i
  change (VariableInitialPaths.coreGraph H).Adj (e.symm (vertices i))
    (e.symm (vertices (RamseyC9.cycleStep i 1))) at edge
  change (e.symm (vertices i)).val≠(e.symm (vertices (RamseyC9.cycleStep i 1))).val ∧
    colour (e.symm (vertices i)).val (e.symm (vertices (RamseyC9.cycleStep i 1))).val=blue at edge
  change colour (label (vertices i)) (label (vertices (Erdos556.next i)))=blue
  exact edge.2

theorem recruit {m:Nat} (large:291 ≤ m)
    (colour:Erdos556.EdgeColouring (8*m+1)) (symmetric:∀x y,colour x y=colour y x)
    (cycleFree:¬MonochromaticCycle (2*m+1) colour):
    ∃blue:Fin 3,CoreBudgetTail.dominantFloor m ≤ (RamseyC9.colourGraph colour symmetric blue).edgeCount ∧
      VariableInitialPaths.InitialData (m:=m) colour blue := by
  classical
  obtain ⟨blue,density,⟨H⟩⟩:=VariableHereditaryCore.recruit large colour symmetric cycleFree
  have connected:=CoupledCoreConnectivity.forCore large colour symmetric cycleFree blue H
  let G:=VariableInitialPaths.coreGraph H
  let b:=offset m+1
  let δ:=(H.vertices.length+3)/4+b
  have minimum:∀v,δ ≤ TwoPathExtension.degree G.Adj v := by
    intro v
    rw [show TwoPathExtension.degree G.Adj v=
      TwoPathExtension.degree
        ((InitialCoreConnectivity.actualGraph (RamseyC9.colourGraph colour symmetric blue)).induce
          {x|x∈H.vertices}).Adj v from Fintype.card_congr (Equiv.refl _),
      family_degree _ H.vertices H.distinct v]
    exact H.minimum v.val v.property
  have order:=family_order H.vertices H.distinct
  have orderLower:4*m+1 ≤ Fintype.card {v:Fin (8*m+1)//v∈H.vertices}:=by rw [order];exact H.lower
  have ramp:(Fintype.card {v:Fin (8*m+1)//v∈H.vertices}+3)/4+b ≤ δ:=by rw [order]
  have bLong:48 ≤ b:=by dsimp [b,offset];omega
  have mCap:m ≤ 6*b+4:=by dsimp [b,offset];omega
  rcases CoupledBicycleAdvance.cycle_or_bipartite G minimum large orderLower ramp bLong mCap connected
      with ⟨part,proper⟩|cycle
  · exact ⟨blue,density,VariableInitialPaths.forCore large colour symmetric blue H part proper⟩
  · exact False.elim (cycleFree (cycle_to_colouring colour symmetric blue H cycle))

#check recruit
#print axioms recruit
end Erdos556External.VariableInitialRecruitment
