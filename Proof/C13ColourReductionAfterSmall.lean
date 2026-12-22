module
public meta import Lean.PrivateName
import all C13Order37Core
import all C13HamiltonianTarget
import all C13ColourReductionAfter36

/-! Christian Hissibini, private. Discharge the strict Brandt
premises at orders 36 and 37 in the actual C13 dense-block
reduction. The remaining graph is nonbipartite and has order at least 38. -/
namespace Erdos556External.C13ColourReductionAfterSmall

open Erdos556 C13ColourBlockFrontier
open C12ShortCircumference (relation)
open C13BipartiteBlock (StableCap)
open C12RostaFrame (Rim)
open C13ShortestOddRim (MissingShorterOdd)
set_option autoImplicit false

macro "coreFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order37Core name.getId))

macro "oddRimFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BrandtBipartiteDeletion name.getId))

private theorem small {n : Nat} (G : RamseyC12.Graph n) (lower : 36≤n) (upper : n≤37)
    (dense : C13OddRimBudget.manuscriptFloor n≤G.edgeCount)
    (stable : StableCap (relation G) 20) (odd : ¬(relation G).Bipartite)
    (avoid : ¬G.ContainsCycle 13) : False := by
  have index : n=36 ∨ n=37 := by omega
  rcases index with h|h
  · subst n
    have minimum : 323≤G.edgeCount := dense
    have available := (coreFact% Erdos556External.C13Order37Core.room) G (by omega)
    exact avoid (C13BrandtOutsideDegree.exact C13HamiltonianTarget.exact G
      (by decide) (by decide) odd (by omega) available)
  subst n
  exact C13Order37Core.excludes C13HamiltonianTarget.exact G dense odd stable avoid

theorem reduce (colour : EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (avoid : ¬MonochromaticCycle 13 colour) :
    ∃ (c : Fin 3),
      let H := RamseyC9.colourGraph colour symm c
      ∃ D : C13PathBlockDecomposition.Blocks H,∃ B : RamseyC9.VertexSubset 49,
      B∈D.decomposition.blocks ∧ 38≤B.order ∧
      let G := booleanView (H.induced B.vertex)
      C13OddRimBudget.manuscriptFloor B.order≤G.edgeCount ∧
      (relation G).IsTwoConnected ∧ ¬G.ContainsCycle 13 ∧ StableCap (relation G) 20 ∧
      ∃ k,(k=3 ∨ k=5 ∧ B.order=49) ∧ Nonempty (Rim G k) ∧ MissingShorterOdd G k := by
  obtain ⟨c,D,B,member,lower,floor,two,noCycle,stable,k,shape,⟨R⟩,short⟩ :=
    C13ColourReductionAfter36.reduce colour symm avoid
  let G := booleanView ((RamseyC9.colourGraph colour symm c).induced B.vertex)
  have odd : ¬(relation G).Bipartite := by
    rintro ⟨part,proper⟩
    have even := ((oddRimFact% Erdos556External.C13BrandtBipartiteDeletion.bipartite_cycle_count)
      G part proper R false).1
    rcases shape with h|⟨h,_⟩ <;> omega
  have large : 38≤B.order := by
    by_contra! shortOrder
    exact small G lower (by omega) floor stable odd noCycle
  exact ⟨c,D,B,member,large,floor,two,noCycle,stable,k,shape,⟨R⟩,short⟩

#check reduce
#print axioms reduce
end Erdos556External.C13ColourReductionAfterSmall
