module
import all C13NineteenSmallBlock

/-! Christian Hissibini, private. Two-colour order 19 with one hole.
On the actual colouring, only the dense blocks of orders 18 and 19
remain if cycles of both lengths 13 and 14 are absent. -/
namespace Erdos556External.C13NineteenColourFrontier

open RamseyC9
open C13LongChordHole (isEdge)
set_option autoImplicit false

theorem reduce (colour : Erdos556.EdgeColouring 19) (symm : ∀ u v,colour u v=colour v u)
    (red green : Fin 3) (different : red≠green) (a b : Fin 19)
    (palette : ∀ u v,u≠v → ¬isEdge a b u v → colour u v=red ∨ colour u v=green)
    (no13 : ¬Erdos556.MonochromaticCycle 13 colour)
    (no14 : ¬Erdos556.MonochromaticCycle 14 colour) :
    ∃ c, (c=red ∨ c=green) ∧
      let G := colourGraph colour symm c
      ∃ D : G.BlockDecomposition,∃ B∈D.blocks,
        18≤B.order ∧ (G.induced B.vertex).IsTwoConnected ∧
        66+B.order≤(G.induced B.vertex).edgeCount ∧
        ¬(G.induced B.vertex).HasCycleAtLeast 13 := by
  obtain ⟨shortRed,shortGreen⟩ :=
    C13BicolourNineteenCircumference.short colour symm red green a b palette no13 no14
  have run (first second : Fin 3)
      (available : ∀ u v,u≠v → ¬isEdge a b u v → colour u v=first ∨ colour u v=second)
      (dense : 85≤(colourGraph colour symm first).edgeCount)
      (short : ¬(colourGraph colour symm first).HasCycleAtLeast 13) :
      ∃ D : (colourGraph colour symm first).BlockDecomposition,∃ B∈D.blocks,
        18≤B.order ∧ ((colourGraph colour symm first).induced B.vertex).IsTwoConnected ∧
        66+B.order≤((colourGraph colour symm first).induced B.vertex).edgeCount ∧
        ¬((colourGraph colour symm first).induced B.vertex).HasCycleAtLeast 13 := by
    obtain ⟨D,B,member,two,range⟩ := C13NineteenBlockBudget.reduce _ dense short
    obtain ⟨low,edgeFloor⟩ := range.resolve_left (fun ⟨lower,upper⟩=>no14
      (C13NineteenSmallBlock.cycle colour symm first second a b available D B member lower upper))
    refine ⟨D,B,member,low,two,edgeFloor,?_⟩
    rintro ⟨l,atLeast,f,inj,edges⟩
    exact short ⟨l,atLeast,B.vertex∘f,B.injective.comp inj,edges⟩
  rcases C13NineteenBlockBudget.dense_colour colour symm red green different a b palette with left|right
  · exact ⟨red,Or.inl rfl,run red green palette left shortRed⟩
  exact ⟨green,Or.inr rfl,run green red (fun x y ne free=>(palette x y ne free).symm) right shortGreen⟩

set_option pp.fullNames true in
#check @reduce
#print axioms reduce
end Erdos556External.C13NineteenColourFrontier
