module
import all C13Order36Shores

/-! Christian Hissibini, private. Exclude the remaining bipartite
branch at order thirty-six in the actual 49-vertex colouring. -/
namespace Erdos556External.C13Bipartite36AtFrontier

open Erdos556
open RamseyC9 (colourGraph VertexSubset)
open ExteriorBlockReduction (ContainsExact)
set_option autoImplicit false

theorem excludes (colour : EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (blue : Fin 3) (avoid : ¬MonochromaticCycle 13 colour)
    (D : C13PathBlockDecomposition.Blocks (colourGraph colour symm blue))
    (blueDense : 392≤(colourGraph colour symm blue).edgeCount)
    (B : VertexSubset 49) (memB : B∈D.decomposition.blocks) (order : B.order=36)
    (bip : ((colourGraph colour symm blue).induced B.vertex).Bipartite)
    (blockDense : 323≤((colourGraph colour symm blue).induced B.vertex).edgeCount) : False := by
  classical
  let G := colourGraph colour symm blue
  have avoids : ¬ContainsExact G 13 := by
    rintro ⟨f,once,links⟩
    exact avoid ⟨f,once,blue,fun i=>(links i).2⟩
  have cap : (G.induced B.vertex).edgeCount≤324 := by
    cases B with
    | mk n vertices distinct =>
      change n=36 at order
      subst n
      obtain ⟨part,proper⟩ := bip
      exact (C13Block36ExteriorBudget.profile (G.induced vertices) blockDense part proper).1
  obtain ⟨C,memC,cOrder,cDense⟩ := C13Block36ExteriorBudget.recruit G D.decomposition blueDense avoids B memB order cap
  obtain ⟨near⟩ := C13TwelveVertexBlock.nearlyComplete G C cOrder cDense
  have overlap := C13OutsideWitnessReserve.smallIntersection G D.decomposition B C memB bip cOrder near
  obtain ⟨reserve⟩ := C13OutsideWitnessReserve.chooseReserve G D B C memB memC cOrder near overlap
  obtain ⟨shores⟩ := C13Order36Shores.recruit G B C order blockDense bip overlap
  have stable := C13StableAsymmetricKernels.stable_cap colour symm avoid blue
  obtain ⟨inputs⟩ := C13Order36Augment.augment G D.decomposition B C memB memC order cOrder stable shores reserve
  exact C13CleanAugmentedClosure.excludes colour symm blue avoid inputs

#print axioms excludes
end Erdos556External.C13Bipartite36AtFrontier
