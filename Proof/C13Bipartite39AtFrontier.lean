module
import all C13Order39AfterStop
import all C13Order15Kernel
import all C13ColourBlockOutside

/-! Christian Hissibini, private. The order-39 bipartite branch of the
dense-block reduction closes on the actual colour and block returned
by that reduction. Both stability stop obligations are consumed. -/
namespace Erdos556External.C13Bipartite39AtFrontier

open Erdos556 RamseyC9
set_option autoImplicit false

theorem excludes (colour : Erdos556.EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (blue : Fin 3) (avoid : ¬MonochromaticCycle 13 colour)
    (D : (colourGraph colour symm blue).BlockDecomposition)
    (B : VertexSubset 49) (member : B∈D.blocks) (order : B.order=39)
    (bipartite : ((colourGraph colour symm blue).induced B.vertex).Bipartite)
    (density : C13OddRimBudget.manuscriptFloor B.order≤
      ((colourGraph colour symm blue).induced B.vertex).edgeCount) : False := by
  classical
  cases B with
  | mk n vertex once =>
    change n=39 at order
    subst n
    let B : VertexSubset 49 := ⟨39,vertex,once⟩
    let b : Fin 39 ↪ Fin 49 := ⟨vertex,once⟩
    let red := blue+1
    let green := blue+2
    have rg : red≠green := by
      intro eq
      have same := congrArg Fin.val eq
      change (blue.val+1)%3=(blue.val+2)%3 at same
      have lt := blue.isLt
      omega
    have rb : red≠blue := by
      intro eq
      have same := congrArg Fin.val eq
      change (blue.val+1)%3=blue.val at same
      have lt := blue.isLt
      omega
    have gb : green≠blue := by
      intro eq
      have same := congrArg Fin.val eq
      change (blue.val+2)%3=blue.val at same
      have lt := blue.isLt
      omega
    have two : ((colourGraph colour symm blue).induced b).IsTwoConnected :=
      (D.connected B member).resolve_left (by change (39 : Nat)≠2;decide)
    have sufficient : 337≤C13OddRimBudget.manuscriptFloor 39 := by decide +kernel
    have dense : 337≤((colourGraph colour symm blue).induced b).edgeCount := sufficient.trans density
    have single (x : Fin 49) (fresh : ∀ i,b i≠x) (i j : Fin 39)
        (left : (colourGraph colour symm blue).Adj x (b i))
        (right : (colourGraph colour symm blue).Adj x (b j)) : i=j :=
      D.outside_attachment B member x fresh i j left right
    have stable := C13StableAsymmetricKernels.stable_cap colour symm avoid blue
    exact avoid (C13Order39AfterStop.cycle C13Order15Kernel.order15 colour symm red green blue
      rg rb gb b stable two bipartite dense single)

#check excludes
#print axioms excludes
end Erdos556External.C13Bipartite39AtFrontier
