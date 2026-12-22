module
import all C13StabilityOnColourBlocks
import all C13Bipartite39Closure
import all C13StabilityStop

/-! Christian Hissibini, private. The actual order-39 colouring
consumer after the closure of the stop above order fifteen. -/
namespace Erdos556External.C13Order39AfterStop

open Erdos556 C13StabilityRecruitment
set_option autoImplicit false

theorem cycle (base : Order15.{0})
    (colour : EdgeColouring 49) (symm : ∀ u v,colour u v=colour v u)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (b : Fin 39 ↪ Fin 49)
    (stable : C13BipartiteBlock.StableCap (RamseyC9.colourGraph colour symm blue) 20)
    (two : ((RamseyC9.colourGraph colour symm blue).induced b).IsTwoConnected)
    (bip : ((RamseyC9.colourGraph colour symm blue).induced b).Bipartite)
    (dense : 337≤((RamseyC9.colourGraph colour symm blue).induced b).edgeCount)
    (one : ∀ x,(∀ i,b i≠x) → ∀ i j,(RamseyC9.colourGraph colour symm blue).Adj x (b i) →
      (RamseyC9.colourGraph colour symm blue).Adj x (b j) → i=j) :
    MonochromaticCycle 13 colour :=
  C13Bipartite39Closure.cycle_at_block (C13StabilityOnColourBlocks.stability base C13StabilityStop.stability_stop)
    colour symm red green blue rg rb gb b stable two bip dense one

#check cycle
#print axioms cycle
end Erdos556External.C13Order39AfterStop
