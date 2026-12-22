module
import all Erdos556External.OddFixedActualLayerStop188

namespace Erdos556External.C39RelaxedStop

open Erdos556 BipartiteLayerTransport ActualBipartiteLayers SaturatedExterior ExteriorPartitionBudget
set_option autoImplicit false

structure Stop {m : Nat} (colour : Erdos556.EdgeColouring (8*m+1)) (c : Fin 3) where
  sides : Bool → List (Fin (8*m+1))
  lower : Nat
  room : lower≤2*m-4
  distinct : (pool sides).Nodup
  independent : ∀ i,∀ x∈sides i,∀ y∈sides i,x≠y → colour x y≠c
  paths : ExactPaths (fun x y => colour x y=c) sides lower (2*m-1)
  enough : 23*m/4≤(pool sides).length
  shoreLower : ∀ i,2*m+4≤(sides i).length
  shoreUpper : ∀ i,(sides i).length≤4*m-4
  few : (multipleDomain sides (exterior sides) colour c).length≤1

end Erdos556External.C39RelaxedStop
