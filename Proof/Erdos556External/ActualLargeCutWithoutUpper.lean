module
import all Erdos556External.ConsecutiveCycleUpper
import all Erdos556External.ActualLargeCutExclusion

/-! Private #556, Christian Hissibini. Actual r85 large-cut consumer with
the consecutive-cycle premise discharged. Initial actual paths and global
stable bound remain explicit. No unconditional master claim.
-/
namespace Erdos556External.ActualLargeCutExclusion
open Erdos556 BipartiteLayerTransport
set_option autoImplicit false

theorem order_bound {m lower upperLength : Nat} (six : 6≤m)
    (sides : Bool → List (Fin (8*m+1))) (cutDistinct : (pool sides).Nodup)
    (colour : EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (independent : ∀ i,∀ a∈sides i,∀ b∈sides i,a≠b → colour a b≠blue)
    (paths : ExactPaths (fun x y => colour x y=blue) sides lower upperLength)
    (low : lower≤2*m-2) (high : 2*m-1≤upperLength)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour)
    (stableCap : ∀ xs : List (Fin (8*m+1)),xs.Nodup →
      (∀ x∈xs,∀ y∈xs,x≠y → colour x y≠blue) → xs.length≤4*m-4) :
    (pool sides).length<7*m-4 :=
  order_bound_under_consecutive_upper six (AlternatingCycleWindow.upper_of_six six)
    sides cutDistinct colour symmetric blue independent paths low high cycleFree stableCap

#check order_bound
#print axioms order_bound
end Erdos556External.ActualLargeCutExclusion
