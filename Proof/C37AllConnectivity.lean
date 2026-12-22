module
import all Erdos556External.ActualCoreComponents
import all Odd18LateRows

namespace Erdos556External.C37AllConnectivity
open Erdos556 RamseyC9 SimpleGraph
set_option autoImplicit false

def Late : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 145) (sym : ∀ x y, colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 37 colour →
    ∀ K : Odd18Ramp.Core 18 (colourGraph colour sym c), 73≤K.vertices.length →
    ∀ D : Set {v : Fin 145 // v∈K.vertices}, D.ncard<Odd18LateRows.links K.vertices.length →
      (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
        {v | v∈K.vertices}).induce Dᶜ).Connected

end Erdos556External.C37AllConnectivity
