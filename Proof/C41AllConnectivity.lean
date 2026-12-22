module
import all Erdos556External.ActualCoreComponents
import all Odd20LateRows

namespace Erdos556External.C41AllConnectivity
open Erdos556 RamseyC9 SimpleGraph
set_option autoImplicit false

def Late : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 161) (sym : ∀ x y, colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 41 colour →
    ∀ K : Odd20Ramp.Core 20 (colourGraph colour sym c), 81≤K.vertices.length →
    ∀ D : Set {v : Fin 161 // v∈K.vertices}, D.ncard<Odd20LateRows.links K.vertices.length →
      (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
        {v | v∈K.vertices}).induce Dᶜ).Connected

end Erdos556External.C41AllConnectivity
