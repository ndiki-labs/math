module
import all Erdos556External.ActualCoreComponents
import all Odd22LateRows

namespace Erdos556External.C45AllConnectivity
open Erdos556 RamseyC9 SimpleGraph
set_option autoImplicit false

def Late : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 177) (sym : ∀ x y, colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 45 colour →
    ∀ K : Odd22Ramp.Core 22 (colourGraph colour sym c), 92≤K.vertices.length →
    ∀ D : Set {v : Fin 177 // v∈K.vertices}, D.ncard<Odd22LateRows.links K.vertices.length →
      (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
        {v | v∈K.vertices}).induce Dᶜ).Connected

end Erdos556External.C45AllConnectivity
