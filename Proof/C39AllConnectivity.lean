module
import all Erdos556External.ActualCoreComponents
import all Odd19LateRows

namespace Erdos556External.C39AllConnectivity
open Erdos556 RamseyC9 SimpleGraph
set_option autoImplicit false

def Late : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 153) (sym : ∀ x y, colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 39 colour →
    ∀ K : Odd19Ramp.Core 19 (colourGraph colour sym c), 77≤K.vertices.length →
    ∀ D : Set {v : Fin 153 // v∈K.vertices}, D.ncard<Odd19LateRows.links K.vertices.length →
      (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
        {v | v∈K.vertices}).induce Dᶜ).Connected

end Erdos556External.C39AllConnectivity
