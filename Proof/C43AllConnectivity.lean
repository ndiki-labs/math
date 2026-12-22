module
import all Erdos556External.ActualCoreComponents
import all Odd21LateRows

namespace Erdos556External.C43AllConnectivity
open Erdos556 RamseyC9 SimpleGraph
set_option autoImplicit false

def Late : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 169) (sym : ∀ x y, colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 43 colour →
    ∀ K : Odd21Ramp.Core 21 (colourGraph colour sym c), 87≤K.vertices.length →
    ∀ D : Set {v : Fin 169 // v∈K.vertices}, D.ncard<Odd21LateRows.links K.vertices.length →
      (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
        {v | v∈K.vertices}).induce Dᶜ).Connected

end Erdos556External.C43AllConnectivity
