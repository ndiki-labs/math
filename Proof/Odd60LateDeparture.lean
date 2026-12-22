module
import all Odd60LateConnectivity
import all Odd60PostHeadMargin31

namespace Erdos556External.Odd60LateDeparture
open Erdos556 RamseyC9 Odd60RaisedRamp
set_option autoImplicit false

/-- Above the four head orders, every actual C121 core supplies a
departure, including the reduced-surplus residues. -/
theorem from_late_core
    (colour : Erdos556.EdgeColouring 481) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle 121 colour)
    (K : Core 60 (colourGraph colour sym c)) (late : 247≤K.vertices.length) :
    Odd62ActualLayerStop.InitialData (m:=60) colour c := by
  have degree := Odd60LateCap.late_degree late
  have stock : 60+10≤minimumDegree 60 K.vertices.length := by
    rw [degree]
    split_ifs with reduced
    · obtain ⟨_,_,range | range⟩ := reduced <;> omega
    · omega
  have density : K.vertices.length+31≤4*minimumDegree 60 K.vertices.length := by
    rw [degree]
    split_ifs with reduced
    · have residue := reduced.2.1
      omega
    · omega
  exact Odd60PostHeadMargin31.from_connected_core (m:=60) (by decide) (by decide)
    colour sym c absence K (by omega) stock density
    (Odd60LateConnectivity.connected_core colour sym c K late)

#print axioms from_late_core
end Erdos556External.Odd60LateDeparture
