module
import all OddTightActualStop
import all OddFlexibleTwoCuts
import all OddLowFirstDeparture

namespace Erdos556External.C33Recruit
open Erdos556 RamseyC9 OddFixedActualLayerStop188 OddTightSchedule
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def shortSchedule : Profile :=
  ⟨16,2693,93,[79,90,93],by decide +kernel,by decide,by decide,by decide +kernel⟩

theorem early : OddFlexibleTwoCuts.StopFromDeparture 16 2693 :=
  OddTightActualStop.from_initial shortSchedule

theorem advance : OddFlexibleTwoCuts.StopFromDeparture 16 2744 := by
  intro colour sym c free dense initial
  exact early colour sym c free ((by decide : 2693≤2744).trans dense) initial

theorem recruitment
    (departure : ∀ (colour : Erdos556.EdgeColouring 129) (sym : ∀ x y,colour x y=colour y x)
      (c : Fin 3), ¬MonochromaticCycle 33 colour →
      2744≤(colourGraph colour sym c).edgeCount → Odd62ActualLayerStop.InitialData (m:=16) colour c)
    (colour : Erdos556.EdgeColouring 129) (sym : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (free : ¬MonochromaticCycle 33 colour)
    (dense : 2744≤(colourGraph colour sym c).edgeCount) : Nonempty (Stop (m:=16) colour c) :=
  advance colour sym c free dense (departure colour sym c free dense)

#print axioms early
#print axioms advance
#print axioms recruitment
#print axioms OddLowFirstDeparture.from_first_order
end Erdos556External.C33Recruit
