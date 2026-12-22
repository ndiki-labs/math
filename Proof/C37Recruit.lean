module
import all C37LateDeparture
import all OddGeneralActualLayerStop
import all OddFlexibleTwoCuts

namespace Erdos556External.C37Recruit
open Erdos556 RamseyC9 OddFixedActualLayerStop188 OddCutBudgetArithmetic188
open OddGeneralLayerSchedule
set_option autoImplicit false
set_option maxRecDepth 16384

def shortSchedule : Profile :=
  ⟨18,3459,104,[83,94,101,104],by decide +kernel,by decide,by decide,by decide +kernel⟩

theorem advance : OddFlexibleTwoCuts.StopFromDeparture 18 3459 :=
  OddGeneralActualLayerStop.from_initial shortSchedule

theorem recruitment (departure : TeamC37Assembly.Departure)
    (colour : Erdos556.EdgeColouring 145) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (free : ¬MonochromaticCycle 37 colour)
    (dense : 3459≤(colourGraph colour sym c).edgeCount) : Nonempty (Stop (m:=18) colour c) :=
  advance colour sym c free dense (departure colour sym c free dense)

#print axioms advance
#print axioms recruitment
end Erdos556External.C37Recruit
