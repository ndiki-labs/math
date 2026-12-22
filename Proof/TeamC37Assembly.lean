module
import all OddSmallFirstDeparture
import all Odd62ActualLayerStop
import all Odd18LateRows
import all C37AllConnectivity

namespace Erdos556External.TeamC37Assembly
open Erdos556 RamseyC9 SimpleGraph
set_option autoImplicit false
set_option maxRecDepth 32768

def LateDeparture : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 145) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 37 colour →
    ∀ (vertices : List (Fin 145)), vertices.Nodup → 73≤vertices.length →
      (∀ v∈vertices,Odd18Ramp.minimumDegree 18 vertices.length≤(colourGraph colour sym c).degreeIn vertices v) →
      (∀ D : Set {v : Fin 145 // v∈vertices},D.ncard<Odd18LateRows.links vertices.length →
        (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
          {v | v∈vertices}).induce Dᶜ).Connected) →
      Odd62ActualLayerStop.InitialData (m:=18) colour c

def Connectivity : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 145) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 37 colour →
    ∀ K : Odd18Ramp.Core 18 (colourGraph colour sym c), 73≤K.vertices.length →
    ∀ D : Set {v : Fin 145 // v∈K.vertices},D.ncard<Odd18LateRows.links K.vertices.length →
      (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
        {v | v∈K.vertices}).induce Dᶜ).Connected

theorem connect (late : C37AllConnectivity.Late) : Connectivity := late

def Departure : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 145) (symmetric : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 37 colour → 3459≤(colourGraph colour symmetric c).edgeCount →
    Odd62ActualLayerStop.InitialData (m:=18) colour c

theorem departure (connectivity : Connectivity) (lateDeparture : LateDeparture) : Departure := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd18Ramp.recruit (by decide : 18≤18) colour sym c absence
    (Odd18Ramp.terminal.trans_le dense)
  by_cases first : K.vertices.length=72
  · have enough := K.above
    rw [show K.vertices.length=4*18 from first,Odd18Ramp.first] at enough
    exact OddSmallFirstDeparture.from_first_order (by decide : 17≤18) (by decide : 18≤18)
      colour sym c absence K.vertices K.distinct first (by omega)
  have later : 73≤K.vertices.length := by have low := K.lower; omega
  exact lateDeparture colour sym c absence K.vertices K.distinct later (K.minimum later)
    (connectivity colour sym c absence K later)

#print axioms departure
end Erdos556External.TeamC37Assembly
