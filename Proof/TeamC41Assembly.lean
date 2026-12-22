module
import all Odd20FirstDeparture
import all Odd41TwoCuts
import all Odd20LateRows
import all C41AllConnectivity

namespace Erdos556External.TeamC41Assembly
open Erdos556 RamseyC9 SimpleGraph
set_option autoImplicit false
set_option maxRecDepth 32768

def LateDeparture : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 161) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 41 colour →
    ∀ (vertices : List (Fin 161)), vertices.Nodup → 81≤vertices.length →
      (∀ v∈vertices,Odd20Ramp.minimumDegree 20 vertices.length≤(colourGraph colour sym c).degreeIn vertices v) →
      (∀ D : Set {v : Fin 161 // v∈vertices},D.ncard<Odd20LateRows.links vertices.length →
        (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
          {v | v∈vertices}).induce Dᶜ).Connected) →
      Odd62ActualLayerStop.InitialData (m:=20) colour c

def Connectivity : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 161) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 41 colour →
    ∀ K : Odd20Ramp.Core 20 (colourGraph colour sym c), 81≤K.vertices.length →
    ∀ D : Set {v : Fin 161 // v∈K.vertices},D.ncard<Odd20LateRows.links K.vertices.length →
      (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
        {v | v∈K.vertices}).induce Dᶜ).Connected

theorem connect (late : C41AllConnectivity.Late) : Connectivity := late

theorem departure (connectivity : Connectivity) (lateDeparture : LateDeparture) : Odd41TwoCuts.Departure := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd20Ramp.recruit (by decide : 20≤20) colour sym c absence
    (Odd20Ramp.terminal.trans_le dense)
  by_cases first : K.vertices.length=80
  · have enough := K.above
    rw [show K.vertices.length=4*20 from first,Odd20Ramp.first] at enough
    exact Odd20FirstDeparture.from_first_order (by decide : 20≤20) (by decide : 20≤20)
      colour sym c absence K.vertices K.distinct first (by omega)
  have later : 81≤K.vertices.length := by have low := K.lower; omega
  exact lateDeparture colour sym c absence K.vertices K.distinct later (K.minimum later)
    (connectivity colour sym c absence K later)

theorem ramsey (connectivity : Connectivity) (lateDeparture : LateDeparture) : RamseyProperty 41 161 :=
  Odd41TwoCuts.ramsey (departure connectivity lateDeparture)

#check @ramsey
#print axioms ramsey
end Erdos556External.TeamC41Assembly
