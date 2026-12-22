module
import all Odd19FirstDeparture
import all C39Better
import all Odd19LateRows
import all C39AllConnectivity

namespace Erdos556External.TeamC39Assembly
open Erdos556 RamseyC9 SimpleGraph
set_option autoImplicit false
set_option maxRecDepth 32768

def LateDeparture : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 153) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 39 colour →
    ∀ (vertices : List (Fin 153)), vertices.Nodup → 77≤vertices.length →
      (∀ v∈vertices,Odd19Ramp.minimumDegree 19 vertices.length≤(colourGraph colour sym c).degreeIn vertices v) →
      (∀ D : Set {v : Fin 153 // v∈vertices},D.ncard<Odd19LateRows.links vertices.length →
        (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
          {v | v∈vertices}).induce Dᶜ).Connected) →
      Odd62ActualLayerStop.InitialData (m:=19) colour c

def Connectivity : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 153) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 39 colour →
    ∀ K : Odd19Ramp.Core 19 (colourGraph colour sym c), 77≤K.vertices.length →
    ∀ D : Set {v : Fin 153 // v∈K.vertices},D.ncard<Odd19LateRows.links K.vertices.length →
      (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
        {v | v∈K.vertices}).induce Dᶜ).Connected

theorem connect (late : C39AllConnectivity.Late) : Connectivity := late

theorem departure (connectivity : Connectivity) (lateDeparture : LateDeparture) : C39Better.Departure := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd19Ramp.recruit (by decide : 19≤19) colour sym c absence
    (Odd19Ramp.terminal.trans_le dense)
  by_cases first : K.vertices.length=76
  · have enough := K.above
    rw [show K.vertices.length=4*19 from first,Odd19Ramp.first] at enough
    exact Odd19FirstDeparture.from_first_order (by decide : 19≤19) (by decide : 19≤19)
      colour sym c absence K.vertices K.distinct first (by omega)
  have later : 77≤K.vertices.length := by have low := K.lower; omega
  exact lateDeparture colour sym c absence K.vertices K.distinct later (K.minimum later)
    (connectivity colour sym c absence K later)

theorem ramsey (connectivity : Connectivity) (lateDeparture : LateDeparture) : RamseyProperty 39 153 :=
  C39Better.ramsey_from_departure (departure connectivity lateDeparture)

#check @ramsey
#print axioms ramsey
end Erdos556External.TeamC39Assembly
