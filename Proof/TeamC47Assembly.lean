module
import all Odd23FirstDeparture
import all Odd47TwoCuts
import all Odd23LateRows

namespace Erdos556External.TeamC47Assembly
open Erdos556 RamseyC9 SimpleGraph
set_option autoImplicit false
set_option maxRecDepth 32768

def LateDeparture : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 185) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 47 colour →
    ∀ (vertices : List (Fin 185)), vertices.Nodup → 93≤vertices.length →
      (∀ v∈vertices,Odd23Ramp.minimumDegree 23 vertices.length≤(colourGraph colour sym c).degreeIn vertices v) →
      (∀ D : Set {v : Fin 185 // v∈vertices},D.ncard<Odd23LateRows.links vertices.length →
        (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
          {v | v∈vertices}).induce Dᶜ).Connected) →
      Odd62ActualLayerStop.InitialData (m:=23) colour c

def Connectivity : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 185) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 47 colour →
    ∀ K : Odd23Ramp.Core 23 (colourGraph colour sym c), 93≤K.vertices.length →
    ∀ D : Set {v : Fin 185 // v∈K.vertices},D.ncard<Odd23LateRows.links K.vertices.length →
      (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
        {v | v∈K.vertices}).induce Dᶜ).Connected

theorem departure (connectivity : Connectivity) (lateDeparture : LateDeparture) : Odd47TwoCuts.Departure := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd23Ramp.recruit (by decide : 23≤23) colour sym c absence
    (Odd23Ramp.terminal.trans_le dense)
  by_cases first : K.vertices.length=92
  · have enough := K.above
    rw [show K.vertices.length=4*23 from first,Odd23Ramp.first] at enough
    exact Odd23FirstDeparture.from_first_order (by decide : 23≤23) (by decide : 23≤23)
      colour sym c absence K.vertices K.distinct first (by omega)
  have later : 93≤K.vertices.length := by have low := K.lower; omega
  exact lateDeparture colour sym c absence K.vertices K.distinct later (K.minimum later)
    (connectivity colour sym c absence K later)

theorem ramsey (connectivity : Connectivity) (lateDeparture : LateDeparture) : RamseyProperty 47 185 :=
  Odd47TwoCuts.ramsey (departure connectivity lateDeparture)

#check @ramsey
#print axioms ramsey
end Erdos556External.TeamC47Assembly
