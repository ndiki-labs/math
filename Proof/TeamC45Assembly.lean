module
import all Odd22FirstDeparture
import all Odd45TwoCuts
import all Odd22LateRows
import all C45AllConnectivity
import all Odd22HeadClosure

namespace Erdos556External.TeamC45Assembly
open Erdos556 RamseyC9 SimpleGraph
set_option autoImplicit false
set_option maxRecDepth 32768

def LateDeparture : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 177) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 45 colour →
    ∀ (vertices : List (Fin 177)), vertices.Nodup → 89≤vertices.length →
      (∀ v∈vertices,Odd22Ramp.minimumDegree 22 vertices.length≤(colourGraph colour sym c).degreeIn vertices v) →
      (∀ D : Set {v : Fin 177 // v∈vertices},D.ncard<Odd22LateRows.links vertices.length →
        (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
          {v | v∈vertices}).induce Dᶜ).Connected) →
      Odd62ActualLayerStop.InitialData (m:=22) colour c

def Connectivity : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 177) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 45 colour →
    ∀ K : Odd22Ramp.Core 22 (colourGraph colour sym c), 89≤K.vertices.length →
    ∀ D : Set {v : Fin 177 // v∈K.vertices},D.ncard<Odd22LateRows.links K.vertices.length →
      (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
        {v | v∈K.vertices}).induce Dᶜ).Connected

theorem connect (late : C45AllConnectivity.Late) : Connectivity := by
  intro colour sym c absence K later D few
  by_cases head : K.vertices.length≤91
  · have checked : ∀ s : Fin 92,89≤s.val →
        Odd22LateRows.links s.val≤Odd22HeadRows.headLimit 22 s.val := by decide +kernel
    have allowed := checked ⟨K.vertices.length,by omega⟩ later
    exact Odd22HeadClosure.connected (by decide : 22≤22) (by decide : 22≤22)
      colour sym c absence K later head D (few.trans_le allowed)
  exact late colour sym c absence K (by omega) D few

theorem departure (connectivity : Connectivity) (lateDeparture : LateDeparture) : Odd45TwoCuts.Departure := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd22Ramp.recruit (by decide : 22≤22) colour sym c absence
    (Odd22Ramp.terminal.trans_le dense)
  by_cases first : K.vertices.length=88
  · have enough := K.above
    rw [show K.vertices.length=4*22 from first,Odd22Ramp.first] at enough
    exact Odd22FirstDeparture.from_first_order (by decide : 22≤22) (by decide : 22≤22)
      colour sym c absence K.vertices K.distinct first (by omega)
  have later : 89≤K.vertices.length := by have low := K.lower; omega
  exact lateDeparture colour sym c absence K.vertices K.distinct later (K.minimum later)
    (connectivity colour sym c absence K later)

theorem ramsey (connectivity : Connectivity) (lateDeparture : LateDeparture) : RamseyProperty 45 177 :=
  Odd45TwoCuts.ramsey (departure connectivity lateDeparture)

#check @ramsey
#print axioms ramsey
end Erdos556External.TeamC45Assembly
