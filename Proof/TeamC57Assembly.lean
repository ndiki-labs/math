module
import all Odd28FirstDeparture
import all Odd57TwoCuts
import all Odd28HeadClosure
import all Odd28LateConnectivity

namespace Erdos556External.TeamC57Assembly
open Erdos556 RamseyC9 SimpleGraph
set_option autoImplicit false
set_option maxRecDepth 32768

def LateDeparture : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 225) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 57 colour →
    ∀ (vertices : List (Fin 225)), vertices.Nodup → 113≤vertices.length →
      (∀ v∈vertices,Odd28Ramp.minimumDegree 28 vertices.length≤(colourGraph colour sym c).degreeIn vertices v) →
      (∀ D : Set {v : Fin 225 // v∈vertices},D.ncard<Odd28LateRows.links vertices.length →
        (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
          {v | v∈vertices}).induce Dᶜ).Connected) →
      Odd62ActualLayerStop.InitialData (m:=28) colour c

theorem departure (lateDeparture : LateDeparture) : Odd57TwoCuts.Departure := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd28Ramp.recruit (by decide : 28≤28) colour sym c absence
    (Odd28Ramp.terminal.trans_le dense)
  by_cases first : K.vertices.length=112
  · have enough := K.above
    rw [show K.vertices.length=4*28 from first,Odd28Ramp.first] at enough
    exact Odd28FirstDeparture.from_first_order (by decide : 28≤28) (by decide : 28≤28)
      colour sym c absence K.vertices K.distinct first (by omega)
  have low := K.lower
  have top := K.upper
  have later : 113≤K.vertices.length := by omega
  apply lateDeparture colour sym c absence K.vertices K.distinct later (K.minimum later)
  intro D few
  by_cases head : K.vertices.length≤115
  · have wide : Odd28LateRows.links K.vertices.length=26 := by
      have checked : ∀ s : Fin 116,113≤s.val → Odd28LateRows.links s.val=26 := by decide +kernel
      exact checked ⟨K.vertices.length,by omega⟩ later
    rw [wide] at few
    exact Odd28HeadClosure.connected (by decide : 28≤28) (by decide : 28≤28)
      colour sym c absence K later head D few
  exact Odd28LateConnectivity.connected_core (by decide : 28≤28) (by decide : 28≤28)
    colour sym c absence K (by omega) D few

theorem ramsey (lateDeparture : LateDeparture) : RamseyProperty 57 225 :=
  Odd57TwoCuts.ramsey (departure lateDeparture)

#check @ramsey
#print axioms ramsey
end Erdos556External.TeamC57Assembly
