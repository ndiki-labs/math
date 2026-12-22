module
import all Odd26FirstDeparture
import all Odd53TwoCuts
import all Odd26HeadClosure
import all Odd26LateConnectivity

namespace Erdos556External.TeamC53Assembly
open Erdos556 RamseyC9 SimpleGraph
set_option autoImplicit false
set_option maxRecDepth 32768

def LateDeparture : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 209) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 53 colour →
    ∀ (vertices : List (Fin 209)), vertices.Nodup → 105≤vertices.length →
      (∀ v∈vertices,Odd26Ramp.minimumDegree 26 vertices.length≤(colourGraph colour sym c).degreeIn vertices v) →
      (∀ D : Set {v : Fin 209 // v∈vertices},D.ncard<Odd26LateRows.links vertices.length →
        (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
          {v | v∈vertices}).induce Dᶜ).Connected) →
      Odd62ActualLayerStop.InitialData (m:=26) colour c

theorem departure (lateDeparture : LateDeparture) : Odd53TwoCuts.Departure := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd26Ramp.recruit (by decide : 26≤26) colour sym c absence
    (Odd26Ramp.terminal.trans_le dense)
  by_cases first : K.vertices.length=104
  · have enough := K.above
    rw [show K.vertices.length=4*26 from first,Odd26Ramp.first] at enough
    exact Odd26FirstDeparture.from_first_order (by decide : 26≤26) (by decide : 26≤26)
      colour sym c absence K.vertices K.distinct first (by omega)
  have low := K.lower
  have top := K.upper
  have later : 105≤K.vertices.length := by omega
  apply lateDeparture colour sym c absence K.vertices K.distinct later (K.minimum later)
  intro D few
  by_cases head : K.vertices.length≤107
  · have wide : Odd26LateRows.links K.vertices.length=24 := by
      have checked : ∀ s : Fin 108,105≤s.val → Odd26LateRows.links s.val=24 := by decide +kernel
      exact checked ⟨K.vertices.length,by omega⟩ later
    rw [wide] at few
    exact Odd26HeadClosure.connected (by decide : 26≤26) (by decide : 26≤26)
      colour sym c absence K later head D few
  exact Odd26LateConnectivity.connected_core (by decide : 26≤26) (by decide : 26≤26)
    colour sym c absence K (by omega) D few

theorem ramsey (lateDeparture : LateDeparture) : RamseyProperty 53 209 :=
  Odd53TwoCuts.ramsey (departure lateDeparture)

#check @ramsey
#print axioms ramsey
end Erdos556External.TeamC53Assembly
