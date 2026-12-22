module
import all Odd29FirstDeparture
import all MasterOdd59TwoCuts
import all Odd29HeadClosure
import all Odd29LateConnectivity

namespace Erdos556External.MasterTeamC59Assembly
open Erdos556 RamseyC9 SimpleGraph
set_option autoImplicit false
set_option maxRecDepth 32768

def LateDeparture : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 233) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 59 colour →
    ∀ (vertices : List (Fin 233)), vertices.Nodup → 117≤vertices.length →
      (∀ v∈vertices,Odd29Ramp.minimumDegree 29 vertices.length≤(colourGraph colour sym c).degreeIn vertices v) →
      (∀ D : Set {v : Fin 233 // v∈vertices},D.ncard<Odd29LateRows.links vertices.length →
        (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
          {v | v∈vertices}).induce Dᶜ).Connected) →
      Odd62ActualLayerStop.InitialData (m:=29) colour c

theorem departure (lateDeparture : LateDeparture) : MasterOdd59TwoCuts.Departure := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd29Ramp.recruit (by decide : 29≤29) colour sym c absence
    (Odd29Ramp.terminal.trans_le dense)
  by_cases first : K.vertices.length=116
  · have enough := K.above
    rw [show K.vertices.length=4*29 from first,Odd29Ramp.first] at enough
    exact Odd29FirstDeparture.from_first_order (by decide : 29≤29) (by decide : 29≤29)
      colour sym c absence K.vertices K.distinct first (by omega)
  have low := K.lower
  have top := K.upper
  have later : 117≤K.vertices.length := by omega
  apply lateDeparture colour sym c absence K.vertices K.distinct later (K.minimum later)
  intro D few
  by_cases head : K.vertices.length≤119
  · have wide : Odd29LateRows.links K.vertices.length=26 := by
      have checked : ∀ s : Fin 120,117≤s.val → Odd29LateRows.links s.val=26 := by decide +kernel
      exact checked ⟨K.vertices.length,by omega⟩ later
    rw [wide] at few
    exact Odd29HeadClosure.connected (by decide : 29≤29) (by decide : 29≤29)
      colour sym c absence K later head D few
  exact Odd29LateConnectivity.connected_core (by decide : 29≤29) (by decide : 29≤29)
    colour sym c absence K (by omega) D few

theorem ramsey (lateDeparture : LateDeparture) : RamseyProperty 59 233 :=
  MasterOdd59TwoCuts.ramsey (departure lateDeparture)

#check @ramsey
#print axioms ramsey
end Erdos556External.MasterTeamC59Assembly
