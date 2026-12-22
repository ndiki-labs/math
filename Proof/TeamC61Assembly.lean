module
import all Odd30FirstDeparture
import all Odd61TwoCuts
import all Odd30HeadClosure
import all Odd30LateConnectivity

namespace Erdos556External.TeamC61Assembly
open Erdos556 RamseyC9 SimpleGraph
set_option autoImplicit false
set_option maxRecDepth 32768

def LateDeparture : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 241) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 61 colour →
    ∀ (vertices : List (Fin 241)), vertices.Nodup → 121≤vertices.length →
      (∀ v∈vertices,Odd30Ramp.minimumDegree 30 vertices.length≤(colourGraph colour sym c).degreeIn vertices v) →
      (∀ D : Set {v : Fin 241 // v∈vertices},D.ncard<Odd30LateRows.links vertices.length →
        (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
          {v | v∈vertices}).induce Dᶜ).Connected) →
      Odd62ActualLayerStop.InitialData (m:=30) colour c

theorem departure (lateDeparture : LateDeparture) : Odd61TwoCuts.Departure := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd30Ramp.recruit (by decide : 30≤30) colour sym c absence
    (Odd30Ramp.terminal.trans_le dense)
  by_cases first : K.vertices.length=120
  · have enough := K.above
    rw [show K.vertices.length=4*30 from first,Odd30Ramp.first] at enough
    exact Odd30FirstDeparture.from_first_order (by decide : 30≤30) (by decide : 30≤30)
      colour sym c absence K.vertices K.distinct first (by omega)
  have low := K.lower
  have top := K.upper
  have later : 121≤K.vertices.length := by omega
  apply lateDeparture colour sym c absence K.vertices K.distinct later (K.minimum later)
  intro D few
  by_cases head : K.vertices.length≤125
  · have wide : Odd30LateRows.links K.vertices.length=26 := by
      have checked : ∀ s : Fin 126,121≤s.val → Odd30LateRows.links s.val=26 := by decide +kernel
      exact checked ⟨K.vertices.length,by omega⟩ later
    rw [wide] at few
    exact Odd30HeadClosure.connected (by decide : 30≤30) (by decide : 30≤30)
      colour sym c absence K later head D few
  exact Odd30LateConnectivity.connected_core (by decide : 30≤30) (by decide : 30≤30)
    colour sym c absence K (by omega) D few

theorem ramsey (lateDeparture : LateDeparture) : RamseyProperty 61 241 :=
  Odd61TwoCuts.ramsey (departure lateDeparture)

#check @ramsey
#print axioms ramsey
end Erdos556External.TeamC61Assembly
