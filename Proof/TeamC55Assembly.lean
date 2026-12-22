module
import all Odd27FirstDeparture
import all Odd55TwoCuts
import all Odd27HeadClosure
import all Odd27LateConnectivity

namespace Erdos556External.TeamC55Assembly
open Erdos556 RamseyC9 SimpleGraph
set_option autoImplicit false
set_option maxRecDepth 32768

def LateDeparture : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 217) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 55 colour →
    ∀ (vertices : List (Fin 217)), vertices.Nodup → 109≤vertices.length →
      (∀ v∈vertices,Odd27Ramp.minimumDegree 27 vertices.length≤(colourGraph colour sym c).degreeIn vertices v) →
      (∀ D : Set {v : Fin 217 // v∈vertices},D.ncard<Odd27LateRows.links vertices.length →
        (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
          {v | v∈vertices}).induce Dᶜ).Connected) →
      Odd62ActualLayerStop.InitialData (m:=27) colour c

theorem departure (lateDeparture : LateDeparture) : Odd55TwoCuts.Departure := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd27Ramp.recruit (by decide : 27≤27) colour sym c absence
    (Odd27Ramp.terminal.trans_le dense)
  by_cases first : K.vertices.length=108
  · have enough := K.above
    rw [show K.vertices.length=4*27 from first,Odd27Ramp.first] at enough
    exact Odd27FirstDeparture.from_first_order (by decide : 27≤27) (by decide : 27≤27)
      colour sym c absence K.vertices K.distinct first (by omega)
  have low := K.lower
  have top := K.upper
  have later : 109≤K.vertices.length := by omega
  apply lateDeparture colour sym c absence K.vertices K.distinct later (K.minimum later)
  intro D few
  by_cases head : K.vertices.length≤111
  · have wide : Odd27LateRows.links K.vertices.length=25 := by
      have checked : ∀ s : Fin 112,109≤s.val → Odd27LateRows.links s.val=25 := by decide +kernel
      exact checked ⟨K.vertices.length,by omega⟩ later
    rw [wide] at few
    exact Odd27HeadClosure.connected (by decide : 27≤27) (by decide : 27≤27)
      colour sym c absence K later head D few
  exact Odd27LateConnectivity.connected_core (by decide : 27≤27) (by decide : 27≤27)
    colour sym c absence K (by omega) D few

theorem ramsey (lateDeparture : LateDeparture) : RamseyProperty 55 217 :=
  Odd55TwoCuts.ramsey (departure lateDeparture)

#check @ramsey
#print axioms ramsey
end Erdos556External.TeamC55Assembly
