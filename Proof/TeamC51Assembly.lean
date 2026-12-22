module
import all Odd25FirstDeparture
import all Odd51TwoCuts
import all Odd25HeadClosure
import all Odd25LateRows

namespace Erdos556External.TeamC51Assembly
open Erdos556 RamseyC9 SimpleGraph
set_option autoImplicit false
set_option maxRecDepth 32768

def LateDeparture : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 201) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 51 colour →
    ∀ (vertices : List (Fin 201)), vertices.Nodup → 101≤vertices.length →
      (∀ v∈vertices,Odd25Ramp.minimumDegree 25 vertices.length≤(colourGraph colour sym c).degreeIn vertices v) →
      (∀ D : Set {v : Fin 201 // v∈vertices},D.ncard<Odd25LateRows.links vertices.length →
        (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
          {v | v∈vertices}).induce Dᶜ).Connected) →
      Odd62ActualLayerStop.InitialData (m:=25) colour c

def LateConnectivity : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 201) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 51 colour →
    ∀ K : Odd25Ramp.Core 25 (colourGraph colour sym c), 104≤K.vertices.length →
    ∀ D : Set {v : Fin 201 // v∈K.vertices},D.ncard<Odd25LateRows.links K.vertices.length →
      (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
        {v | v∈K.vertices}).induce Dᶜ).Connected

theorem departure (lateConnectivity : LateConnectivity) (lateDeparture : LateDeparture) : Odd51TwoCuts.Departure := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd25Ramp.recruit (by decide : 25≤25) colour sym c absence
    (Odd25Ramp.terminal.trans_le dense)
  by_cases first : K.vertices.length=100
  · have enough := K.above
    rw [show K.vertices.length=4*25 from first,Odd25Ramp.first] at enough
    exact Odd25FirstDeparture.from_first_order (by decide : 25≤25) (by decide : 25≤25)
      colour sym c absence K.vertices K.distinct first (by omega)
  have low := K.lower
  have top := K.upper
  have later : 101≤K.vertices.length := by omega
  apply lateDeparture colour sym c absence K.vertices K.distinct later (K.minimum later)
  intro D few
  by_cases head : K.vertices.length≤103
  · have wide : Odd25LateRows.links K.vertices.length=24 := by
      have checked : ∀ s : Fin 104,101≤s.val → Odd25LateRows.links s.val=24 := by decide +kernel
      exact checked ⟨K.vertices.length,by omega⟩ later
    rw [wide] at few
    exact Odd25HeadClosure.connected (by decide : 25≤25) (by decide : 25≤25)
      colour sym c absence K later head D few
  exact lateConnectivity colour sym c absence K (by omega) D few

theorem ramsey (lateConnectivity : LateConnectivity) (lateDeparture : LateDeparture) : RamseyProperty 51 201 :=
  Odd51TwoCuts.ramsey (departure lateConnectivity lateDeparture)

#check @ramsey
#print axioms ramsey
end Erdos556External.TeamC51Assembly
