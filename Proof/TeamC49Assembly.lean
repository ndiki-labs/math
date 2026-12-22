module
import all Odd24FirstDeparture
import all Odd49TwoCuts
import all Odd24HeadClosure
import all Odd24LateRows

namespace Erdos556External.TeamC49Assembly
open Erdos556 RamseyC9 SimpleGraph
set_option autoImplicit false
set_option maxRecDepth 32768

def LateDeparture : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 193) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 49 colour →
    ∀ (vertices : List (Fin 193)), vertices.Nodup → 97≤vertices.length →
      (∀ v∈vertices,Odd24Ramp.minimumDegree 24 vertices.length≤(colourGraph colour sym c).degreeIn vertices v) →
      (∀ D : Set {v : Fin 193 // v∈vertices},D.ncard<Odd24LateRows.links vertices.length →
        (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
          {v | v∈vertices}).induce Dᶜ).Connected) →
      Odd62ActualLayerStop.InitialData (m:=24) colour c

def LateConnectivity : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 193) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 49 colour →
    ∀ K : Odd24Ramp.Core 24 (colourGraph colour sym c), 100≤K.vertices.length →
    ∀ D : Set {v : Fin 193 // v∈K.vertices},D.ncard<Odd24LateRows.links K.vertices.length →
      (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
        {v | v∈K.vertices}).induce Dᶜ).Connected

theorem departure (lateConnectivity : LateConnectivity) (lateDeparture : LateDeparture) : Odd49TwoCuts.Departure := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd24Ramp.recruit (by decide : 24≤24) colour sym c absence
    (Odd24Ramp.terminal.trans_le dense)
  by_cases first : K.vertices.length=96
  · have enough := K.above
    rw [show K.vertices.length=4*24 from first,Odd24Ramp.first] at enough
    exact Odd24FirstDeparture.from_first_order (by decide : 24≤24) (by decide : 24≤24)
      colour sym c absence K.vertices K.distinct first (by omega)
  have low := K.lower
  have top := K.upper
  have later : 97≤K.vertices.length := by omega
  apply lateDeparture colour sym c absence K.vertices K.distinct later (K.minimum later)
  intro D few
  by_cases head : K.vertices.length≤99
  · have wide : Odd24LateRows.links K.vertices.length=20 := by
      have checked : ∀ s : Fin 100,97≤s.val → Odd24LateRows.links s.val=20 := by decide +kernel
      exact checked ⟨K.vertices.length,by omega⟩ later
    rw [wide] at few
    exact Odd24HeadClosure.connected (by decide : 24≤24) (by decide : 24≤24)
      colour sym c absence K later head D few
  exact lateConnectivity colour sym c absence K (by omega) D few

theorem ramsey (lateConnectivity : LateConnectivity) (lateDeparture : LateDeparture) : RamseyProperty 49 193 :=
  Odd49TwoCuts.ramsey (departure lateConnectivity lateDeparture)

#check @ramsey
#print axioms ramsey
end Erdos556External.TeamC49Assembly
