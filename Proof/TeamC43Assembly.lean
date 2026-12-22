module
import all Odd21FirstDeparture
import all Odd43TwoCuts
import all Odd21LateRows
import all C43AllConnectivity
import all Odd21HeadClosure

namespace Erdos556External.TeamC43Assembly
open Erdos556 RamseyC9 SimpleGraph
set_option autoImplicit false
set_option maxRecDepth 32768

def LateDeparture : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 169) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 43 colour →
    ∀ (vertices : List (Fin 169)), vertices.Nodup → 85≤vertices.length →
      (∀ v∈vertices,Odd21Ramp.minimumDegree 21 vertices.length≤(colourGraph colour sym c).degreeIn vertices v) →
      (∀ D : Set {v : Fin 169 // v∈vertices},D.ncard<Odd21LateRows.links vertices.length →
        (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
          {v | v∈vertices}).induce Dᶜ).Connected) →
      Odd62ActualLayerStop.InitialData (m:=21) colour c

def Connectivity : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 169) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 43 colour →
    ∀ K : Odd21Ramp.Core 21 (colourGraph colour sym c), 85≤K.vertices.length →
    ∀ D : Set {v : Fin 169 // v∈K.vertices},D.ncard<Odd21LateRows.links K.vertices.length →
      (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
        {v | v∈K.vertices}).induce Dᶜ).Connected

theorem connect (late : C43AllConnectivity.Late) : Connectivity := by
  intro colour sym c absence K later D few
  by_cases head : K.vertices.length≤86
  · have checked : ∀ s : Fin 87,85≤s.val →
        Odd21LateRows.links s.val≤Odd21HeadRows.headLimit 21 s.val := by decide +kernel
    have allowed := checked ⟨K.vertices.length,by omega⟩ later
    exact Odd21HeadClosure.connected (by decide : 21≤21) (by decide : 21≤21)
      colour sym c absence K later head D (few.trans_le allowed)
  exact late colour sym c absence K (by omega) D few

theorem departure (connectivity : Connectivity) (lateDeparture : LateDeparture) : Odd43TwoCuts.Departure := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd21Ramp.recruit (by decide : 21≤21) colour sym c absence
    (Odd21Ramp.terminal.trans_le dense)
  by_cases first : K.vertices.length=84
  · have enough := K.above
    rw [show K.vertices.length=4*21 from first,Odd21Ramp.first] at enough
    exact Odd21FirstDeparture.from_first_order (by decide : 21≤21) (by decide : 21≤21)
      colour sym c absence K.vertices K.distinct first (by omega)
  have later : 85≤K.vertices.length := by have low := K.lower; omega
  exact lateDeparture colour sym c absence K.vertices K.distinct later (K.minimum later)
    (connectivity colour sym c absence K later)

theorem ramsey (connectivity : Connectivity) (lateDeparture : LateDeparture) : RamseyProperty 43 169 :=
  Odd43TwoCuts.ramsey (departure connectivity lateDeparture)

#check @ramsey
#print axioms ramsey
end Erdos556External.TeamC43Assembly
