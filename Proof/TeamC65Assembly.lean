module
import all Odd32FirstDeparture
import all Odd65TwoCuts
import all Odd32HeadClosure
import all Odd32LateConnectivity

namespace Erdos556External.TeamC65Assembly
open Erdos556 RamseyC9 SimpleGraph
set_option autoImplicit false
set_option maxRecDepth 32768

def LateDeparture : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 257) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 65 colour →
    ∀ (vertices : List (Fin 257)), vertices.Nodup → 129≤vertices.length →
      (∀ v∈vertices,Odd32Ramp.minimumDegree 32 vertices.length≤(colourGraph colour sym c).degreeIn vertices v) →
      (∀ D : Set {v : Fin 257 // v∈vertices},D.ncard<Odd32LateRows.links vertices.length →
        (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
          {v | v∈vertices}).induce Dᶜ).Connected) →
      Odd62ActualLayerStop.InitialData (m:=32) colour c

theorem departure (lateDeparture : LateDeparture) : Odd65TwoCuts.Departure := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd32Ramp.recruit (by decide : 32≤32) colour sym c absence
    (Odd32Ramp.terminal.trans_le dense)
  by_cases first : K.vertices.length=128
  · have enough := K.above
    rw [show K.vertices.length=4*32 from first,Odd32Ramp.first] at enough
    exact Odd32FirstDeparture.from_first_order (by decide : 32≤32) (by decide : 32≤32)
      colour sym c absence K.vertices K.distinct first (by omega)
  have low := K.lower
  have top := K.upper
  have later : 129≤K.vertices.length := by omega
  apply lateDeparture colour sym c absence K.vertices K.distinct later (K.minimum later)
  intro D few
  by_cases head : K.vertices.length≤134
  · let n := K.vertices.length
    have outPeak : Odd32LateRows.peakBand n=false := by
      unfold Odd32LateRows.peakBand
      exact decide_eq_false (by change n≤134 at head;omega)
    have outHigher : Odd32LateRows.higherBand n=false := by
      unfold Odd32LateRows.higherBand
      exact decide_eq_false (by change n≤134 at head;omega)
    have outPaid : Odd32LateRows.paidBand n=false := by
      unfold Odd32LateRows.paidBand
      exact decide_eq_false (by change n≤134 at head;omega)
    have wide : Odd32LateRows.links K.vertices.length=26 := by
      change Odd32LateRows.links n=26
      simp [Odd32LateRows.links,outPeak,outHigher,outPaid]
    rw [wide] at few
    exact Odd32HeadClosure.connected (by decide : 32≤32) (by decide : 32≤32)
      colour sym c absence K later head D few
  exact Odd32LateConnectivity.connected_core (by decide : 32≤32) (by decide : 32≤32)
    colour sym c absence K (by omega) D few

theorem ramsey (lateDeparture : LateDeparture) : RamseyProperty 65 257 :=
  Odd65TwoCuts.ramsey (departure lateDeparture)

#check @ramsey
#print axioms ramsey
end Erdos556External.TeamC65Assembly
