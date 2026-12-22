module
import all Odd31FirstDeparture
import all Odd63TwoCuts
import all Odd31HeadClosure
import all Odd31LateConnectivity

namespace Erdos556External.TeamC63Assembly
open Erdos556 RamseyC9 SimpleGraph
set_option autoImplicit false
set_option maxRecDepth 32768

def LateDeparture : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 249) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 63 colour →
    ∀ (vertices : List (Fin 249)), vertices.Nodup → 125≤vertices.length →
      (∀ v∈vertices,Odd31Ramp.minimumDegree 31 vertices.length≤(colourGraph colour sym c).degreeIn vertices v) →
      (∀ D : Set {v : Fin 249 // v∈vertices},D.ncard<Odd31LateRows.links vertices.length →
        (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
          {v | v∈vertices}).induce Dᶜ).Connected) →
      Odd62ActualLayerStop.InitialData (m:=31) colour c

theorem departure (lateDeparture : LateDeparture) : Odd63TwoCuts.Departure := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd31Ramp.recruit (by decide : 31≤31) colour sym c absence
    ((Odd31Ramp.terminal.trans_le (by decide : 10118≤10119)).trans_le dense)
  by_cases first : K.vertices.length=124
  · have enough := K.above
    rw [show K.vertices.length=4*31 from first,Odd31Ramp.first] at enough
    exact Odd31FirstDeparture.from_first_order (by decide : 31≤31) (by decide : 31≤31)
      colour sym c absence K.vertices K.distinct first (by omega)
  have low := K.lower
  have top := K.upper
  have later : 125≤K.vertices.length := by omega
  apply lateDeparture colour sym c absence K.vertices K.distinct later (K.minimum later)
  intro D few
  by_cases head : K.vertices.length≤130
  · let n := K.vertices.length
    have outPeak : Odd31LateRows.peakBand n=false := by
      unfold Odd31LateRows.peakBand
      exact decide_eq_false (by change n≤130 at head;omega)
    have outHigher : Odd31LateRows.higherBand n=false := by
      unfold Odd31LateRows.higherBand
      exact decide_eq_false (by change n≤130 at head;omega)
    have outPaid : Odd31LateRows.paidBand n=false := by
      unfold Odd31LateRows.paidBand
      exact decide_eq_false (by change n≤130 at head;omega)
    have outNarrow : Odd31LateRows.narrowBand n=false := by
      unfold Odd31LateRows.narrowBand
      exact decide_eq_false (by change n≤130 at head;omega)
    have wide : Odd31LateRows.links K.vertices.length=26 := by
      change Odd31LateRows.links n=26
      simp [Odd31LateRows.links,outNarrow,outPeak,outHigher,outPaid]
    rw [wide] at few
    exact Odd31HeadClosure.connected (by decide : 31≤31) (by decide : 31≤31)
      colour sym c absence K later head D few
  exact Odd31LateConnectivity.connected_core (by decide : 31≤31) (by decide : 31≤31)
    colour sym c absence K (by omega) D few

theorem ramsey (lateDeparture : LateDeparture) : RamseyProperty 63 249 :=
  Odd63TwoCuts.ramsey (departure lateDeparture)

#check @ramsey
#print axioms ramsey
end Erdos556External.TeamC63Assembly
