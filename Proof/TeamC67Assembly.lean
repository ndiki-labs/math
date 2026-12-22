module
import all Odd33FirstDeparture
import all Odd67TwoCuts
import all Odd33HeadClosure
import all Odd33LateConnectivity

namespace Erdos556External.TeamC67Assembly
open Erdos556 RamseyC9 SimpleGraph
set_option autoImplicit false
set_option maxRecDepth 32768

def LateDeparture : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 265) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 67 colour →
    ∀ (vertices : List (Fin 265)), vertices.Nodup → 133≤vertices.length → ∀ (δ : Nat),
      (if Odd33LateRows.peakBand vertices.length then 51
        else if Odd33LateRows.paidBand vertices.length then 49 else 42)≤δ →
      vertices.length+(if Odd33LateRows.peakBand vertices.length then 22
        else if Odd33LateRows.paidBand vertices.length then 21 else 14)≤4*δ →
      (∀ v∈vertices,δ≤(colourGraph colour sym c).degreeIn vertices v) →
      (∀ D : Set {v : Fin 265 // v∈vertices},D.ncard<Odd33LateRows.links vertices.length →
        (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
          {v | v∈vertices}).induce Dᶜ).Connected) →
      Odd62ActualLayerStop.InitialData (m:=33) colour c

theorem departure (lateDeparture : LateDeparture) : Odd67TwoCuts.Departure := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd33Ramp.recruit (by decide : 33≤33) colour sym c absence
    (Odd33Ramp.terminal.trans_le dense)
  by_cases first : K.vertices.length=132
  · have enough := K.above
    rw [show K.vertices.length=4*33 from first,Odd33Ramp.first] at enough
    exact Odd33FirstDeparture.from_first_order (by decide : 33≤33) (by decide : 33≤33)
      colour sym c absence K.vertices K.distinct first (by omega)
  have low := K.lower
  have top := K.upper
  have later : 133≤K.vertices.length := by omega
  have bounds := Odd33Numbers.stock ⟨K.vertices.length,by omega⟩ later
  apply lateDeparture colour sym c absence K.vertices K.distinct later _ bounds.1 bounds.2 (K.minimum later)
  intro D few
  by_cases head : K.vertices.length≤138
  · have outPaid : ¬((168≤K.vertices.length ∧ K.vertices.length≤170) ∨
        (175≤K.vertices.length ∧ K.vertices.length≤182)) := by omega
    have outPeak : ¬(171≤K.vertices.length ∧ K.vertices.length≤174) := by omega
    have wide : Odd33LateRows.links K.vertices.length=26 := by
      simp [Odd33LateRows.links,Odd33LateRows.paidBand,Odd33LateRows.peakBand,outPaid,outPeak]
    rw [wide] at few
    exact Odd33HeadClosure.connected (by decide : 33≤33) (by decide : 33≤33)
      colour sym c absence K later head D few
  exact Odd33LateConnectivity.connected_core (by decide : 33≤33) (by decide : 33≤33)
    colour sym c absence K (by omega) D few

theorem ramsey (lateDeparture : LateDeparture) : RamseyProperty 67 265 :=
  Odd67TwoCuts.ramsey (departure lateDeparture)

#check @ramsey
#print axioms ramsey
end Erdos556External.TeamC67Assembly
