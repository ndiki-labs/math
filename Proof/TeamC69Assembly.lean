module
import all Odd34FirstDeparture
import all Odd34LateDepartureMixed
import all Odd69TwoCuts
import all Odd34HeadClosure
import all Odd34LateConnectivity
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC69Assembly

open Erdos556 RamseyC9 Erdos556.OddWindows PathExtension TwoPathExtension Even47Bicycle
set_option autoImplicit false
set_option maxRecDepth 32768

theorem departure (steps : Odd34CycleMixed.Advances) : Odd69TwoCuts.Departure := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd34Ramp.recruit (by decide : 34≤34) colour sym c absence
    (Odd34Ramp.terminal.trans_le dense)
  by_cases first : K.vertices.length=136
  · have enough := K.above
    rw [show K.vertices.length=4*34 from first,Odd34Ramp.first] at enough
    exact Odd34FirstDeparture.from_first_order (by decide : 34≤34) (by decide : 34≤34)
      colour sym c absence K.vertices K.distinct first (by omega)
  have low := K.lower
  have top := K.upper
  have later : 137≤K.vertices.length := by omega
  let mode : Odd34CycleMixed.Mode :=
    if Odd34LateRows.peakBand K.vertices.length then .peak
    else if Odd34LateRows.paidBand K.vertices.length then .paid else .wide
  have bounds := Odd34Numbers.stock ⟨K.vertices.length,by omega⟩ later
  have both : Odd34CycleMixed.stockFloor mode≤Odd34Ramp.minimumDegree 34 K.vertices.length ∧
      K.vertices.length+Odd34CycleMixed.margin mode≤4*Odd34Ramp.minimumDegree 34 K.vertices.length := by
    unfold mode
    dsimp only at bounds
    by_cases peak : Odd34LateRows.peakBand K.vertices.length <;>
      by_cases paid : Odd34LateRows.paidBand K.vertices.length <;>
      simpa [peak,paid,Odd34CycleMixed.stockFloor,Odd34CycleMixed.margin] using bounds
  apply Odd34LateDepartureMixed.from_family mode steps (by decide : 34≤34) (by decide : 34≤34)
    colour sym c absence K.vertices K.distinct later both.1 both.2 (K.minimum later)
  intro D few
  have linkEq : Odd34CycleMixed.links mode=Odd34LateRows.links K.vertices.length := by
    unfold mode Odd34LateRows.links
    by_cases peak : Odd34LateRows.peakBand K.vertices.length <;>
      by_cases paid : Odd34LateRows.paidBand K.vertices.length <;>
      simp [peak,paid,Odd34CycleMixed.links]
  rw [linkEq] at few
  by_cases head : K.vertices.length≤142
  · have outPaid : ¬((175≤K.vertices.length ∧ K.vertices.length≤177) ∨ (180≤K.vertices.length ∧ K.vertices.length≤187)) := by omega
    have outPeak : ¬(178≤K.vertices.length ∧ K.vertices.length≤179) := by omega
    have wide : Odd34LateRows.links K.vertices.length=26 := by
      simp [Odd34LateRows.links,Odd34LateRows.paidBand,Odd34LateRows.peakBand,outPaid,outPeak]
    rw [wide] at few
    exact Odd34HeadClosure.connected (by decide : 34≤34) (by decide : 34≤34)
      colour sym c absence K later head D few
  exact Odd34LateConnectivity.connected_core (by decide : 34≤34) (by decide : 34≤34)
    colour sym c absence K (by omega) D few

theorem ramsey (steps : Odd34CycleMixed.Advances) : RamseyProperty 69 273 :=
  Odd69TwoCuts.ramsey (departure steps)

#check @ramsey
#print axioms ramsey
end Erdos556External.TeamC69Assembly
