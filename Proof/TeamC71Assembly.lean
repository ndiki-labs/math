module
import all Odd35FirstDeparture
import all Odd35LateDepartureMixed
import all Odd71TwoCuts
import all Odd35HeadClosure
import all Odd35LateConnectivity
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC71Assembly

open Erdos556 RamseyC9 Erdos556.OddWindows PathExtension TwoPathExtension Even47Bicycle
set_option autoImplicit false
set_option maxRecDepth 32768

theorem departure (steps : Odd35CycleMixed.Advances) : Odd71TwoCuts.Departure := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd35Ramp.recruit (by decide : 35≤35) colour sym c absence
    (Odd35Ramp.terminal.trans_le dense)
  by_cases first : K.vertices.length=140
  · have enough := K.above
    rw [show K.vertices.length=4*35 from first,Odd35Ramp.first] at enough
    exact Odd35FirstDeparture.from_first_order (by decide : 35≤35) (by decide : 35≤35)
      colour sym c absence K.vertices K.distinct first (by omega)
  have low := K.lower
  have top := K.upper
  have later : 141≤K.vertices.length := by omega
  let mode : Odd35CycleMixed.Mode :=
    if Odd35LateRows.peakBand K.vertices.length then .peak
    else if Odd35LateRows.paidBand K.vertices.length then .paid else .wide
  have bounds := Odd35Numbers.stock ⟨K.vertices.length,by omega⟩ later
  have both : Odd35CycleMixed.stockFloor mode≤Odd35Ramp.minimumDegree 35 K.vertices.length ∧
      K.vertices.length+Odd35CycleMixed.margin mode≤4*Odd35Ramp.minimumDegree 35 K.vertices.length := by
    unfold mode
    dsimp only at bounds
    by_cases peak : Odd35LateRows.peakBand K.vertices.length <;>
      by_cases paid : Odd35LateRows.paidBand K.vertices.length <;>
      simpa [peak,paid,Odd35CycleMixed.stockFloor,Odd35CycleMixed.margin] using bounds
  apply Odd35LateDepartureMixed.from_family mode steps (by decide : 35≤35) (by decide : 35≤35)
    colour sym c absence K.vertices K.distinct later both.1 both.2 (K.minimum later)
  intro D few
  have linkEq : Odd35CycleMixed.links mode=Odd35LateRows.links K.vertices.length := by
    unfold mode Odd35LateRows.links
    by_cases peak : Odd35LateRows.peakBand K.vertices.length <;>
      by_cases paid : Odd35LateRows.paidBand K.vertices.length <;>
      simp [peak,paid,Odd35CycleMixed.links]
  rw [linkEq] at few
  by_cases head : K.vertices.length≤146
  · have outPaid : ¬(181≤K.vertices.length ∧ K.vertices.length≤190) := by omega
    have outPeak : ¬(184≤K.vertices.length ∧ K.vertices.length≤186) := by omega
    have wide : Odd35LateRows.links K.vertices.length=26 := by
      simp [Odd35LateRows.links,Odd35LateRows.paidBand,Odd35LateRows.peakBand,outPaid,outPeak]
    rw [wide] at few
    exact Odd35HeadClosure.connected (by decide : 35≤35) (by decide : 35≤35)
      colour sym c absence K later head D few
  exact Odd35LateConnectivity.connected_core (by decide : 35≤35) (by decide : 35≤35)
    colour sym c absence K (by omega) D few

theorem ramsey (steps : Odd35CycleMixed.Advances) : RamseyProperty 71 281 :=
  Odd71TwoCuts.ramsey (departure steps)

#check @ramsey
#print axioms ramsey
end Erdos556External.TeamC71Assembly
