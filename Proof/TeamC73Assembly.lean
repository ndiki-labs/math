module
import all Odd36FirstDeparture
import all Odd36LateDepartureMixed
import all Odd73TwoCuts
import all Odd36HeadClosure
import all Odd36LateConnectivity
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC73Assembly

open Erdos556 RamseyC9 Erdos556.OddWindows PathExtension TwoPathExtension Even47Bicycle
set_option autoImplicit false
set_option maxRecDepth 32768

theorem departure (steps : Odd36CycleMixed.Advances) : Odd73TwoCuts.Departure := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd36Ramp.recruit (by decide : 36≤36) colour sym c absence
    (Odd36Ramp.terminal.trans_le dense)
  by_cases first : K.vertices.length=144
  · have enough := K.above
    rw [show K.vertices.length=4*36 from first,Odd36Ramp.first] at enough
    exact Odd36FirstDeparture.from_first_order (by decide : 36≤36) (by decide : 36≤36)
      colour sym c absence K.vertices K.distinct first (by omega)
  have low := K.lower
  have top := K.upper
  have later : 145≤K.vertices.length := by omega
  let paid := Odd36LateRows.paidBand K.vertices.length
  have both := Odd36Numbers.stock ⟨K.vertices.length,by omega⟩ later
  change (if paid then 53 else 45)≤Odd36Ramp.minimumDegree 36 K.vertices.length ∧
    K.vertices.length+(if paid then 23 else 17)≤4*Odd36Ramp.minimumDegree 36 K.vertices.length at both
  apply Odd36LateDepartureMixed.from_family paid steps (by decide : 36≤36) (by decide : 36≤36)
    colour sym c absence K.vertices K.distinct later both.1 both.2 (K.minimum later)
  intro D few
  change D.ncard<Odd36LateRows.links K.vertices.length at few
  by_cases head : K.vertices.length≤150
  · have outside : ¬(188≤K.vertices.length ∧ K.vertices.length≤191) := by omega
    have wide : Odd36LateRows.links K.vertices.length=26 := by
      simp [Odd36LateRows.links,Odd36LateRows.paidBand,outside]
    rw [wide] at few
    exact Odd36HeadClosure.connected (by decide : 36≤36) (by decide : 36≤36)
      colour sym c absence K later head D few
  exact Odd36LateConnectivity.connected_core (by decide : 36≤36) (by decide : 36≤36)
    colour sym c absence K (by omega) D few

theorem ramsey (steps : Odd36CycleMixed.Advances) : RamseyProperty 73 289 :=
  Odd73TwoCuts.ramsey (departure steps)

#check @ramsey
#print axioms ramsey
end Erdos556External.TeamC73Assembly
