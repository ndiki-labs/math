module
import all OddFlexibleFirstDeparture
import all Odd40LateDeparture20
import all Odd40To41LayerProfiles
import all Odd40HeadClosure
import all Odd40PathThirteen
import all Odd40LateConnectivity
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC81

open Erdos556 RamseyC9
set_option autoImplicit false
set_option maxRecDepth 32768

private theorem stock :
    ∀ s : Fin 322, 161≤s.val →
    49≤Odd40Ramp.minimumDegree 40 s.val ∧ s.val+20≤4*Odd40Ramp.minimumDegree 40 s.val := by
  decide +kernel

private theorem shortOrdinary : Odd40Cycle20.ShortOrdinary 40 := by
  intro V instanceV p δ G stock density ambient minimum connected P first last
  exact Odd40PathThirteen.extend G (by decide : 40≤40) (Or.inl (rfl : 3=3))
    (by omega) density ambient minimum (by simpa only [Nat.reduceMul,Nat.reduceAdd] using connected) P first last

theorem departure : OddFlexibleTwoCuts.Departure 40 := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd40Ramp.recruit (by decide : 40≤40) colour sym c absence
    (Odd40Ramp.terminal.trans_le dense)
  by_cases first : K.vertices.length=160
  · have enough := K.above
    rw [show K.vertices.length=4*40 from first,Odd40Ramp.first] at enough
    exact OddFlexibleFirstDeparture.from_first_order (by decide : 37≤40) (by decide : 40≤61)
      colour sym c absence K.vertices K.distinct first (by omega)
  have low := K.lower
  have top := K.upper
  have later : 161≤K.vertices.length := by omega
  have both := stock ⟨K.vertices.length,by omega⟩ later
  apply Odd40LateDeparture20.from_family shortOrdinary (by decide : 40≤40) (by decide : 40≤42)
    colour sym c absence K.vertices K.distinct later both.1 both.2 (K.minimum later)
  intro D few
  have small : D.ncard<26 := few
  by_cases head : K.vertices.length≤168
  · exact Odd40HeadClosure.connected (by decide : 40≤40) (by decide : 40≤40)
      colour sym c absence K later head D small
  exact Odd40LateConnectivity.connected_core (by decide : 40≤40) (by decide : 40≤40)
    colour sym c absence K (by omega) D small

theorem ramsey : RamseyProperty 81 321 :=
  Odd40To41LayerProfiles.ramsey81_from_departure departure

theorem annexA : AnnexA 81 321 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r, IsCycleRamseyNumber 81 r ∧ r≤321 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC81
