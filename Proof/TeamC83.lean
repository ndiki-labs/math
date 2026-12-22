module
import all OddFlexibleFirstDeparture
import all Odd40LateDeparture20
import all Odd40To41LayerProfiles
import all Odd41HeadClosure
import all Odd40PathThirteen
import all Odd41LateConnectivity
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC83

open Erdos556 RamseyC9
set_option autoImplicit false
set_option maxRecDepth 32768

private theorem stock :
    ∀ s : Fin 330, 165≤s.val →
    50≤Odd41Ramp.minimumDegree 41 s.val ∧ s.val+21≤4*Odd41Ramp.minimumDegree 41 s.val := by
  decide +kernel

private theorem shortOrdinary : Odd40Cycle20.ShortOrdinary 41 := by
  intro V instanceV p δ G stock density ambient minimum connected P first last
  exact Odd40PathThirteen.extend G (by decide : 40≤41) (Or.inl (rfl : 3=3))
    (by omega) density ambient minimum (by simpa only [Nat.reduceMul,Nat.reduceAdd] using connected) P first last

theorem departure : OddFlexibleTwoCuts.Departure 41 := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd41Ramp.recruit (by decide : 41≤41) colour sym c absence
    (Odd41Ramp.terminal.trans_le dense)
  by_cases first : K.vertices.length=164
  · have enough := K.above
    rw [show K.vertices.length=4*41 from first,Odd41Ramp.first] at enough
    exact OddFlexibleFirstDeparture.from_first_order (by decide : 37≤41) (by decide : 41≤61)
      colour sym c absence K.vertices K.distinct first (by omega)
  have low := K.lower
  have top := K.upper
  have later : 165≤K.vertices.length := by omega
  have both := stock ⟨K.vertices.length,by omega⟩ later
  apply Odd40LateDeparture20.from_family shortOrdinary (by decide : 40≤41) (by decide : 41≤42)
    colour sym c absence K.vertices K.distinct later both.1 (Nat.le_trans (by omega : K.vertices.length+20≤K.vertices.length+21) both.2) (K.minimum later)
  intro D few
  have small : D.ncard<26 := few
  by_cases head : K.vertices.length≤172
  · exact Odd41HeadClosure.connected (by decide : 41≤41) (by decide : 41≤41)
      colour sym c absence K later head D small
  exact Odd41LateConnectivity.connected_core (by decide : 41≤41) (by decide : 41≤41)
    colour sym c absence K (by omega) D small

theorem ramsey : RamseyProperty 83 329 :=
  Odd40To41LayerProfiles.ramsey83_from_departure departure

theorem annexA : AnnexA 83 329 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r, IsCycleRamseyNumber 83 r ∧ r≤329 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC83
