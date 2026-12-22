module
import all OddFlexibleFirstDeparture
import all Odd42LateDeparture20
import all Odd42LayerProfiles
import all Odd42HeadClosure
import all Odd42PathThirteen
import all Odd42LateConnectivity
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC85

open Erdos556 RamseyC9
set_option autoImplicit false
set_option maxRecDepth 32768

private theorem stock :
    ∀ s : Fin 338, 169≤s.val →
    51≤Odd42Ramp.minimumDegree 42 s.val ∧ s.val+20≤4*Odd42Ramp.minimumDegree 42 s.val := by
  decide +kernel

private theorem shortOrdinary : Odd42Cycle20.ShortOrdinary 42 := by
  intro V instanceV p δ G stock density ambient minimum connected P first last
  exact Odd42PathThirteen.extend G (by decide : 42≤42) (Or.inl (rfl : 3=3))
    (by omega) density ambient minimum (by simpa only [Nat.reduceMul,Nat.reduceAdd] using connected) P first last

theorem departure : OddFlexibleTwoCuts.Departure 42 := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd42Ramp.recruit (by decide : 42≤42) colour sym c absence
    (Odd42Ramp.terminal.trans_le dense)
  by_cases first : K.vertices.length=168
  · have enough := K.above
    rw [show K.vertices.length=4*42 from first,Odd42Ramp.first] at enough
    exact OddFlexibleFirstDeparture.from_first_order (by decide : 37≤42) (by decide : 42≤61)
      colour sym c absence K.vertices K.distinct first (by omega)
  have low := K.lower
  have top := K.upper
  have later : 169≤K.vertices.length := by omega
  have both := stock ⟨K.vertices.length,by omega⟩ later
  apply Odd42LateDeparture20.from_family shortOrdinary (by decide : 42≤42) (by decide : 42≤42)
    colour sym c absence K.vertices K.distinct later both.1 both.2 (K.minimum later)
  intro D few
  have small : D.ncard<26 := few
  by_cases head : K.vertices.length≤176
  · exact Odd42HeadClosure.connected (by decide : 42≤42) (by decide : 42≤42)
      colour sym c absence K later head D small
  exact Odd42LateConnectivity.connected_core (by decide : 42≤42) (by decide : 42≤42)
    colour sym c K (by omega) D small

theorem ramsey : RamseyProperty 85 337 :=
  Odd42LayerProfiles.ramsey85_from_departure departure

theorem annexA : AnnexA 85 337 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r, IsCycleRamseyNumber 85 r ∧ r≤337 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC85
