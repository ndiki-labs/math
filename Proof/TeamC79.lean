module
import all OddFlexibleFirstDeparture
import all Odd39LateDepartureReady19
import all Odd39LayerProfiles
import all Odd39HeadClosure
import all Odd39LateConnectivity
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC79

open Erdos556 RamseyC9
set_option autoImplicit false
set_option maxRecDepth 32768

private theorem stock :
    ∀ s : Fin 314, 157≤s.val →
    48≤Odd39Ramp.minimumDegree 39 s.val ∧ s.val+19≤4*Odd39Ramp.minimumDegree 39 s.val := by
  decide +kernel

theorem departure (short : Odd39CloseDetour16.ShortDetours) :
    OddFlexibleTwoCuts.Departure 39 := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd39Ramp.recruit (by decide : 39≤39) colour sym c absence
    (Odd39Ramp.terminal.trans_le dense)
  by_cases first : K.vertices.length=156
  · have enough := K.above
    rw [show K.vertices.length=4*39 from first,Odd39Ramp.first] at enough
    exact OddFlexibleFirstDeparture.from_first_order (by decide : 37≤39) (by decide : 39≤61)
      colour sym c absence K.vertices K.distinct first (by omega)
  have low := K.lower
  have top := K.upper
  have later : 157≤K.vertices.length := by omega
  have both := stock ⟨K.vertices.length,by omega⟩ later
  apply Odd39LateDepartureReady19.from_family short (by decide : 39≤39) (by decide : 39≤39)
    colour sym c absence K.vertices K.distinct later both.1 both.2 (K.minimum later)
  intro D few
  have small : D.ncard<26 := few
  by_cases head : K.vertices.length≤162
  · exact Odd39HeadClosure.connected (by decide : 39≤39) (by decide : 39≤39)
      colour sym c absence K later head D small
  exact Odd39LateConnectivity.connected_core (by decide : 39≤39) (by decide : 39≤39)
    colour sym c absence K (by omega) D small

theorem ramsey (short : Odd39CloseDetour16.ShortDetours) : RamseyProperty 79 313 :=
  Odd39LayerProfiles.ramsey79_from_departure (departure short)

theorem annexA (short : Odd39CloseDetour16.ShortDetours) : AnnexA 79 313 :=
  (annexA_iff_ramseyProperty (by decide)).mpr (ramsey short)

theorem least_order (short : Odd39CloseDetour16.ShortDetours) :
    ∃ r, IsCycleRamseyNumber 79 r ∧ r≤313 :=
  leastCycleRamseyOrder (ramsey short)

#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC79
