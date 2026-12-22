module
import all OddFlexibleFirstDeparture
import all Odd47LayerProfiles
import all Odd47LateDeparture
import all Odd47HeadClosure
import all Odd47LateConnectivity
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC95

open Erdos556 RamseyC9
set_option autoImplicit false
set_option maxRecDepth 32768

private theorem stock :
    ∀ s : Fin 378, 189≤s.val →
      57≤Odd47Ramp.minimumDegree 47 s.val ∧ s.val+24≤4*Odd47Ramp.minimumDegree 47 s.val := by
  decide +kernel

theorem departure : OddFlexibleTwoCuts.Departure 47 := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd47Ramp.recruit (by decide : 47≤47) colour sym c absence
    ((Odd47Ramp.terminal (by decide : 47≤47) (by decide : 47≤47)).trans_le dense)
  by_cases first : K.vertices.length=4*47
  · have enough := K.above
    rw [first,Odd47Ramp.first] at enough
    exact OddFlexibleFirstDeparture.from_first_order (by decide) (by decide)
      colour sym c absence K.vertices K.distinct first (by omega)
  have low := K.lower
  have top := K.upper
  have later : 4*47+1≤K.vertices.length := by omega
  have both := stock ⟨K.vertices.length,by omega⟩ later
  apply Odd47LateDeparture.from_family (by decide) (by decide) colour sym c absence
    K.vertices K.distinct later both.1 both.2 (K.minimum later)
  intro D few
  by_cases head : K.vertices.length≤4*47+8
  · exact Odd47HeadClosure.connected (by decide) (by decide) colour sym c absence K later head D (by
      change D.ncard<28 at few
      omega)
  exact Odd47LateConnectivity.connected_core (by decide) (by decide) colour sym c K (by omega) D few

theorem ramsey : RamseyProperty 95 377 := Odd47LayerProfiles.ramsey95_from_departure departure
theorem annexA : AnnexA 95 377 := (annexA_iff_ramseyProperty (by decide)).mpr ramsey
theorem least_order : ∃ r, IsCycleRamseyNumber 95 r ∧ r≤377 := leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC95
