module
import all OddFlexibleFirstDeparture
import all OddFlexibleProfiles45To46
import all Odd45LateDeparture22
import all Odd45HeadClosure
import all Odd45LateConnectivity
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC91

open Erdos556 RamseyC9
set_option autoImplicit false
set_option maxRecDepth 32768

private theorem stock :
    ∀ s : Fin 362, 181≤s.val →
      55≤Odd45Ramp.minimumDegree 45 s.val ∧ s.val+22≤4*Odd45Ramp.minimumDegree 45 s.val := by
  decide +kernel

theorem departure : OddFlexibleTwoCuts.Departure 45 := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd45Ramp.recruit (by decide : 45≤45) colour sym c absence
    ((Odd45Ramp.terminal (by decide : 45≤45) (by decide : 45≤45)).trans_le dense)
  by_cases first : K.vertices.length=4*45
  · have enough := K.above
    rw [first,Odd45Ramp.first] at enough
    exact OddFlexibleFirstDeparture.from_first_order (by decide) (by decide)
      colour sym c absence K.vertices K.distinct first (by omega)
  have low := K.lower
  have top := K.upper
  have later : 4*45+1≤K.vertices.length := by omega
  have both := stock ⟨K.vertices.length,by omega⟩ later
  apply Odd45LateDeparture22.from_family (by decide) (by decide) colour sym c absence
    K.vertices K.distinct later both.1 both.2 (K.minimum later)
  intro D few
  by_cases head : K.vertices.length≤4*45+8
  · exact Odd45HeadClosure.connected (by decide) (by decide) colour sym c absence K later head D (by
      change D.ncard<27 at few
      omega)
  exact Odd45LateConnectivity.connected_core (by decide) (by decide) colour sym c K (by omega) D few

theorem ramsey : RamseyProperty 91 361 := OddFlexibleProfiles45To46.ramsey91_from_departure departure
theorem annexA : AnnexA 91 361 := (annexA_iff_ramseyProperty (by decide)).mpr ramsey
theorem least_order : ∃ r, IsCycleRamseyNumber 91 r ∧ r≤361 := leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC91
