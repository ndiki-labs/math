module
import all Odd26LateRows

namespace Erdos556External.Odd26DegreeBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem stock (s : Fin 210) (later : 105≤s.val) :
    33≤Odd26Ramp.minimumDegree 26 s.val ∧ s.val+9≤4*Odd26Ramp.minimumDegree 26 s.val := by
  have checked : ∀ j : Fin 210,105≤j.val →
      33≤Odd26Ramp.minimumDegree 26 j.val ∧ j.val+9≤4*Odd26Ramp.minimumDegree 26 j.val := by
    decide +kernel
  exact checked s later

#print axioms stock
end Erdos556External.Odd26DegreeBook
