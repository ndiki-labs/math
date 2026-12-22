module
import all Odd27LateRows

namespace Erdos556External.Odd27DegreeBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem stock (s : Fin 218) (later : 109≤s.val) :
    34≤Odd27Ramp.minimumDegree 27 s.val ∧ s.val+9≤4*Odd27Ramp.minimumDegree 27 s.val := by
  have checked : ∀ j : Fin 218,109≤j.val →
      34≤Odd27Ramp.minimumDegree 27 j.val ∧ j.val+9≤4*Odd27Ramp.minimumDegree 27 j.val := by
    decide +kernel
  exact checked s later

#print axioms stock
end Erdos556External.Odd27DegreeBook
