module
import all Odd24LateRows

namespace Erdos556External.Odd24DegreeBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem stock (s : Fin 194) (later : 97≤s.val) :
    32≤Odd24Ramp.minimumDegree 24 s.val ∧ s.val+9≤4*Odd24Ramp.minimumDegree 24 s.val := by
  have checked : ∀ j : Fin 194,97≤j.val →
      32≤Odd24Ramp.minimumDegree 24 j.val ∧ j.val+9≤4*Odd24Ramp.minimumDegree 24 j.val := by
    decide +kernel
  exact checked s later

#print axioms stock
end Erdos556External.Odd24DegreeBook
