module
import all Odd25LateRows

namespace Erdos556External.Odd25DegreeBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem stock (s : Fin 202) (later : 101≤s.val) :
    33≤Odd25Ramp.minimumDegree 25 s.val ∧ s.val+9≤4*Odd25Ramp.minimumDegree 25 s.val := by
  have checked : ∀ j : Fin 202,101≤j.val →
      33≤Odd25Ramp.minimumDegree 25 j.val ∧ j.val+9≤4*Odd25Ramp.minimumDegree 25 j.val := by
    decide +kernel
  exact checked s later

#print axioms stock
end Erdos556External.Odd25DegreeBook
