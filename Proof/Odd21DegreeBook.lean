module
import all Odd21LateRows

namespace Erdos556External.Odd21DegreeBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem stock (s : Fin 170) (later : 85≤s.val) :
    29≤Odd21Ramp.minimumDegree 21 s.val ∧ s.val+8≤4*Odd21Ramp.minimumDegree 21 s.val := by
  have checked : ∀ j : Fin 170,85≤j.val →
      29≤Odd21Ramp.minimumDegree 21 j.val ∧ j.val+8≤4*Odd21Ramp.minimumDegree 21 j.val := by
    decide +kernel
  exact checked s later

theorem short_budget (s : Fin 170) (later : 85≤s.val) :
    18≤Odd21LateRows.links s.val ∨ s.val+24≤4*Odd21Ramp.minimumDegree 21 s.val := by
  have check : ∀ j : Fin 170, 85≤j.val →
      18≤Odd21LateRows.links j.val ∨ j.val+24≤4*Odd21Ramp.minimumDegree 21 j.val := by
    decide +kernel
  exact check s later

#print axioms short_budget
#print axioms stock
end Erdos556External.Odd21DegreeBook
