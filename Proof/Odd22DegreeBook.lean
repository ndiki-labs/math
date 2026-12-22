module
import all Odd22LateRows

namespace Erdos556External.Odd22DegreeBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem stock (s : Fin 178) (later : 89≤s.val) :
    30≤Odd22Ramp.minimumDegree 22 s.val ∧ s.val+8≤4*Odd22Ramp.minimumDegree 22 s.val := by
  have checked : ∀ j : Fin 178,89≤j.val →
      30≤Odd22Ramp.minimumDegree 22 j.val ∧ j.val+8≤4*Odd22Ramp.minimumDegree 22 j.val := by
    decide +kernel
  exact checked s later

theorem short_budget (s : Fin 178) (later : 89≤s.val) :
    18≤Odd22LateRows.links s.val ∨ s.val+24≤4*Odd22Ramp.minimumDegree 22 s.val := by
  have check : ∀ j : Fin 178, 89≤j.val →
      18≤Odd22LateRows.links j.val ∨ j.val+24≤4*Odd22Ramp.minimumDegree 22 j.val := by
    decide +kernel
  exact check s later

#print axioms short_budget
#print axioms stock
end Erdos556External.Odd22DegreeBook
