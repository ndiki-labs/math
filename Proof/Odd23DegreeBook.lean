module
import all Odd23LateRows

namespace Erdos556External.Odd23DegreeBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem stock (s : Fin 186) (later : 93≤s.val) :
    31≤Odd23Ramp.minimumDegree 23 s.val ∧ s.val+9≤4*Odd23Ramp.minimumDegree 23 s.val := by
  have checked : ∀ j : Fin 186,93≤j.val →
      31≤Odd23Ramp.minimumDegree 23 j.val ∧ j.val+9≤4*Odd23Ramp.minimumDegree 23 j.val := by
    decide +kernel
  exact checked s later

theorem short_budget (s : Fin 186) (later : 93≤s.val) :
    18≤Odd23LateRows.links s.val ∨ s.val+24≤4*Odd23Ramp.minimumDegree 23 s.val := by
  have check : ∀ j : Fin 186, 93≤j.val →
      18≤Odd23LateRows.links j.val ∨ j.val+24≤4*Odd23Ramp.minimumDegree 23 j.val := by
    decide +kernel
  exact check s later

#print axioms short_budget
#print axioms stock
end Erdos556External.Odd23DegreeBook
