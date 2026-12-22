module
import all Odd20LateRows

namespace Erdos556External.Odd20DegreeBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem stock (s : Fin 162) (later : 81≤s.val) :
    27≤Odd20Ramp.minimumDegree 20 s.val ∧ s.val+8≤4*Odd20Ramp.minimumDegree 20 s.val := by
  have checked : ∀ j : Fin 162,81≤j.val →
      27≤Odd20Ramp.minimumDegree 20 j.val ∧ j.val+8≤4*Odd20Ramp.minimumDegree 20 j.val := by
    decide +kernel
  exact checked s later

theorem short_budget (s : Fin 162) (later : 81≤s.val) :
    18≤Odd20LateRows.links s.val ∨ s.val+24≤4*Odd20Ramp.minimumDegree 20 s.val := by
  have check : ∀ j : Fin 162, 81≤j.val →
      18≤Odd20LateRows.links j.val ∨ j.val+24≤4*Odd20Ramp.minimumDegree 20 j.val := by
    decide +kernel
  exact check s later

#print axioms short_budget
#print axioms stock
end Erdos556External.Odd20DegreeBook
