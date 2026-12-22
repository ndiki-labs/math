module
import all Odd19LateRows

namespace Erdos556External.Odd19DegreeBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem stock (s : Fin 154) (later : 77≤s.val) :
    26≤Odd19Ramp.minimumDegree 19 s.val ∧ s.val+8≤4*Odd19Ramp.minimumDegree 19 s.val := by
  have checked : ∀ j : Fin 154,77≤j.val →
      26≤Odd19Ramp.minimumDegree 19 j.val ∧ j.val+8≤4*Odd19Ramp.minimumDegree 19 j.val := by
    decide +kernel
  exact checked s later

theorem short_budget (s : Fin 154) (later : 77≤s.val) :
    18≤Odd19LateRows.links s.val ∨ s.val+24≤4*Odd19Ramp.minimumDegree 19 s.val := by
  have check : ∀ j : Fin 154, 77≤j.val →
      18≤Odd19LateRows.links j.val ∨ j.val+24≤4*Odd19Ramp.minimumDegree 19 j.val := by
    decide +kernel
  exact check s later

#print axioms short_budget
#print axioms stock
end Erdos556External.Odd19DegreeBook
