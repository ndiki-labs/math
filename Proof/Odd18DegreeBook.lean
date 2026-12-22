module
import all Odd18LateRows

namespace Erdos556External.Odd18DegreeBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem stock (s : Fin 146) (later : 73≤s.val) :
    26≤Odd18Ramp.minimumDegree 18 s.val ∧ s.val+8≤4*Odd18Ramp.minimumDegree 18 s.val := by
  have checked : ∀ j : Fin 146,73≤j.val →
      26≤Odd18Ramp.minimumDegree 18 j.val ∧ j.val+8≤4*Odd18Ramp.minimumDegree 18 j.val := by
    decide +kernel
  exact checked s later

theorem short_budget (s : Fin 146) (later : 73≤s.val) :
    18≤Odd18LateRows.links s.val ∨ s.val+24≤4*Odd18Ramp.minimumDegree 18 s.val := by
  have check : ∀ j : Fin 146, 73≤j.val →
      18≤Odd18LateRows.links j.val ∨ j.val+24≤4*Odd18Ramp.minimumDegree 18 j.val := by
    decide +kernel
  exact check s later

#print axioms short_budget
#print axioms stock
end Erdos556External.Odd18DegreeBook
