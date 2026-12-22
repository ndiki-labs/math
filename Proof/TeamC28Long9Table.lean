module
import all C28Long9Join0
import all C28Long9Join1
import all C28Long9Join2
import all C28Long9Join3
import all C28Long9Join4
import all C28Long9Join5
import all C28Long9Join6
import all C28Long9Join7
import all C28Long9Join8

namespace Erdos556External.TeamC28Long9
open C28LongRuleData C28LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000
theorem coverage : Target.{u} 9 174225901101657560382789293674359104471042 174228559618497442240733640806329415894014 :=
  (split (by decide) (0,4) (split (by decide) (1,5) (split (by decide) (2,6) (split (by decide) (3,7) (split (by decide) (4,8) (split (by decide) (5,9) (split (by decide) (3,6) (split (by decide) (2,5) piece0 piece1) piece2) piece3) piece4) piece5) piece6) piece7) piece8)

#print axioms coverage
end Erdos556External.TeamC28Long9
