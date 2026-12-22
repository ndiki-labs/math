module
import all C26Long7Join0
import all C26Long7Join1
import all C26Long7Join2
import all C26Long7Join3
import all C26Long7Join4
import all C26Long7Join5
import all C26Long7Join6
import all C26Long7Join7
import all C26Long7Join8
import all C26Long7Join9
import all C26Long7Join10

namespace Erdos556External.TeamC26Long7
open C28LongRuleData C26LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000
theorem coverage : Target.{u} 7 10141282173668590862233499860994 10141436919715339448345687752958 :=
  (split (by decide) (0,4) (split (by decide) (1,5) (split (by decide) (2,6) (split (by decide) (3,7) (split (by decide) (0,3) (split (by decide) (1,4) (split (by decide) (2,5) piece0 piece1) piece2) (split (by decide) (2,4) (split (by decide) (4,6) (split (by decide) (1,7) piece3 piece4) piece5) piece6)) piece7) piece8) piece9) piece10)

#print axioms coverage
end Erdos556External.TeamC26Long7
