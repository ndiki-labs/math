module
import all C28Long8Join0
import all C28Long8Join1
import all C28Long8Join2
import all C28Long8Join3
import all C28Long8Join4
import all C28Long8Join5

namespace Erdos556External.TeamC28Long8
open C28LongRuleData C28LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000
theorem coverage : Target.{u} 8 1329238137067089541494669293780205570 1329258419940928972173565985155711486 :=
  (split (by decide) (0,4) (split (by decide) (1,5) (split (by decide) (2,6) (split (by decide) (3,7) (split (by decide) (4,8) piece0 piece1) piece2) piece3) piece4) piece5)

#print axioms coverage
end Erdos556External.TeamC28Long8
