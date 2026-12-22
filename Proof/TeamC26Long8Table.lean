module
import all C26Long8Join0
import all C26Long8Join1
import all C26Long8Join2
import all C26Long8Join3
import all C26Long8Join4
import all C26Long8Join5

namespace Erdos556External.TeamC26Long8
open C28LongRuleData C26LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

private theorem qRoof : 8≤9 := by decide
theorem coverage : Target.{u} 8 1329238137067089541494669293780205570 1329258419940928972173565985155711486 :=
  (split (present:=1329238137067089541494669293780205570) (possible:=1329258419940928972173565985155711486) qRoof (0,4) (split (present:=1329238137067089541494669293780205570) (possible:=1329258419940928972173565985155711470) qRoof (1,5) (split (present:=1329238137067089541494669293780205570) (possible:=1329258419940928972173565985153614318) qRoof (2,6) (split (present:=1329238137067089541494669293780205570) (possible:=1329258419940928972173565710275707374) qRoof (3,7) (split (present:=1329238137067089541494669293780205570) (possible:=1329258419940928972137536913256743406) qRoof (4,8) piece0 piece1) piece2) piece3) piece4) piece5)

#print axioms coverage
end Erdos556External.TeamC26Long8
