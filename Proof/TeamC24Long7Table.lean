module
import all C24Long7Join0
import all C24Long7Join1
import all C24Long7Join2
import all C24Long7Join3
import all C24Long7Join4
import all C24Long7Join5

namespace Erdos556External.TeamC24Long7
open C28LongRuleData C24LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

private theorem qRoof : 7≤9 := by decide
theorem coverage : Target.{u} 7 20 4 10141282173668590862233499860994 10141436919715339448345687752958 :=
  (split (present:=10141282173668590862233499860994) (possible:=10141436919715339448345687752958) qRoof (0,4) (split (present:=10141282173668590862233499860994) (possible:=10141436919715339448345687752942) qRoof (1,5) (split (present:=10141282173668590862233499860994) (possible:=10141436919715339448345685655790) qRoof (2,6) (split (present:=10141282173668590862233499860994) (possible:=10141436919715339448070807748846) qRoof (3,7) (split (present:=10141282173668590862233499860994) (possible:=10141436919715303419273788784878) qRoof (0,3) piece0 piece1) piece2) piece3) piece4) piece5)

#print axioms coverage
end Erdos556External.TeamC24Long7
