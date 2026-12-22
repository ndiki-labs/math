module
import all C26Long7Cache1
import all C26Long7Cache2
import all C26Long7Cache3

namespace Erdos556External.TeamC26Long7
open C28LongRuleData C26LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

theorem piece7 : Target.{u} 7 10141282173668626891030518824962 10141436919715339448070807748846 :=
  (split (by decide) (2,4) (split (by decide) (3,5) (split (by decide) (3,6) (split (by decide) (2,5) (split (by decide) (4,6) value280 value281) (split (by decide) (0,6) value282 value283)) (split (by decide) (2,5) (split (by decide) (4,7) value284 value285) value286)) (split (by decide) (4,6) (split (by decide) (4,7) (split (by decide) (0,2) (split (by decide) (1,4) value287 value288) value289) value290) (split (by decide) (2,5) value291 value292))) (split (by decide) (3,6) (split (by decide) (3,5) (split (by decide) (4,6) (split (by decide) (0,3) value293 value294) value295) value296) value297))
end Erdos556External.TeamC26Long7
