module
import all C41OrdinaryPathRows81
import all C41OrdinaryPathRows89
import all C41OrdinaryPathRows97
import all C41OrdinaryPathRows105
import all C41OrdinaryPathRows113
import all C41OrdinaryPathRows121
import all C41OrdinaryPathRows129
import all C41OrdinaryPathRows137
import all C41OrdinaryPathRows145
import all C41OrdinaryPathRows153
import all C41OrdinaryPathRows161

namespace Erdos556External.C41OrdinaryPathNumbers
set_option autoImplicit false

theorem ready (s : Fin 162) (lo : 81≤s.val) : Ready s.val := by
  have top := s.isLt
  by_cases cut89 : s.val<89
  · exact ready81 s.val (by omega) cut89
  by_cases cut97 : s.val<97
  · exact ready89 s.val (by omega) cut97
  by_cases cut105 : s.val<105
  · exact ready97 s.val (by omega) cut105
  by_cases cut113 : s.val<113
  · exact ready105 s.val (by omega) cut113
  by_cases cut121 : s.val<121
  · exact ready113 s.val (by omega) cut121
  by_cases cut129 : s.val<129
  · exact ready121 s.val (by omega) cut129
  by_cases cut137 : s.val<137
  · exact ready129 s.val (by omega) cut137
  by_cases cut145 : s.val<145
  · exact ready137 s.val (by omega) cut145
  by_cases cut153 : s.val<153
  · exact ready145 s.val (by omega) cut153
  by_cases cut161 : s.val<161
  · exact ready153 s.val (by omega) cut161
  exact ready161 s.val (by omega) top

#print axioms ready
end Erdos556External.C41OrdinaryPathNumbers
