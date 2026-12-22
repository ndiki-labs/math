module
import all C45OrdinaryPathRows89
import all C45OrdinaryPathRows97
import all C45OrdinaryPathRows105
import all C45OrdinaryPathRows113
import all C45OrdinaryPathRows121
import all C45OrdinaryPathRows129
import all C45OrdinaryPathRows137
import all C45OrdinaryPathRows145
import all C45OrdinaryPathRows153
import all C45OrdinaryPathRows161
import all C45OrdinaryPathRows169
import all C45OrdinaryPathRows177

namespace Erdos556External.C45OrdinaryPathNumbers
set_option autoImplicit false

theorem ready (s : Fin 178) (lo : 89≤s.val) : Ready s.val := by
  have top := s.isLt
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
  by_cases cut169 : s.val<169
  · exact ready161 s.val (by omega) cut169
  by_cases cut177 : s.val<177
  · exact ready169 s.val (by omega) cut177
  exact ready177 s.val (by omega) top

#print axioms ready
end Erdos556External.C45OrdinaryPathNumbers
