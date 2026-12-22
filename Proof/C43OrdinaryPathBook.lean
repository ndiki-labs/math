module
import all C43OrdinaryPathRows85
import all C43OrdinaryPathRows93
import all C43OrdinaryPathRows101
import all C43OrdinaryPathRows109
import all C43OrdinaryPathRows117
import all C43OrdinaryPathRows125
import all C43OrdinaryPathRows133
import all C43OrdinaryPathRows141
import all C43OrdinaryPathRows149
import all C43OrdinaryPathRows157
import all C43OrdinaryPathRows165

namespace Erdos556External.C43OrdinaryPathNumbers
set_option autoImplicit false

theorem ready (s : Fin 170) (lo : 85≤s.val) : Ready s.val := by
  have top := s.isLt
  by_cases cut93 : s.val<93
  · exact ready85 s.val (by omega) cut93
  by_cases cut101 : s.val<101
  · exact ready93 s.val (by omega) cut101
  by_cases cut109 : s.val<109
  · exact ready101 s.val (by omega) cut109
  by_cases cut117 : s.val<117
  · exact ready109 s.val (by omega) cut117
  by_cases cut125 : s.val<125
  · exact ready117 s.val (by omega) cut125
  by_cases cut133 : s.val<133
  · exact ready125 s.val (by omega) cut133
  by_cases cut141 : s.val<141
  · exact ready133 s.val (by omega) cut141
  by_cases cut149 : s.val<149
  · exact ready141 s.val (by omega) cut149
  by_cases cut157 : s.val<157
  · exact ready149 s.val (by omega) cut157
  by_cases cut165 : s.val<165
  · exact ready157 s.val (by omega) cut165
  exact ready165 s.val (by omega) top

#print axioms ready
end Erdos556External.C43OrdinaryPathNumbers
