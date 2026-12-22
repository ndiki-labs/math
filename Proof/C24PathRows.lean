module
import all C24PathRows48
import all C24PathRows56
import all C24PathRows64
import all C24PathRows72
import all C24PathRows80
import all C24PathRows88

namespace Erdos556External.C24PathBook
set_option autoImplicit false
theorem paths (s : Fin 94) (lower : 48≤s.val) : Ready s.val := by
  have limit := s.isLt
  by_cases left48 : s.val<56
  · exact block48 s.val (by omega) left48
  by_cases left56 : s.val<64
  · exact block56 s.val (by omega) left56
  by_cases left64 : s.val<72
  · exact block64 s.val (by omega) left64
  by_cases left72 : s.val<80
  · exact block72 s.val (by omega) left72
  by_cases left80 : s.val<88
  · exact block80 s.val (by omega) left80
  exact block88 s.val (by omega) limit
end Erdos556External.C24PathBook
