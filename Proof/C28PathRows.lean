module
import all C28PathRows56
import all C28PathRows64
import all C28PathRows72
import all C28PathRows80
import all C28PathRows88
import all C28PathRows96
import all C28PathRows104

namespace Erdos556External.C28PathBook
set_option autoImplicit false
theorem paths (s : Fin 110) (lower : 56≤s.val) : Ready s.val := by
  have limit := s.isLt
  by_cases left56 : s.val<64
  · exact block56 s.val (by omega) left56
  by_cases left64 : s.val<72
  · exact block64 s.val (by omega) left64
  by_cases left72 : s.val<80
  · exact block72 s.val (by omega) left72
  by_cases left80 : s.val<88
  · exact block80 s.val (by omega) left80
  by_cases left88 : s.val<96
  · exact block88 s.val (by omega) left88
  by_cases left96 : s.val<104
  · exact block96 s.val (by omega) left96
  exact block104 s.val (by omega) limit
end Erdos556External.C28PathBook
