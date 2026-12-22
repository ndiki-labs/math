module
import all C20PathRows40
import all C20PathRows48
import all C20PathRows56
import all C20PathRows64
import all C20PathRows72

namespace Erdos556External.C20PathBook
set_option autoImplicit false
theorem paths (s : Fin 78) (lower : 40≤s.val) : Ready s.val := by
  have limit := s.isLt
  by_cases left40 : s.val<48
  · exact block40 s.val (by omega) left40
  by_cases left48 : s.val<56
  · exact block48 s.val (by omega) left48
  by_cases left56 : s.val<64
  · exact block56 s.val (by omega) left56
  by_cases left64 : s.val<72
  · exact block64 s.val (by omega) left64
  exact block72 s.val (by omega) limit
end Erdos556External.C20PathBook
