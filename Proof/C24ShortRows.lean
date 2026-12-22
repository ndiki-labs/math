module
import all C24ShortRows48
import all C24ShortRows56
import all C24ShortRows64
import all C24ShortRows72
import all C24ShortRows80
import all C24ShortRows88

namespace Erdos556External.C24ShortBook
set_option autoImplicit false
theorem ready (s : Fin 94) (lower : 48≤s.val) : Ready s.val := by
  have limit := s.isLt
  by_cases left48 : s.val<56
  · exact rows48 s.val (by omega) left48
  by_cases left56 : s.val<64
  · exact rows56 s.val (by omega) left56
  by_cases left64 : s.val<72
  · exact rows64 s.val (by omega) left64
  by_cases left72 : s.val<80
  · exact rows72 s.val (by omega) left72
  by_cases left80 : s.val<88
  · exact rows80 s.val (by omega) left80
  exact rows88 s.val (by omega) limit
#print axioms ready
end Erdos556External.C24ShortBook
