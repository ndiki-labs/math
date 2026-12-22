module
import all C28ShortRows56
import all C28ShortRows64
import all C28ShortRows72
import all C28ShortRows80
import all C28ShortRows88
import all C28ShortRows96
import all C28ShortRows104

namespace Erdos556External.C28ShortBook
set_option autoImplicit false
theorem ready (s : Fin 110) (lower : 56≤s.val) : Ready s.val := by
  have limit := s.isLt
  by_cases left56 : s.val<64
  · exact rows56 s.val (by omega) left56
  by_cases left64 : s.val<72
  · exact rows64 s.val (by omega) left64
  by_cases left72 : s.val<80
  · exact rows72 s.val (by omega) left72
  by_cases left80 : s.val<88
  · exact rows80 s.val (by omega) left80
  by_cases left88 : s.val<96
  · exact rows88 s.val (by omega) left88
  by_cases left96 : s.val<104
  · exact rows96 s.val (by omega) left96
  exact rows104 s.val (by omega) limit
end Erdos556External.C28ShortBook
