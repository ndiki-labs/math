module
import all C26PathRows52
import all C26PathRows60
import all C26PathRows68
import all C26PathRows76
import all C26PathRows84
import all C26PathRows92
import all C26PathRows100

namespace Erdos556External.C26PathBook
set_option autoImplicit false
theorem paths (s : Fin 102) (lower : 52≤s.val) : Ready s.val := by
  have limit := s.isLt
  by_cases left52 : s.val<60
  · exact block52 s.val (by omega) left52
  by_cases left60 : s.val<68
  · exact block60 s.val (by omega) left60
  by_cases left68 : s.val<76
  · exact block68 s.val (by omega) left68
  by_cases left76 : s.val<84
  · exact block76 s.val (by omega) left76
  by_cases left84 : s.val<92
  · exact block84 s.val (by omega) left84
  by_cases left92 : s.val<100
  · exact block92 s.val (by omega) left92
  exact block100 s.val (by omega) limit
end Erdos556External.C26PathBook
