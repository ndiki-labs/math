module
import all C22PathRows44
import all C22PathRows52
import all C22PathRows60
import all C22PathRows68
import all C22PathRows76
import all C22PathRows84

namespace Erdos556External.C22PathBook
set_option autoImplicit false
theorem paths (s : Fin 86) (lower : 44≤s.val) : Ready s.val := by
  have limit := s.isLt
  by_cases left44 : s.val<52
  · exact block44 s.val (by omega) left44
  by_cases left52 : s.val<60
  · exact block52 s.val (by omega) left52
  by_cases left60 : s.val<68
  · exact block60 s.val (by omega) left60
  by_cases left68 : s.val<76
  · exact block68 s.val (by omega) left68
  by_cases left76 : s.val<84
  · exact block76 s.val (by omega) left76
  exact block84 s.val (by omega) limit
end Erdos556External.C22PathBook
