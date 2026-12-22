module
import all C26ShortRows52
import all C26ShortRows60
import all C26ShortRows68
import all C26ShortRows76
import all C26ShortRows84
import all C26ShortRows92
import all C26ShortRows100

namespace Erdos556External.C26ShortBook
set_option autoImplicit false
theorem ready (s : Fin 102) (lower : 52≤s.val) : Ready s.val := by
  have limit := s.isLt
  by_cases left52 : s.val<60
  · exact rows52 s.val (by omega) left52
  by_cases left60 : s.val<68
  · exact rows60 s.val (by omega) left60
  by_cases left68 : s.val<76
  · exact rows68 s.val (by omega) left68
  by_cases left76 : s.val<84
  · exact rows76 s.val (by omega) left76
  by_cases left84 : s.val<92
  · exact rows84 s.val (by omega) left84
  by_cases left92 : s.val<100
  · exact rows92 s.val (by omega) left92
  exact rows100 s.val (by omega) limit
#print axioms ready
end Erdos556External.C26ShortBook
