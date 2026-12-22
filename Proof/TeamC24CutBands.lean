module
import all TeamC24CutBand0
import all TeamC24CutBand48
import all TeamC24CutBand55
import all TeamC24CutBand62
import all TeamC24CutBand69
import all TeamC24CutBand76
import all TeamC24CutBand83
import all TeamC24CutBand90

namespace Erdos556External.TeamC24CutBands
set_option maxRecDepth 32768
set_option autoImplicit false
theorem rows (s : Fin 94) : TeamC24CutRows.row s.val=true := by
  have maximum := s.isLt
  by_cases early : s.val<48
  · exact band0 ⟨s.val,early⟩
  by_cases earlier48 : s.val<55
  · exact band48 s.val (by omega) earlier48
  by_cases earlier55 : s.val<62
  · exact band55 s.val (by omega) earlier55
  by_cases earlier62 : s.val<69
  · exact band62 s.val (by omega) earlier62
  by_cases earlier69 : s.val<76
  · exact band69 s.val (by omega) earlier69
  by_cases earlier76 : s.val<83
  · exact band76 s.val (by omega) earlier76
  by_cases earlier83 : s.val<90
  · exact band83 s.val (by omega) earlier83
  exact band90 s.val (by omega) (by omega)

def profile : TeamC24Profile.Profile 12 TeamC24CutCheck.Paid :=
  TeamC24CutRows.from_rows rows (by decide +kernel)

#print axioms profile
end Erdos556External.TeamC24CutBands
