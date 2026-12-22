module
import all TeamC26CutBand0
import all TeamC26CutBand52
import all TeamC26CutBand59
import all TeamC26CutBand66
import all TeamC26CutBand73
import all TeamC26CutBand80
import all TeamC26CutBand87
import all TeamC26CutBand94
import all TeamC26CutBand101

namespace Erdos556External.TeamC26CutBands
set_option maxRecDepth 32768
set_option autoImplicit false
theorem rows (s : Fin 102) : TeamC26CutRows.row s.val=true := by
  have maximum := s.isLt
  by_cases early : s.val<52
  · exact band0 ⟨s.val,early⟩
  by_cases earlier52 : s.val<59
  · exact band52 s.val (by omega) earlier52
  by_cases earlier59 : s.val<66
  · exact band59 s.val (by omega) earlier59
  by_cases earlier66 : s.val<73
  · exact band66 s.val (by omega) earlier66
  by_cases earlier73 : s.val<80
  · exact band73 s.val (by omega) earlier73
  by_cases earlier80 : s.val<87
  · exact band80 s.val (by omega) earlier80
  by_cases earlier87 : s.val<94
  · exact band87 s.val (by omega) earlier87
  by_cases earlier94 : s.val<101
  · exact band94 s.val (by omega) earlier94
  exact band101 s.val (by omega) (by omega)

def profile : TeamC26Profile.Profile 13 TeamC26CutCheck.Paid :=
  TeamC26CutRows.from_rows rows (by decide +kernel)

#print axioms profile
end Erdos556External.TeamC26CutBands
