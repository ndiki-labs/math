module
import all TeamC22CutBand0
import all TeamC22CutBand44
import all TeamC22CutBand51
import all TeamC22CutBand58
import all TeamC22CutBand65
import all TeamC22CutBand72
import all TeamC22CutBand79

namespace Erdos556External.TeamC22CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option autoImplicit false
theorem rows (s : Fin 86) : TeamC22CutRows.row s.val=true := by
  have maximum := s.isLt
  by_cases early : s.val<44
  · exact band0 ⟨s.val,early⟩
  by_cases early44 : s.val<51
  · exact band44 s.val (by omega) early44
  by_cases early51 : s.val<58
  · exact band51 s.val (by omega) early51
  by_cases early58 : s.val<65
  · exact band58 s.val (by omega) early58
  by_cases early65 : s.val<72
  · exact band65 s.val (by omega) early65
  by_cases early72 : s.val<79
  · exact band72 s.val (by omega) early72
  exact band79 s.val (by omega) (by omega)

def profile : TeamC22Profile.Profile 11 TeamC22CutCheck.Paid :=
  TeamC22CutRows.from_rows rows (by decide +kernel)

#print axioms profile
end Erdos556External.TeamC22CutBands
