module
import all TeamC20CutBand0
import all TeamC20CutBand40
import all TeamC20CutBand47
import all TeamC20CutBand54
import all TeamC20CutBand61
import all TeamC20CutBand68
import all TeamC20CutBand75


namespace Erdos556External.TeamC20CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem rows (s : Fin 78) : TeamC20CutRows.row s.val=true := by
  have maximum := s.isLt
  by_cases early : s.val<40
  · exact band0 ⟨s.val,early⟩
  by_cases early40 : s.val<47
  · exact band40 s.val (by omega) early40
  by_cases early47 : s.val<54
  · exact band47 s.val (by omega) early47
  by_cases early54 : s.val<61
  · exact band54 s.val (by omega) early54
  by_cases early61 : s.val<68
  · exact band61 s.val (by omega) early61
  by_cases early68 : s.val<75
  · exact band68 s.val (by omega) early68
  exact band75 s.val (by omega) (by omega)

def profile : TeamC20Profile.Profile 10 TeamC20CutCheck.Paid :=
  TeamC20CutRows.from_rows rows (by decide +kernel)

#print axioms profile
end Erdos556External.TeamC20CutBands
