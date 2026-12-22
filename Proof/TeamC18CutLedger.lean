module
import all TeamC18Foundation

namespace Erdos556External.TeamC18CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem band0 : ∀ s : Fin 36, TeamC18CutRows.row s.val=true := by decide +kernel
end Erdos556External.TeamC18CutBands

namespace Erdos556External.TeamC18CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good36 : TeamC18CutRows.row 36=true := by decide +kernel
private theorem good37 : TeamC18CutRows.row 37=true := by decide +kernel
private theorem good38 : TeamC18CutRows.row 38=true := by decide +kernel
private theorem good39 : TeamC18CutRows.row 39=true := by decide +kernel
private theorem good40 : TeamC18CutRows.row 40=true := by decide +kernel
private theorem good41 : TeamC18CutRows.row 41=true := by decide +kernel
private theorem good42 : TeamC18CutRows.row 42=true := by decide +kernel
theorem band36 (s : Nat) (lo : 36≤s) (hi : s<43) : TeamC18CutRows.row s=true := by
  have which : s=36 ∨ s=37 ∨ s=38 ∨ s=39 ∨ s=40 ∨ s=41 ∨ s=42 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good36
  · exact good37
  · exact good38
  · exact good39
  · exact good40
  · exact good41
  · exact good42
end Erdos556External.TeamC18CutBands

namespace Erdos556External.TeamC18CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good43 : TeamC18CutRows.row 43=true := by decide +kernel
private theorem good44 : TeamC18CutRows.row 44=true := by decide +kernel
private theorem good45 : TeamC18CutRows.row 45=true := by decide +kernel
private theorem good46 : TeamC18CutRows.row 46=true := by decide +kernel
private theorem good47 : TeamC18CutRows.row 47=true := by decide +kernel
private theorem good48 : TeamC18CutRows.row 48=true := by decide +kernel
private theorem good49 : TeamC18CutRows.row 49=true := by decide +kernel
theorem band43 (s : Nat) (lo : 43≤s) (hi : s<50) : TeamC18CutRows.row s=true := by
  have which : s=43 ∨ s=44 ∨ s=45 ∨ s=46 ∨ s=47 ∨ s=48 ∨ s=49 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good43
  · exact good44
  · exact good45
  · exact good46
  · exact good47
  · exact good48
  · exact good49
end Erdos556External.TeamC18CutBands

namespace Erdos556External.TeamC18CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good50 : TeamC18CutRows.row 50=true := by decide +kernel
private theorem good51 : TeamC18CutRows.row 51=true := by decide +kernel
private theorem good52 : TeamC18CutRows.row 52=true := by decide +kernel
private theorem good53 : TeamC18CutRows.row 53=true := by decide +kernel
private theorem good54 : TeamC18CutRows.row 54=true := by decide +kernel
private theorem good55 : TeamC18CutRows.row 55=true := by decide +kernel
private theorem good56 : TeamC18CutRows.row 56=true := by decide +kernel
theorem band50 (s : Nat) (lo : 50≤s) (hi : s<57) : TeamC18CutRows.row s=true := by
  have which : s=50 ∨ s=51 ∨ s=52 ∨ s=53 ∨ s=54 ∨ s=55 ∨ s=56 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good50
  · exact good51
  · exact good52
  · exact good53
  · exact good54
  · exact good55
  · exact good56
end Erdos556External.TeamC18CutBands

namespace Erdos556External.TeamC18CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good57 : TeamC18CutRows.row 57=true := by decide +kernel
private theorem good58 : TeamC18CutRows.row 58=true := by decide +kernel
private theorem good59 : TeamC18CutRows.row 59=true := by decide +kernel
private theorem good60 : TeamC18CutRows.row 60=true := by decide +kernel
private theorem good61 : TeamC18CutRows.row 61=true := by decide +kernel
private theorem good62 : TeamC18CutRows.row 62=true := by decide +kernel
private theorem good63 : TeamC18CutRows.row 63=true := by decide +kernel
theorem band57 (s : Nat) (lo : 57≤s) (hi : s<64) : TeamC18CutRows.row s=true := by
  have which : s=57 ∨ s=58 ∨ s=59 ∨ s=60 ∨ s=61 ∨ s=62 ∨ s=63 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good57
  · exact good58
  · exact good59
  · exact good60
  · exact good61
  · exact good62
  · exact good63
end Erdos556External.TeamC18CutBands

namespace Erdos556External.TeamC18CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good64 : TeamC18CutRows.row 64=true := by decide +kernel
private theorem good65 : TeamC18CutRows.row 65=true := by decide +kernel
private theorem good66 : TeamC18CutRows.row 66=true := by decide +kernel
private theorem good67 : TeamC18CutRows.row 67=true := by decide +kernel
private theorem good68 : TeamC18CutRows.row 68=true := by decide +kernel
private theorem good69 : TeamC18CutRows.row 69=true := by decide +kernel
theorem band64 (s : Nat) (lo : 64≤s) (hi : s<70) : TeamC18CutRows.row s=true := by
  have which : s=64 ∨ s=65 ∨ s=66 ∨ s=67 ∨ s=68 ∨ s=69 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl
  · exact good64
  · exact good65
  · exact good66
  · exact good67
  · exact good68
  · exact good69
end Erdos556External.TeamC18CutBands


namespace Erdos556External.TeamC18CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem rows (s : Fin 70) : TeamC18CutRows.row s.val=true := by
  have maximum := s.isLt
  by_cases early : s.val<36
  · exact band0 ⟨s.val,early⟩
  by_cases early36 : s.val<43
  · exact band36 s.val (by omega) early36
  by_cases early43 : s.val<50
  · exact band43 s.val (by omega) early43
  by_cases early50 : s.val<57
  · exact band50 s.val (by omega) early50
  by_cases early57 : s.val<64
  · exact band57 s.val (by omega) early57
  exact band64 s.val (by omega) (by omega)

def profile : TeamC18Profile.Profile 9 TeamC18CutCheck.Paid :=
  TeamC18CutRows.from_rows rows (by decide +kernel)

#print axioms profile
end Erdos556External.TeamC18CutBands
