module
import all TeamC16Foundation

namespace Erdos556External.TeamC16CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem band0 : ∀ s : Fin 32, TeamC16CutRows.row s.val=true := by decide +kernel
end Erdos556External.TeamC16CutBands

namespace Erdos556External.TeamC16CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good32 : TeamC16CutRows.row 32=true := by decide +kernel
private theorem good33 : TeamC16CutRows.row 33=true := by decide +kernel
private theorem good34 : TeamC16CutRows.row 34=true := by decide +kernel
private theorem good35 : TeamC16CutRows.row 35=true := by decide +kernel
private theorem good36 : TeamC16CutRows.row 36=true := by decide +kernel
private theorem good37 : TeamC16CutRows.row 37=true := by decide +kernel
private theorem good38 : TeamC16CutRows.row 38=true := by decide +kernel
theorem band32 (s : Nat) (lo : 32≤s) (hi : s<39) : TeamC16CutRows.row s=true := by
  have which : s=32 ∨ s=33 ∨ s=34 ∨ s=35 ∨ s=36 ∨ s=37 ∨ s=38 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good32
  · exact good33
  · exact good34
  · exact good35
  · exact good36
  · exact good37
  · exact good38
end Erdos556External.TeamC16CutBands

namespace Erdos556External.TeamC16CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good39 : TeamC16CutRows.row 39=true := by decide +kernel
private theorem good40 : TeamC16CutRows.row 40=true := by decide +kernel
private theorem good41 : TeamC16CutRows.row 41=true := by decide +kernel
private theorem good42 : TeamC16CutRows.row 42=true := by decide +kernel
private theorem good43 : TeamC16CutRows.row 43=true := by decide +kernel
private theorem good44 : TeamC16CutRows.row 44=true := by decide +kernel
private theorem good45 : TeamC16CutRows.row 45=true := by decide +kernel
theorem band39 (s : Nat) (lo : 39≤s) (hi : s<46) : TeamC16CutRows.row s=true := by
  have which : s=39 ∨ s=40 ∨ s=41 ∨ s=42 ∨ s=43 ∨ s=44 ∨ s=45 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good39
  · exact good40
  · exact good41
  · exact good42
  · exact good43
  · exact good44
  · exact good45
end Erdos556External.TeamC16CutBands

namespace Erdos556External.TeamC16CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good46 : TeamC16CutRows.row 46=true := by decide +kernel
private theorem good47 : TeamC16CutRows.row 47=true := by decide +kernel
private theorem good48 : TeamC16CutRows.row 48=true := by decide +kernel
private theorem good49 : TeamC16CutRows.row 49=true := by decide +kernel
private theorem good50 : TeamC16CutRows.row 50=true := by decide +kernel
private theorem good51 : TeamC16CutRows.row 51=true := by decide +kernel
private theorem good52 : TeamC16CutRows.row 52=true := by decide +kernel
theorem band46 (s : Nat) (lo : 46≤s) (hi : s<53) : TeamC16CutRows.row s=true := by
  have which : s=46 ∨ s=47 ∨ s=48 ∨ s=49 ∨ s=50 ∨ s=51 ∨ s=52 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good46
  · exact good47
  · exact good48
  · exact good49
  · exact good50
  · exact good51
  · exact good52
end Erdos556External.TeamC16CutBands

namespace Erdos556External.TeamC16CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good53 : TeamC16CutRows.row 53=true := by decide +kernel
private theorem good54 : TeamC16CutRows.row 54=true := by decide +kernel
private theorem good55 : TeamC16CutRows.row 55=true := by decide +kernel
private theorem good56 : TeamC16CutRows.row 56=true := by decide +kernel
private theorem good57 : TeamC16CutRows.row 57=true := by decide +kernel
private theorem good58 : TeamC16CutRows.row 58=true := by decide +kernel
private theorem good59 : TeamC16CutRows.row 59=true := by decide +kernel
theorem band53 (s : Nat) (lo : 53≤s) (hi : s<60) : TeamC16CutRows.row s=true := by
  have which : s=53 ∨ s=54 ∨ s=55 ∨ s=56 ∨ s=57 ∨ s=58 ∨ s=59 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good53
  · exact good54
  · exact good55
  · exact good56
  · exact good57
  · exact good58
  · exact good59
end Erdos556External.TeamC16CutBands

namespace Erdos556External.TeamC16CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good60 : TeamC16CutRows.row 60=true := by decide +kernel
private theorem good61 : TeamC16CutRows.row 61=true := by decide +kernel
theorem band60 (s : Nat) (lo : 60≤s) (hi : s<62) : TeamC16CutRows.row s=true := by
  have which : s=60 ∨ s=61 := by omega
  rcases which with rfl|rfl
  · exact good60
  · exact good61
end Erdos556External.TeamC16CutBands


namespace Erdos556External.TeamC16CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem rows (s : Fin 62) : TeamC16CutRows.row s.val=true := by
  have maximum := s.isLt
  by_cases early : s.val<32
  · exact band0 ⟨s.val,early⟩
  by_cases early32 : s.val<39
  · exact band32 s.val (by omega) early32
  by_cases early39 : s.val<46
  · exact band39 s.val (by omega) early39
  by_cases early46 : s.val<53
  · exact band46 s.val (by omega) early46
  by_cases early53 : s.val<60
  · exact band53 s.val (by omega) early53
  exact band60 s.val (by omega) (by omega)

def profile : TeamC16Profile.Profile 8 TeamC16CutCheck.Paid :=
  TeamC16CutRows.from_rows rows (by decide +kernel)

#print axioms profile
end Erdos556External.TeamC16CutBands
