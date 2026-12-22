module
import all TeamC14Foundation

namespace Erdos556External.TeamC14CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem band0 : ∀ s : Fin 28, TeamC14CutRows.row s.val=true := by decide +kernel
end Erdos556External.TeamC14CutBands

namespace Erdos556External.TeamC14CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good28 : TeamC14CutRows.row 28=true := by decide +kernel
private theorem good29 : TeamC14CutRows.row 29=true := by decide +kernel
private theorem good30 : TeamC14CutRows.row 30=true := by decide +kernel
private theorem good31 : TeamC14CutRows.row 31=true := by decide +kernel
private theorem good32 : TeamC14CutRows.row 32=true := by decide +kernel
private theorem good33 : TeamC14CutRows.row 33=true := by decide +kernel
private theorem good34 : TeamC14CutRows.row 34=true := by decide +kernel
theorem band28 (s : Nat) (lo : 28≤s) (hi : s<35) : TeamC14CutRows.row s=true := by
  have which : s=28 ∨ s=29 ∨ s=30 ∨ s=31 ∨ s=32 ∨ s=33 ∨ s=34 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good28
  · exact good29
  · exact good30
  · exact good31
  · exact good32
  · exact good33
  · exact good34
end Erdos556External.TeamC14CutBands

namespace Erdos556External.TeamC14CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good35 : TeamC14CutRows.row 35=true := by decide +kernel
private theorem good36 : TeamC14CutRows.row 36=true := by decide +kernel
private theorem good37 : TeamC14CutRows.row 37=true := by decide +kernel
private theorem good38 : TeamC14CutRows.row 38=true := by decide +kernel
private theorem good39 : TeamC14CutRows.row 39=true := by decide +kernel
private theorem good40 : TeamC14CutRows.row 40=true := by decide +kernel
private theorem good41 : TeamC14CutRows.row 41=true := by decide +kernel
theorem band35 (s : Nat) (lo : 35≤s) (hi : s<42) : TeamC14CutRows.row s=true := by
  have which : s=35 ∨ s=36 ∨ s=37 ∨ s=38 ∨ s=39 ∨ s=40 ∨ s=41 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good35
  · exact good36
  · exact good37
  · exact good38
  · exact good39
  · exact good40
  · exact good41
end Erdos556External.TeamC14CutBands

namespace Erdos556External.TeamC14CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good42 : TeamC14CutRows.row 42=true := by decide +kernel
private theorem good43 : TeamC14CutRows.row 43=true := by decide +kernel
private theorem good44 : TeamC14CutRows.row 44=true := by decide +kernel
private theorem good45 : TeamC14CutRows.row 45=true := by decide +kernel
private theorem good46 : TeamC14CutRows.row 46=true := by decide +kernel
private theorem good47 : TeamC14CutRows.row 47=true := by decide +kernel
private theorem good48 : TeamC14CutRows.row 48=true := by decide +kernel
theorem band42 (s : Nat) (lo : 42≤s) (hi : s<49) : TeamC14CutRows.row s=true := by
  have which : s=42 ∨ s=43 ∨ s=44 ∨ s=45 ∨ s=46 ∨ s=47 ∨ s=48 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good42
  · exact good43
  · exact good44
  · exact good45
  · exact good46
  · exact good47
  · exact good48
end Erdos556External.TeamC14CutBands

namespace Erdos556External.TeamC14CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good49 : TeamC14CutRows.row 49=true := by decide +kernel
private theorem good50 : TeamC14CutRows.row 50=true := by decide +kernel
private theorem good51 : TeamC14CutRows.row 51=true := by decide +kernel
private theorem good52 : TeamC14CutRows.row 52=true := by decide +kernel
private theorem good53 : TeamC14CutRows.row 53=true := by decide +kernel
theorem band49 (s : Nat) (lo : 49≤s) (hi : s<54) : TeamC14CutRows.row s=true := by
  have which : s=49 ∨ s=50 ∨ s=51 ∨ s=52 ∨ s=53 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl
  · exact good49
  · exact good50
  · exact good51
  · exact good52
  · exact good53
end Erdos556External.TeamC14CutBands


namespace Erdos556External.TeamC14CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem rows (s : Fin 54) : TeamC14CutRows.row s.val=true := by
  have maximum := s.isLt
  by_cases early : s.val<28
  · exact band0 ⟨s.val,early⟩
  by_cases early28 : s.val<35
  · exact band28 s.val (by omega) early28
  by_cases early35 : s.val<42
  · exact band35 s.val (by omega) early35
  by_cases early42 : s.val<49
  · exact band42 s.val (by omega) early42
  exact band49 s.val (by omega) (by omega)

def profile : TeamC14Profile.Profile 7 TeamC14CutCheck.Paid :=
  TeamC14CutRows.from_rows rows (by decide +kernel)

#print axioms profile
end Erdos556External.TeamC14CutBands
