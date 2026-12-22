module
import all TeamC12Foundation

namespace Erdos556External.TeamC12CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem band0 : ∀ s : Fin 24, TeamC12CutRows.row s.val=true := by decide +kernel
end Erdos556External.TeamC12CutBands

namespace Erdos556External.TeamC12CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good24 : TeamC12CutRows.row 24=true := by decide +kernel
private theorem good25 : TeamC12CutRows.row 25=true := by decide +kernel
private theorem good26 : TeamC12CutRows.row 26=true := by decide +kernel
private theorem good27 : TeamC12CutRows.row 27=true := by decide +kernel
private theorem good28 : TeamC12CutRows.row 28=true := by decide +kernel
private theorem good29 : TeamC12CutRows.row 29=true := by decide +kernel
private theorem good30 : TeamC12CutRows.row 30=true := by decide +kernel
theorem band24 (s : Nat) (lo : 24≤s) (hi : s<31) : TeamC12CutRows.row s=true := by
  have which : s=24 ∨ s=25 ∨ s=26 ∨ s=27 ∨ s=28 ∨ s=29 ∨ s=30 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good24
  · exact good25
  · exact good26
  · exact good27
  · exact good28
  · exact good29
  · exact good30
end Erdos556External.TeamC12CutBands

namespace Erdos556External.TeamC12CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good31 : TeamC12CutRows.row 31=true := by decide +kernel
private theorem good32 : TeamC12CutRows.row 32=true := by decide +kernel
private theorem good33 : TeamC12CutRows.row 33=true := by decide +kernel
private theorem good34 : TeamC12CutRows.row 34=true := by decide +kernel
private theorem good35 : TeamC12CutRows.row 35=true := by decide +kernel
private theorem good36 : TeamC12CutRows.row 36=true := by decide +kernel
private theorem good37 : TeamC12CutRows.row 37=true := by decide +kernel
theorem band31 (s : Nat) (lo : 31≤s) (hi : s<38) : TeamC12CutRows.row s=true := by
  have which : s=31 ∨ s=32 ∨ s=33 ∨ s=34 ∨ s=35 ∨ s=36 ∨ s=37 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good31
  · exact good32
  · exact good33
  · exact good34
  · exact good35
  · exact good36
  · exact good37
end Erdos556External.TeamC12CutBands

namespace Erdos556External.TeamC12CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good38 : TeamC12CutRows.row 38=true := by decide +kernel
private theorem good39 : TeamC12CutRows.row 39=true := by decide +kernel
private theorem good40 : TeamC12CutRows.row 40=true := by decide +kernel
private theorem good41 : TeamC12CutRows.row 41=true := by decide +kernel
private theorem good42 : TeamC12CutRows.row 42=true := by decide +kernel
private theorem good43 : TeamC12CutRows.row 43=true := by decide +kernel
private theorem good44 : TeamC12CutRows.row 44=true := by decide +kernel
theorem band38 (s : Nat) (lo : 38≤s) (hi : s<45) : TeamC12CutRows.row s=true := by
  have which : s=38 ∨ s=39 ∨ s=40 ∨ s=41 ∨ s=42 ∨ s=43 ∨ s=44 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good38
  · exact good39
  · exact good40
  · exact good41
  · exact good42
  · exact good43
  · exact good44
end Erdos556External.TeamC12CutBands

namespace Erdos556External.TeamC12CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good45 : TeamC12CutRows.row 45=true := by decide +kernel
theorem band45 (s : Nat) (lo : 45≤s) (hi : s<46) : TeamC12CutRows.row s=true := by
  have which : s=45 := by omega
  rcases which with rfl
  · exact good45
end Erdos556External.TeamC12CutBands


namespace Erdos556External.TeamC12CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem rows (s : Fin 46) : TeamC12CutRows.row s.val=true := by
  have maximum := s.isLt
  by_cases early : s.val<24
  · exact band0 ⟨s.val,early⟩
  by_cases early24 : s.val<31
  · exact band24 s.val (by omega) early24
  by_cases early31 : s.val<38
  · exact band31 s.val (by omega) early31
  by_cases early38 : s.val<45
  · exact band38 s.val (by omega) early38
  exact band45 s.val (by omega) (by omega)

def profile : TeamC12Profile.Profile 6 TeamC12CutCheck.Paid :=
  TeamC12CutRows.from_rows rows (by decide +kernel)

#print axioms profile
end Erdos556External.TeamC12CutBands
