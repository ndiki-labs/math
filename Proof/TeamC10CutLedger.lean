module
import all TeamC10Foundation

namespace Erdos556External.TeamC10CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem band0 : ∀ s : Fin 20, TeamC10CutRows.row s.val=true := by decide +kernel
end Erdos556External.TeamC10CutBands

namespace Erdos556External.TeamC10CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good20 : TeamC10CutRows.row 20=true := by decide +kernel
private theorem good21 : TeamC10CutRows.row 21=true := by decide +kernel
private theorem good22 : TeamC10CutRows.row 22=true := by decide +kernel
private theorem good23 : TeamC10CutRows.row 23=true := by decide +kernel
private theorem good24 : TeamC10CutRows.row 24=true := by decide +kernel
private theorem good25 : TeamC10CutRows.row 25=true := by decide +kernel
private theorem good26 : TeamC10CutRows.row 26=true := by decide +kernel
theorem band20 (s : Nat) (lo : 20≤s) (hi : s<27) : TeamC10CutRows.row s=true := by
  have which : s=20 ∨ s=21 ∨ s=22 ∨ s=23 ∨ s=24 ∨ s=25 ∨ s=26 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good20
  · exact good21
  · exact good22
  · exact good23
  · exact good24
  · exact good25
  · exact good26
end Erdos556External.TeamC10CutBands

namespace Erdos556External.TeamC10CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good27 : TeamC10CutRows.row 27=true := by decide +kernel
private theorem good28 : TeamC10CutRows.row 28=true := by decide +kernel
private theorem good29 : TeamC10CutRows.row 29=true := by decide +kernel
private theorem good30 : TeamC10CutRows.row 30=true := by decide +kernel
private theorem good31 : TeamC10CutRows.row 31=true := by decide +kernel
private theorem good32 : TeamC10CutRows.row 32=true := by decide +kernel
private theorem good33 : TeamC10CutRows.row 33=true := by decide +kernel
theorem band27 (s : Nat) (lo : 27≤s) (hi : s<34) : TeamC10CutRows.row s=true := by
  have which : s=27 ∨ s=28 ∨ s=29 ∨ s=30 ∨ s=31 ∨ s=32 ∨ s=33 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good27
  · exact good28
  · exact good29
  · exact good30
  · exact good31
  · exact good32
  · exact good33
end Erdos556External.TeamC10CutBands

namespace Erdos556External.TeamC10CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem good34 : TeamC10CutRows.row 34=true := by decide +kernel
private theorem good35 : TeamC10CutRows.row 35=true := by decide +kernel
private theorem good36 : TeamC10CutRows.row 36=true := by decide +kernel
private theorem good37 : TeamC10CutRows.row 37=true := by decide +kernel
theorem band34 (s : Nat) (lo : 34≤s) (hi : s<38) : TeamC10CutRows.row s=true := by
  have which : s=34 ∨ s=35 ∨ s=36 ∨ s=37 := by omega
  rcases which with rfl|rfl|rfl|rfl
  · exact good34
  · exact good35
  · exact good36
  · exact good37
end Erdos556External.TeamC10CutBands


namespace Erdos556External.TeamC10CutBands
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem rows (s : Fin 38) : TeamC10CutRows.row s.val=true := by
  have maximum := s.isLt
  by_cases early : s.val<20
  · exact band0 ⟨s.val,early⟩
  by_cases early20 : s.val<27
  · exact band20 s.val (by omega) early20
  by_cases early27 : s.val<34
  · exact band27 s.val (by omega) early27
  exact band34 s.val (by omega) (by omega)

def profile : TeamC10Profile.Profile 5 TeamC10CutCheck.Paid :=
  TeamC10CutRows.from_rows rows (by decide +kernel)

#print axioms profile
end Erdos556External.TeamC10CutBands
