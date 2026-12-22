module
import all C26ShortBook

namespace Erdos556External.C26ShortBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private def cells100 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,4), (2,4), (2,4)]
private theorem ready100 : Ready 100 := sound (table:=cells100) (by decide +kernel)
private def cells101 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,4), (5,2), (5,2)]
private theorem ready101 : Ready 101 := sound (table:=cells101) (by decide +kernel)
theorem rows100 (s : Nat) (lo : 100≤s) (hi : s<102) : Ready s := by
  have which : s=100 ∨ s=101 := by omega
  rcases which with rfl|rfl
  · exact ready100
  · exact ready101
end Erdos556External.C26ShortBook
