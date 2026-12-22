module
import all C26PathBook

namespace Erdos556External.C26PathBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private def cells100 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15), (16,8,16), (17,8,17)]
private theorem ready100 : Ready 100 := ready_of_check (table:=cells100) (by decide +kernel)

private def cells101 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (14,9,14), (14,10,14), (14,11,14)]
private theorem ready101 : Ready 101 := ready_of_check (table:=cells101) (by decide +kernel)

theorem block100 (s : Nat) (lo : 100≤s) (hi : s<102) : Ready s := by
  have which : s=100 ∨ s=101 := by omega
  rcases which with rfl|rfl
  · exact ready100
  · exact ready101
end Erdos556External.C26PathBook
