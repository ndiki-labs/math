module
import all C22PathBook

namespace Erdos556External.C22PathBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private def cells84 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13)]
private theorem ready84 : Ready 84 := ready_of_check (table:=cells84) (by decide +kernel)

private def cells85 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (12,9,12)]
private theorem ready85 : Ready 85 := ready_of_check (table:=cells85) (by decide +kernel)

theorem block84 (s : Nat) (lo : 84≤s) (hi : s<86) : Ready s := by
  have which : s=84 ∨ s=85 := by omega
  rcases which with rfl|rfl
  · exact ready84
  · exact ready85
end Erdos556External.C22PathBook
