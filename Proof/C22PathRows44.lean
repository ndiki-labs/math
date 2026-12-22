module
import all C22PathBook

namespace Erdos556External.C22PathBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private def cells44 : Array (Nat×Nat×Nat) := #[(10,8,10), (10,9,10), (10,10,10), (10,11,10)]
private theorem ready44 : Ready 44 := ready_of_check (table:=cells44) (by decide +kernel)

private def cells45 : Array (Nat×Nat×Nat) := #[(10,8,10), (10,9,10), (10,10,10), (10,11,10)]
private theorem ready45 : Ready 45 := ready_of_check (table:=cells45) (by decide +kernel)

private def cells46 : Array (Nat×Nat×Nat) := #[(10,8,10), (10,9,10), (10,10,10), (10,11,10)]
private theorem ready46 : Ready 46 := ready_of_check (table:=cells46) (by decide +kernel)

private def cells47 : Array (Nat×Nat×Nat) := #[(10,8,10), (10,9,10), (10,10,10), (10,11,10)]
private theorem ready47 : Ready 47 := ready_of_check (table:=cells47) (by decide +kernel)

private def cells48 : Array (Nat×Nat×Nat) := #[(10,8,10), (10,9,10), (10,10,10), (10,11,10)]
private theorem ready48 : Ready 48 := ready_of_check (table:=cells48) (by decide +kernel)

private def cells49 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (11,9,11), (11,10,11)]
private theorem ready49 : Ready 49 := ready_of_check (table:=cells49) (by decide +kernel)

private def cells50 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (11,9,11), (11,10,11)]
private theorem ready50 : Ready 50 := ready_of_check (table:=cells50) (by decide +kernel)

private def cells51 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (11,9,11), (11,10,11)]
private theorem ready51 : Ready 51 := ready_of_check (table:=cells51) (by decide +kernel)

theorem block44 (s : Nat) (lo : 44≤s) (hi : s<52) : Ready s := by
  have which : s=44 ∨ s=45 ∨ s=46 ∨ s=47 ∨ s=48 ∨ s=49 ∨ s=50 ∨ s=51 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ready44
  · exact ready45
  · exact ready46
  · exact ready47
  · exact ready48
  · exact ready49
  · exact ready50
  · exact ready51
end Erdos556External.C22PathBook
