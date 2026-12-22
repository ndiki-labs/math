module
import all C26PathBook

namespace Erdos556External.C26PathBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private def cells76 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (14,9,14), (14,10,14), (14,11,14)]
private theorem ready76 : Ready 76 := ready_of_check (table:=cells76) (by decide +kernel)

private def cells77 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (14,9,14), (14,10,14), (14,11,14)]
private theorem ready77 : Ready 77 := ready_of_check (table:=cells77) (by decide +kernel)

private def cells78 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (14,9,14), (14,10,14), (14,11,14)]
private theorem ready78 : Ready 78 := ready_of_check (table:=cells78) (by decide +kernel)

private def cells79 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (14,9,14), (14,10,14), (14,11,14)]
private theorem ready79 : Ready 79 := ready_of_check (table:=cells79) (by decide +kernel)

private def cells80 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (14,9,14), (14,10,14), (14,11,14)]
private theorem ready80 : Ready 80 := ready_of_check (table:=cells80) (by decide +kernel)

private def cells81 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (14,9,14), (14,10,14), (14,11,14)]
private theorem ready81 : Ready 81 := ready_of_check (table:=cells81) (by decide +kernel)

private def cells82 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (14,9,14), (14,10,14), (14,11,14)]
private theorem ready82 : Ready 82 := ready_of_check (table:=cells82) (by decide +kernel)

private def cells83 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (14,9,14), (14,10,14), (14,11,14)]
private theorem ready83 : Ready 83 := ready_of_check (table:=cells83) (by decide +kernel)

theorem block76 (s : Nat) (lo : 76≤s) (hi : s<84) : Ready s := by
  have which : s=76 ∨ s=77 ∨ s=78 ∨ s=79 ∨ s=80 ∨ s=81 ∨ s=82 ∨ s=83 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ready76
  · exact ready77
  · exact ready78
  · exact ready79
  · exact ready80
  · exact ready81
  · exact ready82
  · exact ready83
end Erdos556External.C26PathBook
