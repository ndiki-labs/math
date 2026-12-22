module
import all C28PathBook

namespace Erdos556External.C28PathBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private def cells72 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15), (16,8,15), (16,9,15), (16,10,14), (16,11,14)]
private theorem ready72 : Ready 72 := ready_of_check (table:=cells72) (by decide +kernel)

private def cells73 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15), (16,8,15), (16,9,15), (16,10,14), (16,11,14)]
private theorem ready73 : Ready 73 := ready_of_check (table:=cells73) (by decide +kernel)

private def cells74 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15), (16,8,15), (16,9,15), (16,10,14), (16,11,14)]
private theorem ready74 : Ready 74 := ready_of_check (table:=cells74) (by decide +kernel)

private def cells75 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15), (16,8,15), (16,9,15), (16,10,14), (16,11,14)]
private theorem ready75 : Ready 75 := ready_of_check (table:=cells75) (by decide +kernel)

private def cells76 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15), (16,8,15), (16,9,15), (16,10,14), (16,11,14)]
private theorem ready76 : Ready 76 := ready_of_check (table:=cells76) (by decide +kernel)

private def cells77 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15), (16,8,15), (16,9,15), (16,10,14), (16,11,14)]
private theorem ready77 : Ready 77 := ready_of_check (table:=cells77) (by decide +kernel)

private def cells78 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15), (16,8,15), (16,9,15), (16,10,14), (16,11,14)]
private theorem ready78 : Ready 78 := ready_of_check (table:=cells78) (by decide +kernel)

private def cells79 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15), (16,8,15), (16,9,15), (16,10,14), (16,11,14)]
private theorem ready79 : Ready 79 := ready_of_check (table:=cells79) (by decide +kernel)

theorem block72 (s : Nat) (lo : 72≤s) (hi : s<80) : Ready s := by
  have which : s=72 ∨ s=73 ∨ s=74 ∨ s=75 ∨ s=76 ∨ s=77 ∨ s=78 ∨ s=79 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ready72
  · exact ready73
  · exact ready74
  · exact ready75
  · exact ready76
  · exact ready77
  · exact ready78
  · exact ready79
end Erdos556External.C28PathBook
