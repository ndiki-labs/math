module
import all C26PathBook

namespace Erdos556External.C26PathBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private def cells92 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15), (16,8,16), (17,8,17)]
private theorem ready92 : Ready 92 := ready_of_check (table:=cells92) (by decide +kernel)

private def cells93 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (14,9,14), (14,10,14), (14,11,14)]
private theorem ready93 : Ready 93 := ready_of_check (table:=cells93) (by decide +kernel)

private def cells94 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (14,9,14), (14,10,14), (14,11,14)]
private theorem ready94 : Ready 94 := ready_of_check (table:=cells94) (by decide +kernel)

private def cells95 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15), (16,8,16), (17,8,17)]
private theorem ready95 : Ready 95 := ready_of_check (table:=cells95) (by decide +kernel)

private def cells96 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15), (16,8,16), (17,8,17)]
private theorem ready96 : Ready 96 := ready_of_check (table:=cells96) (by decide +kernel)

private def cells97 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (14,9,14), (14,10,14), (14,11,14)]
private theorem ready97 : Ready 97 := ready_of_check (table:=cells97) (by decide +kernel)

private def cells98 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (14,9,14), (14,10,14), (14,11,14)]
private theorem ready98 : Ready 98 := ready_of_check (table:=cells98) (by decide +kernel)

private def cells99 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15), (16,8,16), (17,8,17)]
private theorem ready99 : Ready 99 := ready_of_check (table:=cells99) (by decide +kernel)

theorem block92 (s : Nat) (lo : 92≤s) (hi : s<100) : Ready s := by
  have which : s=92 ∨ s=93 ∨ s=94 ∨ s=95 ∨ s=96 ∨ s=97 ∨ s=98 ∨ s=99 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ready92
  · exact ready93
  · exact ready94
  · exact ready95
  · exact ready96
  · exact ready97
  · exact ready98
  · exact ready99
end Erdos556External.C26PathBook
