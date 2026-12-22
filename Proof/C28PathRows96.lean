module
import all C28PathBook

namespace Erdos556External.C28PathBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private def cells96 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15), (16,8,16), (17,8,17), (17,8,17), (17,8,17)]
private theorem ready96 : Ready 96 := ready_of_check (table:=cells96) (by decide +kernel)

private def cells97 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15), (16,8,16), (16,9,16), (16,10,16), (16,11,16)]
private theorem ready97 : Ready 97 := ready_of_check (table:=cells97) (by decide +kernel)

private def cells98 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15), (16,8,16), (16,9,16), (16,10,16), (16,11,16)]
private theorem ready98 : Ready 98 := ready_of_check (table:=cells98) (by decide +kernel)

private def cells99 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15), (16,8,16), (17,8,17), (17,8,17), (17,8,17)]
private theorem ready99 : Ready 99 := ready_of_check (table:=cells99) (by decide +kernel)

private def cells100 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15), (16,8,16), (17,8,17), (17,8,17), (17,8,17)]
private theorem ready100 : Ready 100 := ready_of_check (table:=cells100) (by decide +kernel)

private def cells101 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15), (16,8,16), (16,9,16), (16,10,16), (16,11,16)]
private theorem ready101 : Ready 101 := ready_of_check (table:=cells101) (by decide +kernel)

private def cells102 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15), (16,8,16), (16,9,16), (16,10,16), (16,11,16)]
private theorem ready102 : Ready 102 := ready_of_check (table:=cells102) (by decide +kernel)

private def cells103 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15), (16,8,16), (17,8,17), (17,8,17), (17,8,17)]
private theorem ready103 : Ready 103 := ready_of_check (table:=cells103) (by decide +kernel)

theorem block96 (s : Nat) (lo : 96≤s) (hi : s<104) : Ready s := by
  have which : s=96 ∨ s=97 ∨ s=98 ∨ s=99 ∨ s=100 ∨ s=101 ∨ s=102 ∨ s=103 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ready96
  · exact ready97
  · exact ready98
  · exact ready99
  · exact ready100
  · exact ready101
  · exact ready102
  · exact ready103
end Erdos556External.C28PathBook
