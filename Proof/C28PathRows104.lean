module
import all C28PathBook

namespace Erdos556External.C28PathBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private def cells104 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15), (16,8,16), (17,8,17), (17,8,17), (17,8,17)]
private theorem ready104 : Ready 104 := ready_of_check (table:=cells104) (by decide +kernel)

private def cells105 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15), (16,8,16), (16,9,16), (16,10,16), (16,11,16)]
private theorem ready105 : Ready 105 := ready_of_check (table:=cells105) (by decide +kernel)

private def cells106 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15), (16,8,16), (16,9,16), (16,10,16), (16,11,16)]
private theorem ready106 : Ready 106 := ready_of_check (table:=cells106) (by decide +kernel)

private def cells107 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15), (16,8,16), (17,8,17), (17,8,17), (17,8,17)]
private theorem ready107 : Ready 107 := ready_of_check (table:=cells107) (by decide +kernel)

private def cells108 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15), (16,8,16), (17,8,17), (17,8,17), (17,8,17)]
private theorem ready108 : Ready 108 := ready_of_check (table:=cells108) (by decide +kernel)

private def cells109 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15), (16,8,16), (16,9,16), (16,10,16), (16,11,16)]
private theorem ready109 : Ready 109 := ready_of_check (table:=cells109) (by decide +kernel)

theorem block104 (s : Nat) (lo : 104≤s) (hi : s<110) : Ready s := by
  have which : s=104 ∨ s=105 ∨ s=106 ∨ s=107 ∨ s=108 ∨ s=109 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ready104
  · exact ready105
  · exact ready106
  · exact ready107
  · exact ready108
  · exact ready109
end Erdos556External.C28PathBook
