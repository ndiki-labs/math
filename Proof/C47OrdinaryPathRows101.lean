module
import all C47OrdinaryPathNumbers

namespace Erdos556External.C47OrdinaryPathNumbers
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cells101 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (18,9), (19,9), (18,10), (19,10), (18,11), (19,11), (18,12), (19,12), (18,13), (19,13), (18,14), (19,14)]
private theorem row101 : Ready 101 := sound (table:=cells101) (by decide +kernel)

private def cells102 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (20,9), (21,9), (20,10), (21,10), (20,11), (21,11), (20,12), (21,12), (20,13), (19,14)]
private theorem row102 : Ready 102 := sound (table:=cells102) (by decide +kernel)

private def cells103 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (20,9), (21,9), (20,10), (21,10), (20,11), (21,11), (20,12), (21,12), (20,13), (19,14)]
private theorem row103 : Ready 103 := sound (table:=cells103) (by decide +kernel)

private def cells104 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (20,9), (21,9), (20,10), (21,10), (20,11), (21,11), (20,12), (21,12), (20,13), (19,14)]
private theorem row104 : Ready 104 := sound (table:=cells104) (by decide +kernel)

private def cells105 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (20,9), (21,9), (20,10), (21,10), (20,11), (21,11), (20,12), (21,12), (20,13), (19,14)]
private theorem row105 : Ready 105 := sound (table:=cells105) (by decide +kernel)

private def cells106 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (20,9), (21,9), (20,10), (21,10), (20,11), (21,11), (20,12), (21,12), (20,13), (19,14)]
private theorem row106 : Ready 106 := sound (table:=cells106) (by decide +kernel)

private def cells107 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (21,9), (22,9), (21,10), (22,10), (21,11), (20,12), (21,12), (20,13), (19,14)]
private theorem row107 : Ready 107 := sound (table:=cells107) (by decide +kernel)

private def cells108 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (21,9), (22,9), (21,10), (22,10), (21,11), (20,12), (21,12), (20,13), (19,14)]
private theorem row108 : Ready 108 := sound (table:=cells108) (by decide +kernel)

theorem ready101 (s : Nat) (lo : 101≤s) (hi : s<109) : Ready s := by
  have orders : s=101 ∨ s=102 ∨ s=103 ∨ s=104 ∨ s=105 ∨ s=106 ∨ s=107 ∨ s=108 := by omega
  rcases orders with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row101
  · exact row102
  · exact row103
  · exact row104
  · exact row105
  · exact row106
  · exact row107
  · exact row108

end Erdos556External.C47OrdinaryPathNumbers
