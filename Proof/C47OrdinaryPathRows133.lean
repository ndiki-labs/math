module
import all C47OrdinaryPathNumbers

namespace Erdos556External.C47OrdinaryPathNumbers
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cells133 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9), (18,9), (18,10), (18,10), (18,11), (18,11), (18,12), (18,12), (18,13), (18,13), (18,14), (18,14), (18,15)]
private theorem row133 : Ready 133 := sound (table:=cells133) (by decide +kernel)

private def cells134 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (18,9), (19,9), (18,10), (19,10), (18,11), (19,11), (18,12), (19,12), (18,13), (19,13), (18,14), (19,14)]
private theorem row134 : Ready 134 := sound (table:=cells134) (by decide +kernel)

private def cells135 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (19,9), (20,9), (19,10), (20,10), (19,11), (20,11), (19,12), (20,12), (19,13), (20,13), (19,14)]
private theorem row135 : Ready 135 := sound (table:=cells135) (by decide +kernel)

private def cells136 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (21,9), (22,9), (21,10), (22,10), (21,11), (22,11), (21,12), (22,12), (21,13)]
private theorem row136 : Ready 136 := sound (table:=cells136) (by decide +kernel)

private def cells137 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9), (18,9), (18,10), (18,10), (18,11), (18,11), (18,12), (18,12), (18,13), (18,13), (18,14), (18,14), (18,15)]
private theorem row137 : Ready 137 := sound (table:=cells137) (by decide +kernel)

private def cells138 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (18,9), (19,9), (18,10), (19,10), (18,11), (19,11), (18,12), (19,12), (18,13), (19,13), (18,14), (19,14)]
private theorem row138 : Ready 138 := sound (table:=cells138) (by decide +kernel)

private def cells139 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (19,9), (20,9), (19,10), (20,10), (19,11), (20,11), (19,12), (20,12), (19,13), (20,13), (19,14)]
private theorem row139 : Ready 139 := sound (table:=cells139) (by decide +kernel)

private def cells140 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (21,9), (22,9), (21,10), (22,10), (21,11), (22,11), (21,12), (22,12), (21,13)]
private theorem row140 : Ready 140 := sound (table:=cells140) (by decide +kernel)

theorem ready133 (s : Nat) (lo : 133≤s) (hi : s<141) : Ready s := by
  have orders : s=133 ∨ s=134 ∨ s=135 ∨ s=136 ∨ s=137 ∨ s=138 ∨ s=139 ∨ s=140 := by omega
  rcases orders with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row133
  · exact row134
  · exact row135
  · exact row136
  · exact row137
  · exact row138
  · exact row139
  · exact row140

end Erdos556External.C47OrdinaryPathNumbers
