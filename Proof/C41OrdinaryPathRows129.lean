module
import all C41OrdinaryPathNumbers

namespace Erdos556External.C41OrdinaryPathNumbers
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cells129 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (21,9), (22,9), (21,10)]
private theorem row129 : Ready 129 := sound (table:=cells129) (by decide +kernel)

private def cells130 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (22,9), (23,9)]
private theorem row130 : Ready 130 := sound (table:=cells130) (by decide +kernel)

private def cells131 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (23,9)]
private theorem row131 : Ready 131 := sound (table:=cells131) (by decide +kernel)

private def cells132 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (20,9), (21,9), (20,10), (21,10)]
private theorem row132 : Ready 132 := sound (table:=cells132) (by decide +kernel)

private def cells133 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (21,9), (22,9), (21,10)]
private theorem row133 : Ready 133 := sound (table:=cells133) (by decide +kernel)

private def cells134 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (22,9), (23,9)]
private theorem row134 : Ready 134 := sound (table:=cells134) (by decide +kernel)

private def cells135 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (23,9)]
private theorem row135 : Ready 135 := sound (table:=cells135) (by decide +kernel)

private def cells136 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (25,8)]
private theorem row136 : Ready 136 := sound (table:=cells136) (by decide +kernel)

theorem ready129 (s : Nat) (lo : 129≤s) (hi : s<137) : Ready s := by
  have orders : s=129 ∨ s=130 ∨ s=131 ∨ s=132 ∨ s=133 ∨ s=134 ∨ s=135 ∨ s=136 := by omega
  rcases orders with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row129
  · exact row130
  · exact row131
  · exact row132
  · exact row133
  · exact row134
  · exact row135
  · exact row136

end Erdos556External.C41OrdinaryPathNumbers
