module
import all C43OrdinaryPathNumbers

namespace Erdos556External.C43OrdinaryPathNumbers
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cells165 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (21,9), (22,9), (21,10), (22,10), (21,11)]
private theorem row165 : Ready 165 := sound (table:=cells165) (by decide +kernel)

private def cells166 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (22,9), (23,9), (22,10), (23,10)]
private theorem row166 : Ready 166 := sound (table:=cells166) (by decide +kernel)

private def cells167 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (23,9), (24,9), (23,10)]
private theorem row167 : Ready 167 := sound (table:=cells167) (by decide +kernel)

private def cells168 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (25,8), (24,9), (25,9)]
private theorem row168 : Ready 168 := sound (table:=cells168) (by decide +kernel)

private def cells169 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (21,9), (22,9), (21,10), (22,10), (21,11)]
private theorem row169 : Ready 169 := sound (table:=cells169) (by decide +kernel)

theorem ready165 (s : Nat) (lo : 165≤s) (hi : s<170) : Ready s := by
  have orders : s=165 ∨ s=166 ∨ s=167 ∨ s=168 ∨ s=169 := by omega
  rcases orders with rfl|rfl|rfl|rfl|rfl
  · exact row165
  · exact row166
  · exact row167
  · exact row168
  · exact row169

end Erdos556External.C43OrdinaryPathNumbers
