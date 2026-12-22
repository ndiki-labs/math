module
import all C45OrdinaryPathNumbers

namespace Erdos556External.C45OrdinaryPathNumbers
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cells161 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (22,9), (23,9), (22,10), (23,10), (22,11), (23,11)]
private theorem row161 : Ready 161 := sound (table:=cells161) (by decide +kernel)

private def cells162 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (23,9), (24,9), (23,10), (24,10), (23,11)]
private theorem row162 : Ready 162 := sound (table:=cells162) (by decide +kernel)

private def cells163 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (25,8), (24,9), (25,9), (24,10), (25,10)]
private theorem row163 : Ready 163 := sound (table:=cells163) (by decide +kernel)

private def cells164 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (25,8), (24,9), (25,9), (24,10), (25,10)]
private theorem row164 : Ready 164 := sound (table:=cells164) (by decide +kernel)

private def cells165 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (22,9), (23,9), (22,10), (23,10), (22,11), (23,11)]
private theorem row165 : Ready 165 := sound (table:=cells165) (by decide +kernel)

private def cells166 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (23,9), (24,9), (23,10), (24,10), (23,11)]
private theorem row166 : Ready 166 := sound (table:=cells166) (by decide +kernel)

private def cells167 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (25,8), (24,9), (25,9), (24,10), (25,10)]
private theorem row167 : Ready 167 := sound (table:=cells167) (by decide +kernel)

private def cells168 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (25,8), (24,9), (25,9), (24,10), (25,10)]
private theorem row168 : Ready 168 := sound (table:=cells168) (by decide +kernel)

theorem ready161 (s : Nat) (lo : 161≤s) (hi : s<169) : Ready s := by
  have orders : s=161 ∨ s=162 ∨ s=163 ∨ s=164 ∨ s=165 ∨ s=166 ∨ s=167 ∨ s=168 := by omega
  rcases orders with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row161
  · exact row162
  · exact row163
  · exact row164
  · exact row165
  · exact row166
  · exact row167
  · exact row168

end Erdos556External.C45OrdinaryPathNumbers
