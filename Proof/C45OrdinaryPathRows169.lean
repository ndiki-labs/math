module
import all C45OrdinaryPathNumbers

namespace Erdos556External.C45OrdinaryPathNumbers
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cells169 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (22,9), (23,9), (22,10), (23,10), (22,11), (23,11)]
private theorem row169 : Ready 169 := sound (table:=cells169) (by decide +kernel)

private def cells170 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (23,9), (24,9), (23,10), (24,10), (23,11)]
private theorem row170 : Ready 170 := sound (table:=cells170) (by decide +kernel)

private def cells171 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (25,8), (24,9), (25,9), (24,10), (25,10)]
private theorem row171 : Ready 171 := sound (table:=cells171) (by decide +kernel)

private def cells172 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (25,8), (24,9), (25,9), (24,10), (25,10)]
private theorem row172 : Ready 172 := sound (table:=cells172) (by decide +kernel)

private def cells173 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (22,9), (23,9), (22,10), (23,10), (22,11), (23,11)]
private theorem row173 : Ready 173 := sound (table:=cells173) (by decide +kernel)

private def cells174 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (23,9), (24,9), (23,10), (24,10), (23,11)]
private theorem row174 : Ready 174 := sound (table:=cells174) (by decide +kernel)

private def cells175 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (25,8), (24,9), (25,9), (24,10), (25,10)]
private theorem row175 : Ready 175 := sound (table:=cells175) (by decide +kernel)

private def cells176 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (25,8), (24,9), (25,9), (24,10), (25,10)]
private theorem row176 : Ready 176 := sound (table:=cells176) (by decide +kernel)

theorem ready169 (s : Nat) (lo : 169≤s) (hi : s<177) : Ready s := by
  have orders : s=169 ∨ s=170 ∨ s=171 ∨ s=172 ∨ s=173 ∨ s=174 ∨ s=175 ∨ s=176 := by omega
  rcases orders with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row169
  · exact row170
  · exact row171
  · exact row172
  · exact row173
  · exact row174
  · exact row175
  · exact row176

end Erdos556External.C45OrdinaryPathNumbers
