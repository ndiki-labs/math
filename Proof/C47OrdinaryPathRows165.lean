module
import all C47OrdinaryPathNumbers

namespace Erdos556External.C47OrdinaryPathNumbers
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cells165 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (23,9), (24,9), (23,10), (24,10), (23,11), (24,11), (23,12)]
private theorem row165 : Ready 165 := sound (table:=cells165) (by decide +kernel)

private def cells166 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (25,8), (24,9), (25,9), (24,10), (25,10), (24,11), (25,11)]
private theorem row166 : Ready 166 := sound (table:=cells166) (by decide +kernel)

private def cells167 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (25,8), (24,9), (25,9), (24,10), (25,10), (24,11), (25,11)]
private theorem row167 : Ready 167 := sound (table:=cells167) (by decide +kernel)

private def cells168 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (21,9), (22,9), (21,10), (22,10), (21,11), (22,11), (21,12), (22,12), (21,13)]
private theorem row168 : Ready 168 := sound (table:=cells168) (by decide +kernel)

private def cells169 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (23,9), (24,9), (23,10), (24,10), (23,11), (24,11), (23,12)]
private theorem row169 : Ready 169 := sound (table:=cells169) (by decide +kernel)

private def cells170 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (25,8), (24,9), (25,9), (24,10), (25,10), (24,11), (25,11)]
private theorem row170 : Ready 170 := sound (table:=cells170) (by decide +kernel)

private def cells171 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (25,8), (24,9), (25,9), (24,10), (25,10), (24,11), (25,11)]
private theorem row171 : Ready 171 := sound (table:=cells171) (by decide +kernel)

private def cells172 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (21,9), (22,9), (21,10), (22,10), (21,11), (22,11), (21,12), (22,12), (21,13)]
private theorem row172 : Ready 172 := sound (table:=cells172) (by decide +kernel)

theorem ready165 (s : Nat) (lo : 165≤s) (hi : s<173) : Ready s := by
  have orders : s=165 ∨ s=166 ∨ s=167 ∨ s=168 ∨ s=169 ∨ s=170 ∨ s=171 ∨ s=172 := by omega
  rcases orders with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row165
  · exact row166
  · exact row167
  · exact row168
  · exact row169
  · exact row170
  · exact row171
  · exact row172

end Erdos556External.C47OrdinaryPathNumbers
