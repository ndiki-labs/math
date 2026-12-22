module
import all C47OrdinaryPathNumbers

namespace Erdos556External.C47OrdinaryPathNumbers
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cells181 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (23,9), (24,9), (23,10), (24,10), (23,11), (24,11), (23,12)]
private theorem row181 : Ready 181 := sound (table:=cells181) (by decide +kernel)

private def cells182 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (25,8), (24,9), (25,9), (24,10), (25,10), (24,11), (25,11)]
private theorem row182 : Ready 182 := sound (table:=cells182) (by decide +kernel)

private def cells183 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (25,8), (24,9), (25,9), (24,10), (25,10), (24,11), (25,11)]
private theorem row183 : Ready 183 := sound (table:=cells183) (by decide +kernel)

private def cells184 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (21,9), (22,9), (21,10), (22,10), (21,11), (22,11), (21,12), (22,12), (21,13)]
private theorem row184 : Ready 184 := sound (table:=cells184) (by decide +kernel)

private def cells185 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (23,9), (24,9), (23,10), (24,10), (23,11), (24,11), (23,12)]
private theorem row185 : Ready 185 := sound (table:=cells185) (by decide +kernel)

theorem ready181 (s : Nat) (lo : 181≤s) (hi : s<186) : Ready s := by
  have orders : s=181 ∨ s=182 ∨ s=183 ∨ s=184 ∨ s=185 := by omega
  rcases orders with rfl|rfl|rfl|rfl|rfl
  · exact row181
  · exact row182
  · exact row183
  · exact row184
  · exact row185

end Erdos556External.C47OrdinaryPathNumbers
