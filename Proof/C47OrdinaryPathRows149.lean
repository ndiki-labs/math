module
import all C47OrdinaryPathNumbers

namespace Erdos556External.C47OrdinaryPathNumbers
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cells149 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (23,9), (24,9), (23,10), (24,10), (23,11), (24,11), (23,12)]
private theorem row149 : Ready 149 := sound (table:=cells149) (by decide +kernel)

private def cells150 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (25,8), (24,9), (25,9), (24,10), (25,10), (24,11), (25,11)]
private theorem row150 : Ready 150 := sound (table:=cells150) (by decide +kernel)

private def cells151 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (25,8), (24,9), (25,9), (24,10), (25,10), (24,11), (25,11)]
private theorem row151 : Ready 151 := sound (table:=cells151) (by decide +kernel)

private def cells152 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (21,9), (22,9), (21,10), (22,10), (21,11), (22,11), (21,12), (22,12), (21,13)]
private theorem row152 : Ready 152 := sound (table:=cells152) (by decide +kernel)

private def cells153 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (23,9), (24,9), (23,10), (24,10), (23,11), (24,11), (23,12)]
private theorem row153 : Ready 153 := sound (table:=cells153) (by decide +kernel)

private def cells154 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (25,8), (24,9), (25,9), (24,10), (25,10), (24,11), (25,11)]
private theorem row154 : Ready 154 := sound (table:=cells154) (by decide +kernel)

private def cells155 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (25,8), (24,9), (25,9), (24,10), (25,10), (24,11), (25,11)]
private theorem row155 : Ready 155 := sound (table:=cells155) (by decide +kernel)

private def cells156 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (21,9), (22,9), (21,10), (22,10), (21,11), (22,11), (21,12), (22,12), (21,13)]
private theorem row156 : Ready 156 := sound (table:=cells156) (by decide +kernel)

theorem ready149 (s : Nat) (lo : 149≤s) (hi : s<157) : Ready s := by
  have orders : s=149 ∨ s=150 ∨ s=151 ∨ s=152 ∨ s=153 ∨ s=154 ∨ s=155 ∨ s=156 := by omega
  rcases orders with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row149
  · exact row150
  · exact row151
  · exact row152
  · exact row153
  · exact row154
  · exact row155
  · exact row156

end Erdos556External.C47OrdinaryPathNumbers
