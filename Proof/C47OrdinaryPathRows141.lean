module
import all C47OrdinaryPathNumbers

namespace Erdos556External.C47OrdinaryPathNumbers
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cells141 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (23,9), (24,9), (23,10), (24,10), (23,11), (24,11), (23,12)]
private theorem row141 : Ready 141 := sound (table:=cells141) (by decide +kernel)

private def cells142 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (18,9), (19,9), (18,10), (19,10), (18,11), (19,11), (18,12), (19,12), (18,13), (19,13), (18,14), (19,14)]
private theorem row142 : Ready 142 := sound (table:=cells142) (by decide +kernel)

private def cells143 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (19,9), (20,9), (19,10), (20,10), (19,11), (20,11), (19,12), (20,12), (19,13), (20,13), (19,14)]
private theorem row143 : Ready 143 := sound (table:=cells143) (by decide +kernel)

private def cells144 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (21,9), (22,9), (21,10), (22,10), (21,11), (22,11), (21,12), (22,12), (21,13)]
private theorem row144 : Ready 144 := sound (table:=cells144) (by decide +kernel)

private def cells145 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (23,9), (24,9), (23,10), (24,10), (23,11), (24,11), (23,12)]
private theorem row145 : Ready 145 := sound (table:=cells145) (by decide +kernel)

private def cells146 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (25,8), (24,9), (25,9), (24,10), (25,10), (24,11), (25,11)]
private theorem row146 : Ready 146 := sound (table:=cells146) (by decide +kernel)

private def cells147 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (19,9), (20,9), (19,10), (20,10), (19,11), (20,11), (19,12), (20,12), (19,13), (20,13), (19,14)]
private theorem row147 : Ready 147 := sound (table:=cells147) (by decide +kernel)

private def cells148 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (21,9), (22,9), (21,10), (22,10), (21,11), (22,11), (21,12), (22,12), (21,13)]
private theorem row148 : Ready 148 := sound (table:=cells148) (by decide +kernel)

theorem ready141 (s : Nat) (lo : 141≤s) (hi : s<149) : Ready s := by
  have orders : s=141 ∨ s=142 ∨ s=143 ∨ s=144 ∨ s=145 ∨ s=146 ∨ s=147 ∨ s=148 := by omega
  rcases orders with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row141
  · exact row142
  · exact row143
  · exact row144
  · exact row145
  · exact row146
  · exact row147
  · exact row148

end Erdos556External.C47OrdinaryPathNumbers
