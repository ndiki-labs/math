module
import all C45OrdinaryPathNumbers

namespace Erdos556External.C45OrdinaryPathNumbers
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cells145 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (22,9), (23,9), (22,10), (23,10), (22,11), (23,11)]
private theorem row145 : Ready 145 := sound (table:=cells145) (by decide +kernel)

private def cells146 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (23,9), (24,9), (23,10), (24,10), (23,11)]
private theorem row146 : Ready 146 := sound (table:=cells146) (by decide +kernel)

private def cells147 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (25,8), (24,9), (25,9), (24,10), (25,10)]
private theorem row147 : Ready 147 := sound (table:=cells147) (by decide +kernel)

private def cells148 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (25,8), (24,9), (25,9), (24,10), (25,10)]
private theorem row148 : Ready 148 := sound (table:=cells148) (by decide +kernel)

private def cells149 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (22,9), (23,9), (22,10), (23,10), (22,11), (23,11)]
private theorem row149 : Ready 149 := sound (table:=cells149) (by decide +kernel)

private def cells150 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (23,9), (24,9), (23,10), (24,10), (23,11)]
private theorem row150 : Ready 150 := sound (table:=cells150) (by decide +kernel)

private def cells151 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (25,8), (24,9), (25,9), (24,10), (25,10)]
private theorem row151 : Ready 151 := sound (table:=cells151) (by decide +kernel)

private def cells152 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (21,8), (22,8), (23,8), (24,8), (25,8), (24,9), (25,9), (24,10), (25,10)]
private theorem row152 : Ready 152 := sound (table:=cells152) (by decide +kernel)

theorem ready145 (s : Nat) (lo : 145≤s) (hi : s<153) : Ready s := by
  have orders : s=145 ∨ s=146 ∨ s=147 ∨ s=148 ∨ s=149 ∨ s=150 ∨ s=151 ∨ s=152 := by omega
  rcases orders with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row145
  · exact row146
  · exact row147
  · exact row148
  · exact row149
  · exact row150
  · exact row151
  · exact row152

end Erdos556External.C45OrdinaryPathNumbers
