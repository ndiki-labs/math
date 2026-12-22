module
import all C43OrdinaryPathNumbers

namespace Erdos556External.C43OrdinaryPathNumbers
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cells85 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (16,9), (16,10), (16,11), (16,12), (16,13), (16,14), (16,15), (16,16), (16,17), (16,18), (16,19), (16,20), (16,21), (16,22), (16,23), (16,24), (16,25), (16,26), (16,27)]
private theorem row85 : Ready 85 := sound (table:=cells85) (by decide +kernel)

private def cells86 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (15,9), (15,10), (15,11), (15,12), (15,13), (15,14), (15,15), (15,16), (15,17), (15,18), (15,19), (15,20), (15,21), (15,22), (15,23), (15,24), (15,25), (15,26), (15,27), (15,28)]
private theorem row86 : Ready 86 := sound (table:=cells86) (by decide +kernel)

private def cells87 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9), (18,9), (18,10), (18,10), (18,11), (18,11), (18,12), (18,12), (18,13)]
private theorem row87 : Ready 87 := sound (table:=cells87) (by decide +kernel)

private def cells88 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9), (18,9), (18,10), (18,10), (18,11), (18,11), (18,12), (18,12), (18,13)]
private theorem row88 : Ready 88 := sound (table:=cells88) (by decide +kernel)

private def cells89 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9), (18,9), (18,10), (18,10), (18,11), (18,11), (18,12), (18,12), (18,13)]
private theorem row89 : Ready 89 := sound (table:=cells89) (by decide +kernel)

private def cells90 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9), (18,9), (18,10), (18,10), (18,11), (18,11), (18,12), (18,12), (18,13)]
private theorem row90 : Ready 90 := sound (table:=cells90) (by decide +kernel)

private def cells91 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9), (18,9), (18,10), (18,10), (18,11), (18,11), (18,12), (18,12), (18,13)]
private theorem row91 : Ready 91 := sound (table:=cells91) (by decide +kernel)

private def cells92 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9), (18,9), (18,10), (18,10), (18,11), (18,11), (18,12), (18,12), (18,13)]
private theorem row92 : Ready 92 := sound (table:=cells92) (by decide +kernel)

theorem ready85 (s : Nat) (lo : 85≤s) (hi : s<93) : Ready s := by
  have orders : s=85 ∨ s=86 ∨ s=87 ∨ s=88 ∨ s=89 ∨ s=90 ∨ s=91 ∨ s=92 := by omega
  rcases orders with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row85
  · exact row86
  · exact row87
  · exact row88
  · exact row89
  · exact row90
  · exact row91
  · exact row92

end Erdos556External.C43OrdinaryPathNumbers
