module
import all C37OrdinaryPathNumbers

namespace Erdos556External.C37OrdinaryPathNumbers
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cells73 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (15,9), (15,10), (15,11), (15,12), (15,13), (15,14), (15,15), (15,16), (15,17), (15,18), (15,19), (15,20), (15,21), (15,22)]
private theorem row73 : Ready 73 := sound (table:=cells73) (by decide +kernel)

private def cells74 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (17,9), (17,10), (17,11), (17,12), (17,13), (17,14), (17,15), (17,16), (17,17), (17,18), (17,19), (17,20)]
private theorem row74 : Ready 74 := sound (table:=cells74) (by decide +kernel)

private def cells75 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (16,9), (16,10), (16,11), (16,12), (16,13), (16,14), (16,15), (16,16), (16,17), (16,18), (16,19), (16,20), (16,21)]
private theorem row75 : Ready 75 := sound (table:=cells75) (by decide +kernel)

private def cells76 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (16,9), (16,10), (16,11), (16,12), (16,13), (16,14), (16,15), (16,16), (16,17), (16,18), (16,19), (16,20), (16,21)]
private theorem row76 : Ready 76 := sound (table:=cells76) (by decide +kernel)

private def cells77 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9), (18,9), (18,10)]
private theorem row77 : Ready 77 := sound (table:=cells77) (by decide +kernel)

private def cells78 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9), (18,9), (18,10)]
private theorem row78 : Ready 78 := sound (table:=cells78) (by decide +kernel)

private def cells79 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9), (18,9), (18,10)]
private theorem row79 : Ready 79 := sound (table:=cells79) (by decide +kernel)

private def cells80 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9), (18,9), (18,10)]
private theorem row80 : Ready 80 := sound (table:=cells80) (by decide +kernel)

theorem ready73 (s : Nat) (lo : 73≤s) (hi : s<81) : Ready s := by
  have orders : s=73 ∨ s=74 ∨ s=75 ∨ s=76 ∨ s=77 ∨ s=78 ∨ s=79 ∨ s=80 := by omega
  rcases orders with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row73
  · exact row74
  · exact row75
  · exact row76
  · exact row77
  · exact row78
  · exact row79
  · exact row80

end Erdos556External.C37OrdinaryPathNumbers
