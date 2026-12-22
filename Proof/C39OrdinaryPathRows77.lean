module
import all C39OrdinaryPathNumbers

namespace Erdos556External.C39OrdinaryPathNumbers
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cells77 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (16,9), (16,10), (16,11), (16,12), (16,13), (16,14), (16,15), (16,16), (16,17), (16,18), (16,19), (16,20), (16,21), (16,22), (16,23)]
private theorem row77 : Ready 77 := sound (table:=cells77) (by decide +kernel)

private def cells78 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9), (18,9), (18,10), (18,10), (18,11)]
private theorem row78 : Ready 78 := sound (table:=cells78) (by decide +kernel)

private def cells79 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (17,9), (17,10), (17,11), (17,12), (17,13), (17,14), (17,15), (17,16), (17,17), (17,18), (17,19), (17,20), (17,21), (17,22)]
private theorem row79 : Ready 79 := sound (table:=cells79) (by decide +kernel)

private def cells80 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (17,9), (17,10), (17,11), (17,12), (17,13), (17,14), (17,15), (17,16), (17,17), (17,18), (17,19), (17,20), (17,21), (17,22)]
private theorem row80 : Ready 80 := sound (table:=cells80) (by decide +kernel)

private def cells81 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9), (18,9), (18,10), (18,10), (18,11)]
private theorem row81 : Ready 81 := sound (table:=cells81) (by decide +kernel)

private def cells82 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9), (18,9), (18,10), (18,10), (18,11)]
private theorem row82 : Ready 82 := sound (table:=cells82) (by decide +kernel)

private def cells83 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9), (18,9), (18,10), (18,10), (18,11)]
private theorem row83 : Ready 83 := sound (table:=cells83) (by decide +kernel)

private def cells84 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9), (18,9), (18,10), (18,10), (18,11)]
private theorem row84 : Ready 84 := sound (table:=cells84) (by decide +kernel)

theorem ready77 (s : Nat) (lo : 77≤s) (hi : s<85) : Ready s := by
  have orders : s=77 ∨ s=78 ∨ s=79 ∨ s=80 ∨ s=81 ∨ s=82 ∨ s=83 ∨ s=84 := by omega
  rcases orders with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row77
  · exact row78
  · exact row79
  · exact row80
  · exact row81
  · exact row82
  · exact row83
  · exact row84

end Erdos556External.C39OrdinaryPathNumbers
