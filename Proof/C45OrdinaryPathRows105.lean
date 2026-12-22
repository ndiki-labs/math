module
import all C45OrdinaryPathNumbers

namespace Erdos556External.C45OrdinaryPathNumbers
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cells105 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9), (18,9), (18,10), (18,10), (18,11), (18,11), (18,12), (18,12), (18,13), (18,13), (18,14)]
private theorem row105 : Ready 105 := sound (table:=cells105) (by decide +kernel)

private def cells106 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9), (18,9), (18,10), (18,10), (18,11), (18,11), (18,12), (18,12), (18,13), (18,13), (18,14)]
private theorem row106 : Ready 106 := sound (table:=cells106) (by decide +kernel)

private def cells107 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (18,9), (19,9), (18,10), (19,10), (18,11), (19,11), (18,12), (19,12), (18,13), (19,13)]
private theorem row107 : Ready 107 := sound (table:=cells107) (by decide +kernel)

private def cells108 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (18,9), (19,9), (18,10), (19,10), (18,11), (19,11), (18,12), (19,12), (18,13), (19,13)]
private theorem row108 : Ready 108 := sound (table:=cells108) (by decide +kernel)

private def cells109 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9), (18,9), (18,10), (18,10), (18,11), (18,11), (18,12), (18,12), (18,13), (18,13), (18,14)]
private theorem row109 : Ready 109 := sound (table:=cells109) (by decide +kernel)

private def cells110 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9), (18,9), (18,10), (18,10), (18,11), (18,11), (18,12), (18,12), (18,13), (18,13), (18,14)]
private theorem row110 : Ready 110 := sound (table:=cells110) (by decide +kernel)

private def cells111 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9), (18,9), (18,10), (18,10), (18,11), (18,11), (18,12), (18,12), (18,13), (18,13), (18,14)]
private theorem row111 : Ready 111 := sound (table:=cells111) (by decide +kernel)

private def cells112 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (18,9), (19,9), (18,10), (19,10), (18,11), (19,11), (18,12), (19,12), (18,13), (19,13)]
private theorem row112 : Ready 112 := sound (table:=cells112) (by decide +kernel)

theorem ready105 (s : Nat) (lo : 105≤s) (hi : s<113) : Ready s := by
  have orders : s=105 ∨ s=106 ∨ s=107 ∨ s=108 ∨ s=109 ∨ s=110 ∨ s=111 ∨ s=112 := by omega
  rcases orders with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row105
  · exact row106
  · exact row107
  · exact row108
  · exact row109
  · exact row110
  · exact row111
  · exact row112

end Erdos556External.C45OrdinaryPathNumbers
