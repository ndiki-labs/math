module
import all C47OrdinaryPathNumbers

namespace Erdos556External.C47OrdinaryPathNumbers
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cells117 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9), (18,9), (18,10), (18,10), (18,11), (18,11), (18,12), (18,12), (18,13), (18,13), (18,14), (18,14), (18,15)]
private theorem row117 : Ready 117 := sound (table:=cells117) (by decide +kernel)

private def cells118 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (18,9), (19,9), (18,10), (19,10), (18,11), (19,11), (18,12), (19,12), (18,13), (19,13), (18,14), (19,14)]
private theorem row118 : Ready 118 := sound (table:=cells118) (by decide +kernel)

private def cells119 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (18,9), (19,9), (18,10), (19,10), (18,11), (19,11), (18,12), (19,12), (18,13), (19,13), (18,14), (19,14)]
private theorem row119 : Ready 119 := sound (table:=cells119) (by decide +kernel)

private def cells120 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (18,9), (19,9), (18,10), (19,10), (18,11), (19,11), (18,12), (19,12), (18,13), (19,13), (18,14), (19,14)]
private theorem row120 : Ready 120 := sound (table:=cells120) (by decide +kernel)

private def cells121 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (20,8), (19,9), (20,9), (19,10), (20,10), (19,11), (20,11), (19,12), (20,12), (19,13), (20,13), (19,14)]
private theorem row121 : Ready 121 := sound (table:=cells121) (by decide +kernel)

private def cells122 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9), (18,9), (18,10), (18,10), (18,11), (18,11), (18,12), (18,12), (18,13), (18,13), (18,14), (18,14), (18,15)]
private theorem row122 : Ready 122 := sound (table:=cells122) (by decide +kernel)

private def cells123 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9), (18,9), (18,10), (18,10), (18,11), (18,11), (18,12), (18,12), (18,13), (18,13), (18,14), (18,14), (18,15)]
private theorem row123 : Ready 123 := sound (table:=cells123) (by decide +kernel)

private def cells124 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (18,9), (19,9), (18,10), (19,10), (18,11), (19,11), (18,12), (19,12), (18,13), (19,13), (18,14), (19,14)]
private theorem row124 : Ready 124 := sound (table:=cells124) (by decide +kernel)

theorem ready117 (s : Nat) (lo : 117≤s) (hi : s<125) : Ready s := by
  have orders : s=117 ∨ s=118 ∨ s=119 ∨ s=120 ∨ s=121 ∨ s=122 ∨ s=123 ∨ s=124 := by omega
  rcases orders with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row117
  · exact row118
  · exact row119
  · exact row120
  · exact row121
  · exact row122
  · exact row123
  · exact row124

end Erdos556External.C47OrdinaryPathNumbers
