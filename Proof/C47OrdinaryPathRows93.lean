module
import all C47OrdinaryPathNumbers

namespace Erdos556External.C47OrdinaryPathNumbers
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cells93 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (16,9), (16,10), (16,11), (16,12), (16,13), (16,14), (16,15), (16,16), (16,17), (16,18), (16,19), (16,20), (16,21), (16,22), (16,23), (16,24), (16,25), (16,26), (16,27), (16,28), (16,29), (16,30), (16,31)]
private theorem row93 : Ready 93 := sound (table:=cells93) (by decide +kernel)

private def cells94 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (15,9), (15,10), (15,11), (15,12), (15,13), (15,14), (15,15), (15,16), (15,17), (15,18), (15,19), (15,20), (15,21), (15,22), (15,23), (15,24), (15,25), (15,26), (15,27), (15,28), (15,29), (15,30), (15,31), (15,32)]
private theorem row94 : Ready 94 := sound (table:=cells94) (by decide +kernel)

private def cells95 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (16,9), (16,10), (16,11), (16,12), (16,13), (16,14), (16,15), (16,16), (16,17), (16,18), (16,19), (16,20), (16,21), (16,22), (16,23), (16,24), (16,25), (16,26), (16,27), (16,28), (16,29), (16,30), (16,31)]
private theorem row95 : Ready 95 := sound (table:=cells95) (by decide +kernel)

private def cells96 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9), (18,9), (18,10), (18,10), (18,11), (18,11), (18,12), (18,12), (18,13), (18,13), (18,14), (18,14), (18,15)]
private theorem row96 : Ready 96 := sound (table:=cells96) (by decide +kernel)

private def cells97 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (18,9), (19,9), (18,10), (19,10), (18,11), (19,11), (18,12), (19,12), (18,13), (19,13), (18,14), (19,14)]
private theorem row97 : Ready 97 := sound (table:=cells97) (by decide +kernel)

private def cells98 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (18,9), (19,9), (18,10), (19,10), (18,11), (19,11), (18,12), (19,12), (18,13), (19,13), (18,14), (19,14)]
private theorem row98 : Ready 98 := sound (table:=cells98) (by decide +kernel)

private def cells99 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (18,9), (19,9), (18,10), (19,10), (18,11), (19,11), (18,12), (19,12), (18,13), (19,13), (18,14), (19,14)]
private theorem row99 : Ready 99 := sound (table:=cells99) (by decide +kernel)

private def cells100 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8), (18,9), (19,9), (18,10), (19,10), (18,11), (19,11), (18,12), (19,12), (18,13), (19,13), (18,14), (19,14)]
private theorem row100 : Ready 100 := sound (table:=cells100) (by decide +kernel)

theorem ready93 (s : Nat) (lo : 93≤s) (hi : s<101) : Ready s := by
  have orders : s=93 ∨ s=94 ∨ s=95 ∨ s=96 ∨ s=97 ∨ s=98 ∨ s=99 ∨ s=100 := by omega
  rcases orders with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row93
  · exact row94
  · exact row95
  · exact row96
  · exact row97
  · exact row98
  · exact row99
  · exact row100

end Erdos556External.C47OrdinaryPathNumbers
