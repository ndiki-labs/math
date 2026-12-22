module
import all C24PathBook

namespace Erdos556External.C24PathBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private def cells48 : Array (Nat×Nat×Nat) := #[(10,8,10), (10,9,10), (10,10,10), (10,11,10), (10,12,10), (10,13,10)]
private theorem ready48 : Ready 48 := ready_of_check (table:=cells48) (by decide +kernel)

private def cells49 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (12,9,12), (12,10,11), (12,11,11)]
private theorem ready49 : Ready 49 := ready_of_check (table:=cells49) (by decide +kernel)

private def cells50 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (12,9,12), (12,10,11), (12,11,11)]
private theorem ready50 : Ready 50 := ready_of_check (table:=cells50) (by decide +kernel)

private def cells51 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (12,9,12), (12,10,11), (12,11,11)]
private theorem ready51 : Ready 51 := ready_of_check (table:=cells51) (by decide +kernel)

private def cells52 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (12,9,12), (12,10,11), (12,11,11)]
private theorem ready52 : Ready 52 := ready_of_check (table:=cells52) (by decide +kernel)

private def cells53 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (12,9,12), (12,10,11), (12,11,11)]
private theorem ready53 : Ready 53 := ready_of_check (table:=cells53) (by decide +kernel)

private def cells54 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (12,9,12), (12,10,11), (12,11,11)]
private theorem ready54 : Ready 54 := ready_of_check (table:=cells54) (by decide +kernel)

private def cells55 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (12,9,12), (12,10,11), (12,11,11)]
private theorem ready55 : Ready 55 := ready_of_check (table:=cells55) (by decide +kernel)

theorem block48 (s : Nat) (lo : 48≤s) (hi : s<56) : Ready s := by
  have which : s=48 ∨ s=49 ∨ s=50 ∨ s=51 ∨ s=52 ∨ s=53 ∨ s=54 ∨ s=55 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ready48
  · exact ready49
  · exact ready50
  · exact ready51
  · exact ready52
  · exact ready53
  · exact ready54
  · exact ready55
end Erdos556External.C24PathBook
