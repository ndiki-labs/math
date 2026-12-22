module
import all C26PathBook

namespace Erdos556External.C26PathBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private def cells52 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (12,9,12), (12,10,12), (12,11,12), (12,12,12), (12,13,12)]
private theorem ready52 : Ready 52 := ready_of_check (table:=cells52) (by decide +kernel)

private def cells53 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (12,9,12), (12,10,12), (12,11,12), (12,12,12), (12,13,12)]
private theorem ready53 : Ready 53 := ready_of_check (table:=cells53) (by decide +kernel)

private def cells54 : Array (Nat×Nat×Nat) := #[(0,0,0), (11,8,11), (11,9,11), (11,10,11), (11,11,11), (11,12,11), (11,13,11), (11,14,11)]
private theorem ready54 : Ready 54 := ready_of_check (table:=cells54) (by decide +kernel)

private def cells55 : Array (Nat×Nat×Nat) := #[(0,0,0), (11,8,11), (12,8,12), (12,9,12), (12,10,12), (12,11,12), (12,12,12), (12,13,12)]
private theorem ready55 : Ready 55 := ready_of_check (table:=cells55) (by decide +kernel)

private def cells56 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,12), (14,9,12), (14,10,12), (14,11,12)]
private theorem ready56 : Ready 56 := ready_of_check (table:=cells56) (by decide +kernel)

private def cells57 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (12,9,12), (12,10,12), (12,11,12), (12,12,12), (12,13,12)]
private theorem ready57 : Ready 57 := ready_of_check (table:=cells57) (by decide +kernel)

private def cells58 : Array (Nat×Nat×Nat) := #[(0,0,0), (0,0,0), (11,9,11), (11,10,11), (11,11,11), (11,12,11), (11,13,11), (11,14,11)]
private theorem ready58 : Ready 58 := ready_of_check (table:=cells58) (by decide +kernel)

private def cells59 : Array (Nat×Nat×Nat) := #[(0,0,0), (0,0,0), (12,8,12), (12,9,12), (12,10,12), (12,11,12), (12,12,12), (12,13,12)]
private theorem ready59 : Ready 59 := ready_of_check (table:=cells59) (by decide +kernel)

theorem block52 (s : Nat) (lo : 52≤s) (hi : s<60) : Ready s := by
  have which : s=52 ∨ s=53 ∨ s=54 ∨ s=55 ∨ s=56 ∨ s=57 ∨ s=58 ∨ s=59 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ready52
  · exact ready53
  · exact ready54
  · exact ready55
  · exact ready56
  · exact ready57
  · exact ready58
  · exact ready59
end Erdos556External.C26PathBook
