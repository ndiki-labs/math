module
import all C26PathBook

namespace Erdos556External.C26PathBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private def cells68 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,13), (14,9,13), (14,10,13), (14,11,13)]
private theorem ready68 : Ready 68 := ready_of_check (table:=cells68) (by decide +kernel)

private def cells69 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,13), (14,9,13), (14,10,13), (14,11,13)]
private theorem ready69 : Ready 69 := ready_of_check (table:=cells69) (by decide +kernel)

private def cells70 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,13), (14,9,13), (14,10,13), (14,11,13)]
private theorem ready70 : Ready 70 := ready_of_check (table:=cells70) (by decide +kernel)

private def cells71 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,13), (14,9,13), (14,10,13), (14,11,13)]
private theorem ready71 : Ready 71 := ready_of_check (table:=cells71) (by decide +kernel)

private def cells72 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,13), (14,9,13), (14,10,13), (14,11,13)]
private theorem ready72 : Ready 72 := ready_of_check (table:=cells72) (by decide +kernel)

private def cells73 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,13), (14,9,13), (14,10,13), (14,11,13)]
private theorem ready73 : Ready 73 := ready_of_check (table:=cells73) (by decide +kernel)

private def cells74 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (14,9,14), (14,10,14), (14,11,14)]
private theorem ready74 : Ready 74 := ready_of_check (table:=cells74) (by decide +kernel)

private def cells75 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (14,9,14), (14,10,14), (14,11,14)]
private theorem ready75 : Ready 75 := ready_of_check (table:=cells75) (by decide +kernel)

theorem block68 (s : Nat) (lo : 68≤s) (hi : s<76) : Ready s := by
  have which : s=68 ∨ s=69 ∨ s=70 ∨ s=71 ∨ s=72 ∨ s=73 ∨ s=74 ∨ s=75 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ready68
  · exact ready69
  · exact ready70
  · exact ready71
  · exact ready72
  · exact ready73
  · exact ready74
  · exact ready75
end Erdos556External.C26PathBook
