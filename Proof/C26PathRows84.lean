module
import all C26PathBook

namespace Erdos556External.C26PathBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private def cells84 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (14,9,14), (14,10,14), (14,11,14)]
private theorem ready84 : Ready 84 := ready_of_check (table:=cells84) (by decide +kernel)

private def cells85 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (14,9,14), (14,10,14), (14,11,14)]
private theorem ready85 : Ready 85 := ready_of_check (table:=cells85) (by decide +kernel)

private def cells86 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (14,9,14), (14,10,14), (14,11,14)]
private theorem ready86 : Ready 86 := ready_of_check (table:=cells86) (by decide +kernel)

private def cells87 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (14,9,14), (14,10,14), (14,11,14)]
private theorem ready87 : Ready 87 := ready_of_check (table:=cells87) (by decide +kernel)

private def cells88 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (14,9,14), (14,10,14), (14,11,14)]
private theorem ready88 : Ready 88 := ready_of_check (table:=cells88) (by decide +kernel)

private def cells89 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (14,9,14), (14,10,14), (14,11,14)]
private theorem ready89 : Ready 89 := ready_of_check (table:=cells89) (by decide +kernel)

private def cells90 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (14,9,14), (14,10,14), (14,11,14)]
private theorem ready90 : Ready 90 := ready_of_check (table:=cells90) (by decide +kernel)

private def cells91 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (14,9,14), (14,10,14), (14,11,14)]
private theorem ready91 : Ready 91 := ready_of_check (table:=cells91) (by decide +kernel)

theorem block84 (s : Nat) (lo : 84≤s) (hi : s<92) : Ready s := by
  have which : s=84 ∨ s=85 ∨ s=86 ∨ s=87 ∨ s=88 ∨ s=89 ∨ s=90 ∨ s=91 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ready84
  · exact ready85
  · exact ready86
  · exact ready87
  · exact ready88
  · exact ready89
  · exact ready90
  · exact ready91
end Erdos556External.C26PathBook
