module
import all C28PathBook

namespace Erdos556External.C28PathBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private def cells80 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15), (16,8,15), (16,9,15), (16,10,14), (16,11,14)]
private theorem ready80 : Ready 80 := ready_of_check (table:=cells80) (by decide +kernel)

private def cells81 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15), (16,8,15), (16,9,15), (16,10,14), (16,11,14)]
private theorem ready81 : Ready 81 := ready_of_check (table:=cells81) (by decide +kernel)

private def cells82 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15), (16,8,15), (16,9,15), (16,10,14), (16,11,14)]
private theorem ready82 : Ready 82 := ready_of_check (table:=cells82) (by decide +kernel)

private def cells83 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15), (16,8,16), (16,9,16), (16,10,15), (16,11,15)]
private theorem ready83 : Ready 83 := ready_of_check (table:=cells83) (by decide +kernel)

private def cells84 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15), (16,8,16), (16,9,16), (16,10,15), (16,11,15)]
private theorem ready84 : Ready 84 := ready_of_check (table:=cells84) (by decide +kernel)

private def cells85 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15), (16,8,16), (16,9,16), (16,10,15), (16,11,15)]
private theorem ready85 : Ready 85 := ready_of_check (table:=cells85) (by decide +kernel)

private def cells86 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15), (16,8,16), (16,9,16), (16,10,15), (16,11,15)]
private theorem ready86 : Ready 86 := ready_of_check (table:=cells86) (by decide +kernel)

private def cells87 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15), (16,8,16), (16,9,16), (16,10,16), (16,11,16)]
private theorem ready87 : Ready 87 := ready_of_check (table:=cells87) (by decide +kernel)

theorem block80 (s : Nat) (lo : 80≤s) (hi : s<88) : Ready s := by
  have which : s=80 ∨ s=81 ∨ s=82 ∨ s=83 ∨ s=84 ∨ s=85 ∨ s=86 ∨ s=87 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ready80
  · exact ready81
  · exact ready82
  · exact ready83
  · exact ready84
  · exact ready85
  · exact ready86
  · exact ready87
end Erdos556External.C28PathBook
