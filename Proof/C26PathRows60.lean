module
import all C26PathBook

namespace Erdos556External.C26PathBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private def cells60 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,13), (14,9,13), (14,10,13), (14,11,13)]
private theorem ready60 : Ready 60 := ready_of_check (table:=cells60) (by decide +kernel)

private def cells61 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,13), (14,9,13), (14,10,13), (14,11,13)]
private theorem ready61 : Ready 61 := ready_of_check (table:=cells61) (by decide +kernel)

private def cells62 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,13), (14,9,13), (14,10,13), (14,11,13)]
private theorem ready62 : Ready 62 := ready_of_check (table:=cells62) (by decide +kernel)

private def cells63 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,13), (14,9,13), (14,10,13), (14,11,13)]
private theorem ready63 : Ready 63 := ready_of_check (table:=cells63) (by decide +kernel)

private def cells64 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,13), (14,9,13), (14,10,13), (14,11,13)]
private theorem ready64 : Ready 64 := ready_of_check (table:=cells64) (by decide +kernel)

private def cells65 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,13), (14,9,13), (14,10,13), (14,11,13)]
private theorem ready65 : Ready 65 := ready_of_check (table:=cells65) (by decide +kernel)

private def cells66 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,13), (14,9,13), (14,10,13), (14,11,13)]
private theorem ready66 : Ready 66 := ready_of_check (table:=cells66) (by decide +kernel)

private def cells67 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,13), (14,9,13), (14,10,13), (14,11,13)]
private theorem ready67 : Ready 67 := ready_of_check (table:=cells67) (by decide +kernel)

theorem block60 (s : Nat) (lo : 60≤s) (hi : s<68) : Ready s := by
  have which : s=60 ∨ s=61 ∨ s=62 ∨ s=63 ∨ s=64 ∨ s=65 ∨ s=66 ∨ s=67 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ready60
  · exact ready61
  · exact ready62
  · exact ready63
  · exact ready64
  · exact ready65
  · exact ready66
  · exact ready67
end Erdos556External.C26PathBook
