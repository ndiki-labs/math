module
import all C28PathBook

namespace Erdos556External.C28PathBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private def cells64 : Array (Nat×Nat×Nat) := #[(0,0,0), (11,8,11), (12,8,12), (13,8,13), (13,9,13), (13,10,13), (13,11,13), (13,12,13), (13,13,13), (13,14,13)]
private theorem ready64 : Ready 64 := ready_of_check (table:=cells64) (by decide +kernel)

private def cells65 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (14,9,14), (14,10,14), (14,11,14), (14,12,14), (14,13,14)]
private theorem ready65 : Ready 65 := ready_of_check (table:=cells65) (by decide +kernel)

private def cells66 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (14,9,14), (14,10,14), (14,11,14), (14,12,14), (14,13,14)]
private theorem ready66 : Ready 66 := ready_of_check (table:=cells66) (by decide +kernel)

private def cells67 : Array (Nat×Nat×Nat) := #[(0,0,0), (0,0,0), (12,8,12), (13,8,13), (13,9,13), (13,10,13), (13,11,13), (13,12,13), (13,13,13), (13,14,13)]
private theorem ready67 : Ready 67 := ready_of_check (table:=cells67) (by decide +kernel)

private def cells68 : Array (Nat×Nat×Nat) := #[(0,0,0), (11,8,11), (12,8,12), (13,8,13), (13,9,13), (13,10,13), (13,11,13), (13,12,13), (13,13,13), (13,14,13)]
private theorem ready68 : Ready 68 := ready_of_check (table:=cells68) (by decide +kernel)

private def cells69 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (14,9,14), (14,10,14), (14,11,14), (14,12,14), (14,13,14)]
private theorem ready69 : Ready 69 := ready_of_check (table:=cells69) (by decide +kernel)

private def cells70 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15), (16,8,15), (16,9,15), (16,10,14), (16,11,14)]
private theorem ready70 : Ready 70 := ready_of_check (table:=cells70) (by decide +kernel)

private def cells71 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15), (16,8,15), (16,9,15), (16,10,14), (16,11,14)]
private theorem ready71 : Ready 71 := ready_of_check (table:=cells71) (by decide +kernel)

theorem block64 (s : Nat) (lo : 64≤s) (hi : s<72) : Ready s := by
  have which : s=64 ∨ s=65 ∨ s=66 ∨ s=67 ∨ s=68 ∨ s=69 ∨ s=70 ∨ s=71 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ready64
  · exact ready65
  · exact ready66
  · exact ready67
  · exact ready68
  · exact ready69
  · exact ready70
  · exact ready71
end Erdos556External.C28PathBook
