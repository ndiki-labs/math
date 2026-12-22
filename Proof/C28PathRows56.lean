module
import all C28PathBook

namespace Erdos556External.C28PathBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private def cells56 : Array (Nat×Nat×Nat) := #[(0,0,0), (11,8,11), (12,8,12), (13,8,13), (13,9,13), (13,10,13), (13,11,13), (13,12,13), (13,13,12), (13,14,12)]
private theorem ready56 : Ready 56 := ready_of_check (table:=cells56) (by decide +kernel)

private def cells57 : Array (Nat×Nat×Nat) := #[(0,0,0), (0,0,0), (12,8,12), (12,9,12), (12,10,12), (12,11,12), (12,12,12), (12,13,12), (12,14,12), (12,15,12)]
private theorem ready57 : Ready 57 := ready_of_check (table:=cells57) (by decide +kernel)

private def cells58 : Array (Nat×Nat×Nat) := #[(0,0,0), (0,0,0), (12,8,12), (13,8,13), (13,9,13), (13,10,13), (13,11,13), (13,12,13), (13,13,13), (13,14,13)]
private theorem ready58 : Ready 58 := ready_of_check (table:=cells58) (by decide +kernel)

private def cells59 : Array (Nat×Nat×Nat) := #[(0,0,0), (0,0,0), (12,8,12), (13,8,13), (13,9,13), (13,10,13), (13,11,13), (13,12,13), (13,13,13), (13,14,13)]
private theorem ready59 : Ready 59 := ready_of_check (table:=cells59) (by decide +kernel)

private def cells60 : Array (Nat×Nat×Nat) := #[(0,0,0), (11,8,11), (12,8,12), (13,8,13), (13,9,13), (13,10,13), (13,11,13), (13,12,13), (13,13,13), (13,14,13)]
private theorem ready60 : Ready 60 := ready_of_check (table:=cells60) (by decide +kernel)

private def cells61 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (14,9,14), (14,10,14), (14,11,14), (14,12,13), (14,13,13)]
private theorem ready61 : Ready 61 := ready_of_check (table:=cells61) (by decide +kernel)

private def cells62 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (14,9,14), (14,10,14), (14,11,14), (14,12,13), (14,13,13)]
private theorem ready62 : Ready 62 := ready_of_check (table:=cells62) (by decide +kernel)

private def cells63 : Array (Nat×Nat×Nat) := #[(0,0,0), (0,0,0), (12,8,12), (13,8,13), (13,9,13), (13,10,13), (13,11,13), (13,12,13), (13,13,13), (13,14,13)]
private theorem ready63 : Ready 63 := ready_of_check (table:=cells63) (by decide +kernel)

theorem block56 (s : Nat) (lo : 56≤s) (hi : s<64) : Ready s := by
  have which : s=56 ∨ s=57 ∨ s=58 ∨ s=59 ∨ s=60 ∨ s=61 ∨ s=62 ∨ s=63 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ready56
  · exact ready57
  · exact ready58
  · exact ready59
  · exact ready60
  · exact ready61
  · exact ready62
  · exact ready63
end Erdos556External.C28PathBook
