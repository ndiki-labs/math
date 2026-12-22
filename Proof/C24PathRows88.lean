module
import all C24PathBook

namespace Erdos556External.C24PathBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private def cells88 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15)]
private theorem ready88 : Ready 88 := ready_of_check (table:=cells88) (by decide +kernel)

private def cells89 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (13,9,13), (13,10,13)]
private theorem ready89 : Ready 89 := ready_of_check (table:=cells89) (by decide +kernel)

private def cells90 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (13,9,13), (13,10,13)]
private theorem ready90 : Ready 90 := ready_of_check (table:=cells90) (by decide +kernel)

private def cells91 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15)]
private theorem ready91 : Ready 91 := ready_of_check (table:=cells91) (by decide +kernel)

private def cells92 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (14,8,14), (15,8,15)]
private theorem ready92 : Ready 92 := ready_of_check (table:=cells92) (by decide +kernel)

private def cells93 : Array (Nat×Nat×Nat) := #[(10,8,10), (11,8,11), (12,8,12), (13,8,13), (13,9,13), (13,10,13)]
private theorem ready93 : Ready 93 := ready_of_check (table:=cells93) (by decide +kernel)

theorem block88 (s : Nat) (lo : 88≤s) (hi : s<94) : Ready s := by
  have which : s=88 ∨ s=89 ∨ s=90 ∨ s=91 ∨ s=92 ∨ s=93 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ready88
  · exact ready89
  · exact ready90
  · exact ready91
  · exact ready92
  · exact ready93
end Erdos556External.C24PathBook
