module
import all C20PathBook

namespace Erdos556External.C20PathBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private def cells40 : Array (Nat×Nat×Nat) := #[(9,8,9), (9,8,9), (9,9,9), (9,10,9)]
private theorem ready40 : Ready 40 := ready_of_check (table:=cells40) (by decide +kernel)

private def cells41 : Array (Nat×Nat×Nat) := #[(9,8,9), (9,8,9), (9,9,9), (9,10,9)]
private theorem ready41 : Ready 41 := ready_of_check (table:=cells41) (by decide +kernel)

private def cells42 : Array (Nat×Nat×Nat) := #[(9,8,9), (9,8,9), (9,9,9), (9,10,9)]
private theorem ready42 : Ready 42 := ready_of_check (table:=cells42) (by decide +kernel)

private def cells43 : Array (Nat×Nat×Nat) := #[(9,8,9), (9,8,9), (9,9,9), (9,10,9)]
private theorem ready43 : Ready 43 := ready_of_check (table:=cells43) (by decide +kernel)

private def cells44 : Array (Nat×Nat×Nat) := #[(9,8,9), (9,8,9), (9,9,9), (9,10,9)]
private theorem ready44 : Ready 44 := ready_of_check (table:=cells44) (by decide +kernel)

private def cells45 : Array (Nat×Nat×Nat) := #[(9,8,9), (9,8,9), (10,8,9), (10,9,9)]
private theorem ready45 : Ready 45 := ready_of_check (table:=cells45) (by decide +kernel)

private def cells46 : Array (Nat×Nat×Nat) := #[(9,8,9), (9,8,9), (10,8,9), (10,9,9)]
private theorem ready46 : Ready 46 := ready_of_check (table:=cells46) (by decide +kernel)

private def cells47 : Array (Nat×Nat×Nat) := #[(9,8,9), (9,8,9), (10,8,9), (10,9,9)]
private theorem ready47 : Ready 47 := ready_of_check (table:=cells47) (by decide +kernel)

theorem block40 (s : Nat) (lo : 40≤s) (hi : s<48) : Ready s := by
  have which : s=40 ∨ s=41 ∨ s=42 ∨ s=43 ∨ s=44 ∨ s=45 ∨ s=46 ∨ s=47 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ready40
  · exact ready41
  · exact ready42
  · exact ready43
  · exact ready44
  · exact ready45
  · exact ready46
  · exact ready47
end Erdos556External.C20PathBook
