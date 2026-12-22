module
import all C26ShortBook

namespace Erdos556External.C26ShortBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private def cells92 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,4), (2,5), (2,4)]
private theorem ready92 : Ready 92 := sound (table:=cells92) (by decide +kernel)
private def cells93 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,4), (5,2), (5,2)]
private theorem ready93 : Ready 93 := sound (table:=cells93) (by decide +kernel)
private def cells94 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,4), (5,2), (5,2)]
private theorem ready94 : Ready 94 := sound (table:=cells94) (by decide +kernel)
private def cells95 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,4), (2,4), (2,4)]
private theorem ready95 : Ready 95 := sound (table:=cells95) (by decide +kernel)
private def cells96 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,4), (2,4), (2,4)]
private theorem ready96 : Ready 96 := sound (table:=cells96) (by decide +kernel)
private def cells97 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,4), (5,2), (5,2)]
private theorem ready97 : Ready 97 := sound (table:=cells97) (by decide +kernel)
private def cells98 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,4), (5,2), (5,2)]
private theorem ready98 : Ready 98 := sound (table:=cells98) (by decide +kernel)
private def cells99 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,4), (2,4), (2,4)]
private theorem ready99 : Ready 99 := sound (table:=cells99) (by decide +kernel)
theorem rows92 (s : Nat) (lo : 92≤s) (hi : s<100) : Ready s := by
  have which : s=92 ∨ s=93 ∨ s=94 ∨ s=95 ∨ s=96 ∨ s=97 ∨ s=98 ∨ s=99 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ready92
  · exact ready93
  · exact ready94
  · exact ready95
  · exact ready96
  · exact ready97
  · exact ready98
  · exact ready99
end Erdos556External.C26ShortBook
