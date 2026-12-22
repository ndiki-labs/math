module
import all C28ShortBook

namespace Erdos556External.C28ShortBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private def cells96 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,4), (2,4), (2,4)]
private theorem ready96 : Ready 96 := sound (table:=cells96) (by decide +kernel)
private def cells97 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,4), (2,4), (2,4)]
private theorem ready97 : Ready 97 := sound (table:=cells97) (by decide +kernel)
private def cells98 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,4), (2,4), (2,4)]
private theorem ready98 : Ready 98 := sound (table:=cells98) (by decide +kernel)
private def cells99 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,4), (2,4), (2,4)]
private theorem ready99 : Ready 99 := sound (table:=cells99) (by decide +kernel)
private def cells100 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,4), (2,4), (2,4)]
private theorem ready100 : Ready 100 := sound (table:=cells100) (by decide +kernel)
private def cells101 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,4), (2,4), (2,4)]
private theorem ready101 : Ready 101 := sound (table:=cells101) (by decide +kernel)
private def cells102 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,4), (2,4), (2,4)]
private theorem ready102 : Ready 102 := sound (table:=cells102) (by decide +kernel)
private def cells103 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,4), (2,4), (2,4)]
private theorem ready103 : Ready 103 := sound (table:=cells103) (by decide +kernel)
theorem rows96 (s : Nat) (lo : 96≤s) (hi : s<104) : Ready s := by
  have which : s=96 ∨ s=97 ∨ s=98 ∨ s=99 ∨ s=100 ∨ s=101 ∨ s=102 ∨ s=103 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ready96
  · exact ready97
  · exact ready98
  · exact ready99
  · exact ready100
  · exact ready101
  · exact ready102
  · exact ready103
end Erdos556External.C28ShortBook
