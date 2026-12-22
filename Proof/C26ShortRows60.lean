module
import all C26ShortBook

namespace Erdos556External.C26ShortBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private def cells60 : Array (Nat×Nat) := #[(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (2,3), (5,1), (5,1)]
private theorem ready60 : Ready 60 := sound (table:=cells60) (by decide +kernel)
private def cells61 : Array (Nat×Nat) := #[(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (2,3), (2,3), (5,1), (5,1)]
private theorem ready61 : Ready 61 := sound (table:=cells61) (by decide +kernel)
private def cells62 : Array (Nat×Nat) := #[(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (2,3), (2,4), (2,3), (5,1), (5,1)]
private theorem ready62 : Ready 62 := sound (table:=cells62) (by decide +kernel)
private def cells63 : Array (Nat×Nat) := #[(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (2,3), (2,3), (2,4), (2,4), (5,1), (5,1)]
private theorem ready63 : Ready 63 := sound (table:=cells63) (by decide +kernel)
private def cells64 : Array (Nat×Nat) := #[(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (2,3), (2,4), (2,3), (2,4), (2,4), (5,2), (5,1)]
private theorem ready64 : Ready 64 := sound (table:=cells64) (by decide +kernel)
private def cells65 : Array (Nat×Nat) := #[(0,0), (0,0), (0,0), (0,0), (0,0), (2,3), (2,3), (2,4), (2,4), (2,4), (2,4), (5,2), (5,2)]
private theorem ready65 : Ready 65 := sound (table:=cells65) (by decide +kernel)
private def cells66 : Array (Nat×Nat) := #[(0,0), (0,0), (0,0), (0,0), (2,3), (2,4), (2,3), (2,4), (2,4), (2,4), (2,4), (5,2), (5,2)]
private theorem ready66 : Ready 66 := sound (table:=cells66) (by decide +kernel)
private def cells67 : Array (Nat×Nat) := #[(0,0), (0,0), (0,0), (2,3), (2,3), (2,4), (2,4), (2,4), (2,4), (2,4), (2,4), (5,2), (5,2)]
private theorem ready67 : Ready 67 := sound (table:=cells67) (by decide +kernel)
theorem rows60 (s : Nat) (lo : 60≤s) (hi : s<68) : Ready s := by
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
end Erdos556External.C26ShortBook
