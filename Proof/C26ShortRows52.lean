module
import all C26ShortBook

namespace Erdos556External.C26ShortBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private def cells52 : Array (Nat×Nat) := #[(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
private theorem ready52 : Ready 52 := sound (table:=cells52) (by decide +kernel)
private def cells53 : Array (Nat×Nat) := #[(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
private theorem ready53 : Ready 53 := sound (table:=cells53) (by decide +kernel)
private def cells54 : Array (Nat×Nat) := #[(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
private theorem ready54 : Ready 54 := sound (table:=cells54) (by decide +kernel)
private def cells55 : Array (Nat×Nat) := #[(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
private theorem ready55 : Ready 55 := sound (table:=cells55) (by decide +kernel)
private def cells56 : Array (Nat×Nat) := #[(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (2,3), (5,1), (5,1)]
private theorem ready56 : Ready 56 := sound (table:=cells56) (by decide +kernel)
private def cells57 : Array (Nat×Nat) := #[(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
private theorem ready57 : Ready 57 := sound (table:=cells57) (by decide +kernel)
private def cells58 : Array (Nat×Nat) := #[(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
private theorem ready58 : Ready 58 := sound (table:=cells58) (by decide +kernel)
private def cells59 : Array (Nat×Nat) := #[(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
private theorem ready59 : Ready 59 := sound (table:=cells59) (by decide +kernel)
theorem rows52 (s : Nat) (lo : 52≤s) (hi : s<60) : Ready s := by
  have which : s=52 ∨ s=53 ∨ s=54 ∨ s=55 ∨ s=56 ∨ s=57 ∨ s=58 ∨ s=59 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ready52
  · exact ready53
  · exact ready54
  · exact ready55
  · exact ready56
  · exact ready57
  · exact ready58
  · exact ready59
end Erdos556External.C26ShortBook
