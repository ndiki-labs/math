module
import all C24ShortBook

namespace Erdos556External.C24ShortBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private def cells48 : Array (Nat×Nat) := #[(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
private theorem ready48 : Ready 48 := sound (table:=cells48) (by decide +kernel)
private def cells49 : Array (Nat×Nat) := #[(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0)]
private theorem ready49 : Ready 49 := sound (table:=cells49) (by decide +kernel)
private def cells50 : Array (Nat×Nat) := #[(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (4,0)]
private theorem ready50 : Ready 50 := sound (table:=cells50) (by decide +kernel)
private def cells51 : Array (Nat×Nat) := #[(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (2,1), (4,0)]
private theorem ready51 : Ready 51 := sound (table:=cells51) (by decide +kernel)
private def cells52 : Array (Nat×Nat) := #[(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (2,2), (2,1), (4,0)]
private theorem ready52 : Ready 52 := sound (table:=cells52) (by decide +kernel)
private def cells53 : Array (Nat×Nat) := #[(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (2,3), (2,2), (2,1), (4,0)]
private theorem ready53 : Ready 53 := sound (table:=cells53) (by decide +kernel)
private def cells54 : Array (Nat×Nat) := #[(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (2,4), (2,3), (2,2), (2,1), (4,0)]
private theorem ready54 : Ready 54 := sound (table:=cells54) (by decide +kernel)
private def cells55 : Array (Nat×Nat) := #[(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (2,5), (2,4), (2,3), (2,2), (2,1), (4,0)]
private theorem ready55 : Ready 55 := sound (table:=cells55) (by decide +kernel)
theorem rows48 (s : Nat) (lo : 48≤s) (hi : s<56) : Ready s := by
  have which : s=48 ∨ s=49 ∨ s=50 ∨ s=51 ∨ s=52 ∨ s=53 ∨ s=54 ∨ s=55 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ready48
  · exact ready49
  · exact ready50
  · exact ready51
  · exact ready52
  · exact ready53
  · exact ready54
  · exact ready55
#print axioms rows48
end Erdos556External.C24ShortBook
