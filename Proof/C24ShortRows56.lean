module
import all C24ShortBook

namespace Erdos556External.C24ShortBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private def cells56 : Array (Nat×Nat) := #[(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (2,6), (2,5), (2,4), (2,3), (2,2), (3,0), (4,0)]
private theorem ready56 : Ready 56 := sound (table:=cells56) (by decide +kernel)
private def cells57 : Array (Nat×Nat) := #[(0,0), (0,0), (0,0), (0,0), (0,0), (2,7), (2,6), (2,5), (2,4), (2,3), (2,2), (3,0), (4,0)]
private theorem ready57 : Ready 57 := sound (table:=cells57) (by decide +kernel)
private def cells58 : Array (Nat×Nat) := #[(0,0), (0,0), (0,0), (0,0), (2,8), (2,7), (2,6), (2,5), (2,4), (2,3), (2,2), (3,0), (4,0)]
private theorem ready58 : Ready 58 := sound (table:=cells58) (by decide +kernel)
private def cells59 : Array (Nat×Nat) := #[(0,0), (0,0), (0,0), (2,9), (2,8), (2,7), (2,6), (2,5), (2,4), (2,3), (2,2), (3,0), (4,0)]
private theorem ready59 : Ready 59 := sound (table:=cells59) (by decide +kernel)
private def cells60 : Array (Nat×Nat) := #[(0,0), (0,0), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,4), (2,3), (2,2), (3,0), (4,0)]
private theorem ready60 : Ready 60 := sound (table:=cells60) (by decide +kernel)
private def cells61 : Array (Nat×Nat) := #[(0,0), (2,11), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,4), (2,3), (2,2), (3,0), (4,0)]
private theorem ready61 : Ready 61 := sound (table:=cells61) (by decide +kernel)
private def cells62 : Array (Nat×Nat) := #[(2,12), (2,11), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,4), (2,3), (2,2), (3,0), (4,0)]
private theorem ready62 : Ready 62 := sound (table:=cells62) (by decide +kernel)
private def cells63 : Array (Nat×Nat) := #[(2,12), (2,11), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,4), (2,3), (2,2), (3,0), (4,0)]
private theorem ready63 : Ready 63 := sound (table:=cells63) (by decide +kernel)
theorem rows56 (s : Nat) (lo : 56≤s) (hi : s<64) : Ready s := by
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
#print axioms rows56
end Erdos556External.C24ShortBook
