module
import all C24ShortBook

namespace Erdos556External.C24ShortBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private def cells72 : Array (Nat×Nat) := #[(2,14), (2,13), (2,12), (2,11), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,4), (2,3), (2,2)]
private theorem ready72 : Ready 72 := sound (table:=cells72) (by decide +kernel)
private def cells73 : Array (Nat×Nat) := #[(2,14), (2,13), (2,12), (2,11), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,4), (2,3), (2,2)]
private theorem ready73 : Ready 73 := sound (table:=cells73) (by decide +kernel)
private def cells74 : Array (Nat×Nat) := #[(2,15), (2,14), (2,13), (2,12), (2,11), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,4), (2,3)]
private theorem ready74 : Ready 74 := sound (table:=cells74) (by decide +kernel)
private def cells75 : Array (Nat×Nat) := #[(2,15), (2,14), (2,13), (2,12), (2,11), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,4), (2,3)]
private theorem ready75 : Ready 75 := sound (table:=cells75) (by decide +kernel)
private def cells76 : Array (Nat×Nat) := #[(2,15), (2,14), (2,13), (2,12), (2,11), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,4), (2,3)]
private theorem ready76 : Ready 76 := sound (table:=cells76) (by decide +kernel)
private def cells77 : Array (Nat×Nat) := #[(2,15), (2,14), (2,13), (2,12), (2,11), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,4), (2,3)]
private theorem ready77 : Ready 77 := sound (table:=cells77) (by decide +kernel)
private def cells78 : Array (Nat×Nat) := #[(2,16), (2,15), (2,14), (2,13), (2,12), (2,11), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,4)]
private theorem ready78 : Ready 78 := sound (table:=cells78) (by decide +kernel)
private def cells79 : Array (Nat×Nat) := #[(2,16), (2,15), (2,14), (2,13), (2,12), (2,11), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,4)]
private theorem ready79 : Ready 79 := sound (table:=cells79) (by decide +kernel)
theorem rows72 (s : Nat) (lo : 72≤s) (hi : s<80) : Ready s := by
  have which : s=72 ∨ s=73 ∨ s=74 ∨ s=75 ∨ s=76 ∨ s=77 ∨ s=78 ∨ s=79 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ready72
  · exact ready73
  · exact ready74
  · exact ready75
  · exact ready76
  · exact ready77
  · exact ready78
  · exact ready79
#print axioms rows72
end Erdos556External.C24ShortBook
