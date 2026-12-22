module
import all C24ShortBook

namespace Erdos556External.C24ShortBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private def cells64 : Array (Nat×Nat) := #[(2,12), (2,11), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,4), (2,3), (2,2), (3,0), (4,0)]
private theorem ready64 : Ready 64 := sound (table:=cells64) (by decide +kernel)
private def cells65 : Array (Nat×Nat) := #[(2,12), (2,11), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,4), (2,3), (2,2), (3,0), (4,0)]
private theorem ready65 : Ready 65 := sound (table:=cells65) (by decide +kernel)
private def cells66 : Array (Nat×Nat) := #[(2,13), (2,12), (2,11), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,4), (2,3), (2,2), (3,0)]
private theorem ready66 : Ready 66 := sound (table:=cells66) (by decide +kernel)
private def cells67 : Array (Nat×Nat) := #[(2,13), (2,12), (2,11), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,4), (2,3), (2,2), (3,0)]
private theorem ready67 : Ready 67 := sound (table:=cells67) (by decide +kernel)
private def cells68 : Array (Nat×Nat) := #[(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (2,9), (2,8), (2,7), (2,6), (2,5), (2,4), (2,3)]
private theorem ready68 : Ready 68 := sound (table:=cells68) (by decide +kernel)
private def cells69 : Array (Nat×Nat) := #[(2,13), (2,12), (2,11), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,4), (2,3), (2,2), (3,0)]
private theorem ready69 : Ready 69 := sound (table:=cells69) (by decide +kernel)
private def cells70 : Array (Nat×Nat) := #[(2,14), (2,13), (2,12), (2,11), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,4), (2,3), (2,2)]
private theorem ready70 : Ready 70 := sound (table:=cells70) (by decide +kernel)
private def cells71 : Array (Nat×Nat) := #[(2,14), (2,13), (2,12), (2,11), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,4), (2,3), (2,2)]
private theorem ready71 : Ready 71 := sound (table:=cells71) (by decide +kernel)
theorem rows64 (s : Nat) (lo : 64≤s) (hi : s<72) : Ready s := by
  have which : s=64 ∨ s=65 ∨ s=66 ∨ s=67 ∨ s=68 ∨ s=69 ∨ s=70 ∨ s=71 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ready64
  · exact ready65
  · exact ready66
  · exact ready67
  · exact ready68
  · exact ready69
  · exact ready70
  · exact ready71
#print axioms rows64
end Erdos556External.C24ShortBook
