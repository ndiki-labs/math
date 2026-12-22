module
import all C24ShortBook

namespace Erdos556External.C24ShortBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private def cells80 : Array (Nat×Nat) := #[(2,16), (2,15), (2,14), (2,13), (2,12), (2,11), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,4)]
private theorem ready80 : Ready 80 := sound (table:=cells80) (by decide +kernel)
private def cells81 : Array (Nat×Nat) := #[(2,16), (2,15), (2,14), (2,13), (2,12), (2,11), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,4)]
private theorem ready81 : Ready 81 := sound (table:=cells81) (by decide +kernel)
private def cells82 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,8), (2,7), (2,6), (2,5)]
private theorem ready82 : Ready 82 := sound (table:=cells82) (by decide +kernel)
private def cells83 : Array (Nat×Nat) := #[(2,16), (2,15), (2,14), (2,13), (2,12), (2,11), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,4)]
private theorem ready83 : Ready 83 := sound (table:=cells83) (by decide +kernel)
private def cells84 : Array (Nat×Nat) := #[(2,16), (2,15), (2,14), (2,13), (2,12), (2,11), (2,10), (2,9), (2,8), (2,7), (2,6), (2,5), (2,4)]
private theorem ready84 : Ready 84 := sound (table:=cells84) (by decide +kernel)
private def cells85 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,8), (2,7), (2,6), (2,5)]
private theorem ready85 : Ready 85 := sound (table:=cells85) (by decide +kernel)
private def cells86 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,9), (2,8), (2,7), (2,6)]
private theorem ready86 : Ready 86 := sound (table:=cells86) (by decide +kernel)
private def cells87 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,7), (2,6), (2,5)]
private theorem ready87 : Ready 87 := sound (table:=cells87) (by decide +kernel)
theorem rows80 (s : Nat) (lo : 80≤s) (hi : s<88) : Ready s := by
  have which : s=80 ∨ s=81 ∨ s=82 ∨ s=83 ∨ s=84 ∨ s=85 ∨ s=86 ∨ s=87 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ready80
  · exact ready81
  · exact ready82
  · exact ready83
  · exact ready84
  · exact ready85
  · exact ready86
  · exact ready87
#print axioms rows80
end Erdos556External.C24ShortBook
