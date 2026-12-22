module
import all C26ShortBook

namespace Erdos556External.C26ShortBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private def cells76 : Array (Nat×Nat) := #[(2,3), (2,4), (2,4), (2,4), (2,4), (2,4), (2,4), (2,4), (2,4), (2,4), (2,4), (5,2), (5,2)]
private theorem ready76 : Ready 76 := sound (table:=cells76) (by decide +kernel)
private def cells77 : Array (Nat×Nat) := #[(2,4), (2,4), (2,4), (2,4), (2,4), (2,4), (2,4), (2,4), (2,4), (2,4), (2,4), (5,2), (5,2)]
private theorem ready77 : Ready 77 := sound (table:=cells77) (by decide +kernel)
private def cells78 : Array (Nat×Nat) := #[(2,3), (2,4), (2,3), (2,4), (2,4), (2,4), (2,4), (2,4), (2,4), (2,4), (2,4), (5,2), (5,2)]
private theorem ready78 : Ready 78 := sound (table:=cells78) (by decide +kernel)
private def cells79 : Array (Nat×Nat) := #[(2,3), (2,4), (2,4), (2,4), (2,4), (2,4), (2,4), (2,4), (2,4), (2,4), (2,4), (5,2), (5,2)]
private theorem ready79 : Ready 79 := sound (table:=cells79) (by decide +kernel)
private def cells80 : Array (Nat×Nat) := #[(2,3), (2,4), (2,4), (2,4), (2,4), (2,4), (2,4), (2,4), (2,4), (2,4), (2,4), (5,2), (5,2)]
private theorem ready80 : Ready 80 := sound (table:=cells80) (by decide +kernel)
private def cells81 : Array (Nat×Nat) := #[(2,4), (2,4), (2,4), (2,4), (2,4), (2,4), (2,4), (2,4), (2,4), (2,4), (2,4), (5,2), (5,2)]
private theorem ready81 : Ready 81 := sound (table:=cells81) (by decide +kernel)
private def cells82 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,4), (5,2), (5,2)]
private theorem ready82 : Ready 82 := sound (table:=cells82) (by decide +kernel)
private def cells83 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,4), (5,2), (5,2)]
private theorem ready83 : Ready 83 := sound (table:=cells83) (by decide +kernel)
theorem rows76 (s : Nat) (lo : 76≤s) (hi : s<84) : Ready s := by
  have which : s=76 ∨ s=77 ∨ s=78 ∨ s=79 ∨ s=80 ∨ s=81 ∨ s=82 ∨ s=83 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ready76
  · exact ready77
  · exact ready78
  · exact ready79
  · exact ready80
  · exact ready81
  · exact ready82
  · exact ready83
end Erdos556External.C26ShortBook
