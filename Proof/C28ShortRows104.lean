module
import all C28ShortBook

namespace Erdos556External.C28ShortBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private def cells104 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,4), (2,4), (2,4)]
private theorem ready104 : Ready 104 := sound (table:=cells104) (by decide +kernel)
private def cells105 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,4), (2,4), (2,4)]
private theorem ready105 : Ready 105 := sound (table:=cells105) (by decide +kernel)
private def cells106 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,4), (2,4), (2,4)]
private theorem ready106 : Ready 106 := sound (table:=cells106) (by decide +kernel)
private def cells107 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,4), (2,4), (2,4)]
private theorem ready107 : Ready 107 := sound (table:=cells107) (by decide +kernel)
private def cells108 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,4), (2,4), (2,4)]
private theorem ready108 : Ready 108 := sound (table:=cells108) (by decide +kernel)
private def cells109 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,4), (2,4), (2,4)]
private theorem ready109 : Ready 109 := sound (table:=cells109) (by decide +kernel)
theorem rows104 (s : Nat) (lo : 104≤s) (hi : s<110) : Ready s := by
  have which : s=104 ∨ s=105 ∨ s=106 ∨ s=107 ∨ s=108 ∨ s=109 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ready104
  · exact ready105
  · exact ready106
  · exact ready107
  · exact ready108
  · exact ready109
end Erdos556External.C28ShortBook
