module
import all C26ShortBook

namespace Erdos556External.C26ShortBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private def cells84 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,4), (5,2), (5,2)]
private theorem ready84 : Ready 84 := sound (table:=cells84) (by decide +kernel)
private def cells85 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,4), (5,2), (5,2)]
private theorem ready85 : Ready 85 := sound (table:=cells85) (by decide +kernel)
private def cells86 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,4), (5,2), (5,2)]
private theorem ready86 : Ready 86 := sound (table:=cells86) (by decide +kernel)
private def cells87 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,4), (5,2), (5,2)]
private theorem ready87 : Ready 87 := sound (table:=cells87) (by decide +kernel)
private def cells88 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,4), (5,2), (5,2)]
private theorem ready88 : Ready 88 := sound (table:=cells88) (by decide +kernel)
private def cells89 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,4), (5,2), (5,2)]
private theorem ready89 : Ready 89 := sound (table:=cells89) (by decide +kernel)
private def cells90 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,4), (5,2), (5,2)]
private theorem ready90 : Ready 90 := sound (table:=cells90) (by decide +kernel)
private def cells91 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,4), (5,2), (5,2)]
private theorem ready91 : Ready 91 := sound (table:=cells91) (by decide +kernel)
theorem rows84 (s : Nat) (lo : 84≤s) (hi : s<92) : Ready s := by
  have which : s=84 ∨ s=85 ∨ s=86 ∨ s=87 ∨ s=88 ∨ s=89 ∨ s=90 ∨ s=91 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ready84
  · exact ready85
  · exact ready86
  · exact ready87
  · exact ready88
  · exact ready89
  · exact ready90
  · exact ready91
end Erdos556External.C26ShortBook
