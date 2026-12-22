module
import all C24ShortBook

namespace Erdos556External.C24ShortBook
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private def cells88 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,7), (2,6), (2,5)]
private theorem ready88 : Ready 88 := sound (table:=cells88) (by decide +kernel)
private def cells89 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,9), (2,8), (2,7), (2,6)]
private theorem ready89 : Ready 89 := sound (table:=cells89) (by decide +kernel)
private def cells90 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,10), (2,9), (2,8), (2,7)]
private theorem ready90 : Ready 90 := sound (table:=cells90) (by decide +kernel)
private def cells91 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,8), (2,7), (2,6)]
private theorem ready91 : Ready 91 := sound (table:=cells91) (by decide +kernel)
private def cells92 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,8), (2,7), (2,6)]
private theorem ready92 : Ready 92 := sound (table:=cells92) (by decide +kernel)
private def cells93 : Array (Nat×Nat) := #[(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,10), (2,9), (2,8), (2,7)]
private theorem ready93 : Ready 93 := sound (table:=cells93) (by decide +kernel)
theorem rows88 (s : Nat) (lo : 88≤s) (hi : s<94) : Ready s := by
  have which : s=88 ∨ s=89 ∨ s=90 ∨ s=91 ∨ s=92 ∨ s=93 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ready88
  · exact ready89
  · exact ready90
  · exact ready91
  · exact ready92
  · exact ready93
#print axioms rows88
end Erdos556External.C24ShortBook
