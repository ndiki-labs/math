module
import all Erdos556External.Range209OddFinite209Rows104
import all Erdos556External.Range209OddFinite209Rows105
import all Erdos556External.Range209OddFinite209Rows106
import all Erdos556External.Range209OddFinite209Rows107
import all Erdos556External.Range209OddFinite209Rows108
import all Erdos556External.Range209OddFinite209Rows109
import all Erdos556External.Range209OddFinite209Rows110
import all Erdos556.RamseyBridge
import all Erdos556External.Range209Odd104Ramsey

/-! Christian Hissibini, private. Exact separator checks for the seven
odd lengths from 209 to 221, consumed on the original colourings. -/
namespace Erdos556External.OddRange209

open Erdos556
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def row (m : Nat) : Bool :=
  Odd104TwoCutCertificate.verify m && Range209Odd104TripleCertificate.verify m

private theorem checked_104 : row 104=true := Range209OddFinite209Rows104.checked
private theorem checked_105 : row 105=true := Range209OddFinite209Rows105.checked
private theorem checked_106 : row 106=true := Range209OddFinite209Rows106.checked
private theorem checked_107 : row 107=true := Range209OddFinite209Rows107.checked
private theorem checked_108 : row 108=true := Range209OddFinite209Rows108.checked
private theorem checked_109 : row 109=true := Range209OddFinite209Rows109.checked
private theorem checked_110 : row 110=true := Range209OddFinite209Rows110.checked

private theorem checked (m : Nat) (lower : 104≤m) (upper : m≤110) : row m=true := by
  have cases : m=104 ∨ m=105 ∨ m=106 ∨ m=107 ∨ m=108 ∨ m=109 ∨ m=110 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked_104
  · exact checked_105
  · exact checked_106
  · exact checked_107
  · exact checked_108
  · exact checked_109
  · exact checked_110

theorem annexA_extension (n : Nat) (lower : 209≤n) (upper : n≤221) (odd : n%2=1) :
    AnnexA n (4*n-3) := by
  have rows := checked (n/2) (by omega) (by omega)
  have checks := Bool.and_eq_true_iff.mp rows
  exact Range209Odd104Ramsey.annexA_extension n lower upper odd checks.1 checks.2

theorem ramsey_extension (n : Nat) (lower : 209≤n) (upper : n≤221) (odd : n%2=1) :
    RamseyProperty n (4*n-3) :=
  (annexA_iff_ramseyProperty (by omega)).mp (annexA_extension n lower upper odd)

theorem least_order (n : Nat) (lower : 209≤n) (upper : n≤221) (odd : n%2=1) :
    ∃ r : Nat, IsCycleRamseyNumber n r ∧ r≤4*n-3 :=
  leastCycleRamseyOrder (ramsey_extension n lower upper odd)

#print axioms ramsey_extension
#print axioms annexA_extension
#print axioms least_order

end Erdos556External.OddRange209
