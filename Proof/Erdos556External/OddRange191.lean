module
import all Erdos556External.OddFinite175Rows95
import all Erdos556External.OddFinite175Rows96
import all Erdos556External.OddFinite175Rows97
import all Erdos556External.OddFinite175Rows98
import all Erdos556External.OddFinite175Rows99
import all Erdos556External.OddFinite175Rows100
import all Erdos556External.OddFinite175Rows101
import all Erdos556External.OddFinite175Rows102
import all Erdos556External.OddFinite175Rows103
import all Erdos556.RamseyBridge
import all Erdos556External.Odd095Ramsey

/-! Christian Hissibini, private. Exact separator checks for the nine
odd lengths from 191 to 207, consumed on the original colourings. -/
namespace Erdos556External.OddRange191

open Erdos556
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def row (m : Nat) : Bool :=
  Odd095TwoCutCertificate.verify m && Odd104TripleCertificate.verify_at m 12

private theorem checked_95 : row 95=true := OddFinite175Rows95.checked
private theorem checked_96 : row 96=true := OddFinite175Rows96.checked
private theorem checked_97 : row 97=true := OddFinite175Rows97.checked
private theorem checked_98 : row 98=true := OddFinite175Rows98.checked
private theorem checked_99 : row 99=true := OddFinite175Rows99.checked
private theorem checked_100 : row 100=true := OddFinite175Rows100.checked
private theorem checked_101 : row 101=true := OddFinite175Rows101.checked
private theorem checked_102 : row 102=true := OddFinite175Rows102.checked
private theorem checked_103 : row 103=true := OddFinite175Rows103.checked

private theorem checked (m : Nat) (lower : 95≤m) (upper : m≤103) : row m=true := by
  have cases : m=95 ∨ m=96 ∨ m=97 ∨ m=98 ∨ m=99 ∨ m=100 ∨ m=101 ∨ m=102 ∨ m=103 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked_95
  · exact checked_96
  · exact checked_97
  · exact checked_98
  · exact checked_99
  · exact checked_100
  · exact checked_101
  · exact checked_102
  · exact checked_103

theorem annexA_extension (n : Nat) (lower : 191≤n) (upper : n≤207) (odd : n%2=1) :
    AnnexA n (4*n-3) := by
  have rows := checked (n/2) (by omega) (by omega)
  have checks := Bool.and_eq_true_iff.mp rows
  exact Odd095Ramsey.annexA_extension n lower upper odd checks.1 checks.2

theorem ramsey_extension (n : Nat) (lower : 191≤n) (upper : n≤207) (odd : n%2=1) :
    RamseyProperty n (4*n-3) :=
  (annexA_iff_ramseyProperty (by omega)).mp (annexA_extension n lower upper odd)

theorem least_order (n : Nat) (lower : 191≤n) (upper : n≤207) (odd : n%2=1) :
    ∃ r : Nat, IsCycleRamseyNumber n r ∧ r≤4*n-3 :=
  leastCycleRamseyOrder (ramsey_extension n lower upper odd)

#print axioms ramsey_extension
#print axioms annexA_extension
#print axioms least_order

end Erdos556External.OddRange191
