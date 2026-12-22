module
import all Erdos556External.OddFinite175Rows87
import all Erdos556External.OddFinite175Rows88
import all Erdos556External.OddFinite175Rows89
import all Erdos556External.OddFinite175Rows90
import all Erdos556External.OddFinite175Rows91
import all Erdos556External.OddFinite175Rows92
import all Erdos556External.OddFinite175Rows93
import all Erdos556External.OddFinite175Rows94
import all Erdos556.RamseyBridge
import all Erdos556External.Odd087Ramsey

/-! Christian Hissibini, private. Exact separator checks for the eight
odd lengths from 175 to 189, consumed on the original colourings. -/
namespace Erdos556External.OddRange175

open Erdos556
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def row (m : Nat) : Bool :=
  Odd087TwoCutCertificate.verify m && Odd104TripleCertificate.verify_at m 11

private theorem checked_87 : row 87=true := OddFinite175Rows87.checked
private theorem checked_88 : row 88=true := OddFinite175Rows88.checked
private theorem checked_89 : row 89=true := OddFinite175Rows89.checked
private theorem checked_90 : row 90=true := OddFinite175Rows90.checked
private theorem checked_91 : row 91=true := OddFinite175Rows91.checked
private theorem checked_92 : row 92=true := OddFinite175Rows92.checked
private theorem checked_93 : row 93=true := OddFinite175Rows93.checked
private theorem checked_94 : row 94=true := OddFinite175Rows94.checked

private theorem checked (m : Nat) (lower : 87≤m) (upper : m≤94) : row m=true := by
  have cases : m=87 ∨ m=88 ∨ m=89 ∨ m=90 ∨ m=91 ∨ m=92 ∨ m=93 ∨ m=94 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked_87
  · exact checked_88
  · exact checked_89
  · exact checked_90
  · exact checked_91
  · exact checked_92
  · exact checked_93
  · exact checked_94

theorem annexA_extension (n : Nat) (lower : 175≤n) (upper : n≤189) (odd : n%2=1) :
    AnnexA n (4*n-3) := by
  have rows := checked (n/2) (by omega) (by omega)
  have checks := Bool.and_eq_true_iff.mp rows
  exact Odd087Ramsey.annexA_extension n lower upper odd checks.1 checks.2

theorem ramsey_extension (n : Nat) (lower : 175≤n) (upper : n≤189) (odd : n%2=1) :
    RamseyProperty n (4*n-3) :=
  (annexA_iff_ramseyProperty (by omega)).mp (annexA_extension n lower upper odd)

theorem least_order (n : Nat) (lower : 175≤n) (upper : n≤189) (odd : n%2=1) :
    ∃ r : Nat, IsCycleRamseyNumber n r ∧ r≤4*n-3 :=
  leastCycleRamseyOrder (ramsey_extension n lower upper odd)

#print axioms ramsey_extension
#print axioms annexA_extension
#print axioms least_order

end Erdos556External.OddRange175
