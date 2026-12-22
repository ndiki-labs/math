module
import all Erdos556External.OddFinite225Rows112
import all Erdos556External.OddFinite225Rows113
import all Erdos556External.OddFinite225Rows114
import all Erdos556External.OddFinite225Rows115
import all Erdos556External.OddFinite225Rows116
import all Erdos556External.OddFinite225Rows117
import all Erdos556External.OddFinite225Rows118
import all Erdos556External.OddFinite225Rows119
import all Erdos556External.OddFinite225Rows120
import all Erdos556External.OddFinite225Rows121
import all Erdos556External.OddFinite225Rows122
import all Erdos556External.OddFinite225Rows123
import all Erdos556External.OddFinite225Rows124
import all Erdos556External.OddFinite225Rows125
import all Erdos556External.OddFinite225Rows126
import all Erdos556External.OddFinite225Rows127
import all Erdos556External.OddFiniteBand225

/-! Christian Hissibini, private. Instantiate the actual separator
checks used by the colour proofs of the 16 odd lengths. -/
namespace Erdos556External.OddFiniteBand225Checks

open Erdos556 OddFiniteBand225
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem checked_112 : through122 112=true := OddFinite225Rows112.checked
private theorem checked_113 : through122 113=true := OddFinite225Rows113.checked
private theorem checked_114 : through122 114=true := OddFinite225Rows114.checked
private theorem checked_115 : through122 115=true := OddFinite225Rows115.checked
private theorem checked_116 : through122 116=true := OddFinite225Rows116.checked
private theorem checked_117 : through122 117=true := OddFinite225Rows117.checked
private theorem checked_118 : through122 118=true := OddFinite225Rows118.checked
private theorem checked_119 : through122 119=true := OddFinite225Rows119.checked
private theorem checked_120 : through122 120=true := OddFinite225Rows120.checked
private theorem checked_121 : through122 121=true := OddFinite225Rows121.checked
private theorem checked_122 : through122 122=true := OddFinite225Rows122.checked

private theorem checked_first (m : Nat) (lower : 112≤m) (upper : m≤122) :
    through122 m=true := by
  have cases : m=112 ∨ m=113 ∨ m=114 ∨ m=115 ∨ m=116 ∨ m=117 ∨ m=118 ∨ m=119 ∨ m=120 ∨ m=121 ∨ m=122 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked_112
  · exact checked_113
  · exact checked_114
  · exact checked_115
  · exact checked_116
  · exact checked_117
  · exact checked_118
  · exact checked_119
  · exact checked_120
  · exact checked_121
  · exact checked_122

private theorem checked_123 : from123 123=true := OddFinite225Rows123.checked
private theorem checked_124 : from123 124=true := OddFinite225Rows124.checked
private theorem checked_125 : from123 125=true := OddFinite225Rows125.checked
private theorem checked_126 : from123 126=true := OddFinite225Rows126.checked
private theorem checked_127 : from123 127=true := OddFinite225Rows127.checked

private theorem checked_last (m : Nat) (lower : 123≤m) (upper : m≤127) :
    from123 m=true := by
  have cases : m=123 ∨ m=124 ∨ m=125 ∨ m=126 ∨ m=127 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · exact checked_123
  · exact checked_124
  · exact checked_125
  · exact checked_126
  · exact checked_127

theorem annexA_extension (n : Nat) (lower : 225≤n) (upper : n≤255) (odd : n%2=1) :
    AnnexA n (4*n-3) :=
  annex_of_checked_rows checked_first checked_last n lower upper odd

theorem ramsey_extension (n : Nat) (lower : 225≤n) (upper : n≤255) (odd : n%2=1) :
    RamseyProperty n (4*n-3) :=
  (annexA_iff_ramseyProperty (by omega)).mp (annexA_extension n lower upper odd)

theorem least_order (n : Nat) (lower : 225≤n) (upper : n≤255) (odd : n%2=1) :
    ∃ r : Nat, IsCycleRamseyNumber n r ∧ r≤4*n-3 :=
  leastCycleRamseyOrder (ramsey_extension n lower upper odd)

#print axioms ramsey_extension
#print axioms annexA_extension
#print axioms least_order

end Erdos556External.OddFiniteBand225Checks
