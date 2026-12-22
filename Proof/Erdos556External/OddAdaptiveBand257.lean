module
import all Erdos556External.AdaptiveCheckedRange

/-! Christian Hissibini, private. Check the exact separator arithmetic for
the eight half-lengths at each common offset and transfer it into the actual
colouring proof. All evaluations use kernel reduction. -/
namespace Erdos556External.OddAdaptiveBand257

open Erdos556 AdaptiveCheckedRange
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem checked_128 : checked 128 8=true := by decide +kernel

private theorem checked_136 : checked 136 8=true := by decide +kernel

private theorem checked_144 : checked 144 8=true := by decide +kernel

private theorem checked_152 : checked 152 8=true := by decide +kernel

private theorem checked_160 : checked 160 8=true := by decide +kernel

private theorem checked_168 : checked 168 8=true := by decide +kernel

private theorem checked_176 : checked 176 8=true := by decide +kernel

private theorem checkedOffset (i : Nat) (within : i<7) :
    checked (128+8*i) 8=true := by
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checked_128
  · exact checked_136
  · exact checked_144
  · exact checked_152
  · exact checked_160
  · exact checked_168
  · exact checked_176

theorem ramsey_extension (n : Nat) (lower : 257≤n) (upper : n≤367) (odd : n%2=1) :
    RamseyProperty n (4*n-3) := by
  let i := (n/2-128)/8
  have count : i<7 := by dsimp only [i];omega
  have within : 128+8*i≤n/2 ∧ n/2<128+8*i+8 := by dsimp only [i];omega
  exact AdaptiveCheckedRange.ramsey_extension (checkedOffset i count) n lower within odd

theorem annexA_extension (n : Nat) (lower : 257≤n) (upper : n≤367) (odd : n%2=1) :
    AnnexA n (4*n-3) :=
  (annexA_iff_ramseyProperty (by omega)).mpr (ramsey_extension n lower upper odd)

theorem least_order (n : Nat) (lower : 257≤n) (upper : n≤367) (odd : n%2=1) :
    ∃ r : Nat, IsCycleRamseyNumber n r ∧ r≤4*n-3 :=
  leastCycleRamseyOrder (ramsey_extension n lower upper odd)

#print axioms ramsey_extension
#print axioms annexA_extension
#print axioms least_order

end Erdos556External.OddAdaptiveBand257
