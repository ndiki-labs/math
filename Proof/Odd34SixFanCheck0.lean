module
import all Odd34SixFanCatalogue

namespace Erdos556External.Odd34SixFanCertificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem h0n0 (pair : Fin 3) : checked 0 0 pair=true := by
  have cases : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  rcases cases with rfl|rfl|rfl <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem h0n1 (pair : Fin 3) : checked 0 1 pair=true := by
  have cases : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  rcases cases with rfl|rfl|rfl <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem h0n2 (pair : Fin 3) : checked 0 2 pair=true := by
  have cases : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  rcases cases with rfl|rfl|rfl <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem h0n3 (pair : Fin 3) : checked 0 3 pair=true := by
  have cases : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  rcases cases with rfl|rfl|rfl <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem h0n4 (pair : Fin 3) : checked 0 4 pair=true := by
  have cases : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  rcases cases with rfl|rfl|rfl <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem h0n5 (pair : Fin 3) : checked 0 5 pair=true := by
  have cases : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  rcases cases with rfl|rfl|rfl <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem h0n6 (pair : Fin 3) : checked 0 6 pair=true := by
  have cases : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  rcases cases with rfl|rfl|rfl <;> decide +kernel

theorem check0 (n : Nat) (cap : n≤6) (pair : Fin 3) : checked 0 n pair=true := by
  have cases : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0n0 pair
  · exact h0n1 pair
  · exact h0n2 pair
  · exact h0n3 pair
  · exact h0n4 pair
  · exact h0n5 pair
  exact h0n6 pair

end Erdos556External.Odd34SixFanCertificate
