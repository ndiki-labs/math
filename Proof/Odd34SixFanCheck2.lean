module
import all Odd34SixFanCatalogue

namespace Erdos556External.Odd34SixFanCertificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem h2n0 (pair : Fin 3) : checked 2 0 pair=true := by
  have cases : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  rcases cases with rfl|rfl|rfl <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem h2n1 (pair : Fin 3) : checked 2 1 pair=true := by
  have cases : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  rcases cases with rfl|rfl|rfl <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem h2n2 (pair : Fin 3) : checked 2 2 pair=true := by
  have cases : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  rcases cases with rfl|rfl|rfl <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem h2n3 (pair : Fin 3) : checked 2 3 pair=true := by
  have cases : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  rcases cases with rfl|rfl|rfl <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem h2n4 (pair : Fin 3) : checked 2 4 pair=true := by
  have cases : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  rcases cases with rfl|rfl|rfl <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem h2n5 (pair : Fin 3) : checked 2 5 pair=true := by
  have cases : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  rcases cases with rfl|rfl|rfl <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem h2n6 (pair : Fin 3) : checked 2 6 pair=true := by
  have cases : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  rcases cases with rfl|rfl|rfl <;> decide +kernel

theorem check2 (n : Nat) (cap : n≤6) (pair : Fin 3) : checked 2 n pair=true := by
  have cases : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h2n0 pair
  · exact h2n1 pair
  · exact h2n2 pair
  · exact h2n3 pair
  · exact h2n4 pair
  · exact h2n5 pair
  exact h2n6 pair

end Erdos556External.Odd34SixFanCertificate
