module
import all Odd33SixFanCatalogue

namespace Erdos556External.Odd33SixFanCertificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem h1n5 (pair : Fin 3) : checked 1 5 pair=true := by
  have cases : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  rcases cases with rfl|rfl|rfl <;> decide +kernel

end Erdos556External.Odd33SixFanCertificate
