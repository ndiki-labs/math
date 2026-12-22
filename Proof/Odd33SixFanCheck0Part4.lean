module
import all Odd33SixFanH0N4P0Slice0
import all Odd33SixFanH0N4P0Slice1
import all Odd33SixFanH0N4P0Slice2
import all Odd33SixFanH0N4P1Slice0
import all Odd33SixFanH0N4P1Slice1
import all Odd33SixFanH0N4P1Slice2
import all Odd33SixFanH0N4P2Slice0
import all Odd33SixFanH0N4P2Slice1
import all Odd33SixFanH0N4P2Slice2

namespace Erdos556External.Odd33SixFanCertificate

theorem h0n4 (pair : Fin 3) : checked 0 4 pair=true := by
  have cases : pair=0 ∨ pair=1 ∨ pair=2 := by omega
  rcases cases with rfl|rfl|rfl
  · exact joined 0 4 0 h0n4p0s0 h0n4p0s1 h0n4p0s2
  · exact joined 0 4 1 h0n4p1s0 h0n4p1s1 h0n4p1s2
  exact joined 0 4 2 h0n4p2s0 h0n4p2s1 h0n4p2s2

end Erdos556External.Odd33SixFanCertificate
