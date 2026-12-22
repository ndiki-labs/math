module
import all Odd33SixFanCheck0Part0
import all Odd33SixFanCheck0Part1
import all Odd33SixFanCheck0Part2
import all Odd33SixFanCheck0Part3
import all Odd33SixFanCheck0Part4
import all Odd33SixFanCheck0Part5
import all Odd33SixFanCheck0Part6

import all Odd33SixFanCheck0Part7

namespace Erdos556External.Odd33SixFanCertificate

theorem check0 (n : Nat) (cap : n≤7) (pair : Fin 3) : checked 0 n pair=true := by
  have cases : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0n0 pair
  · exact h0n1 pair
  · exact h0n2 pair
  · exact h0n3 pair
  · exact h0n4 pair
  · exact h0n5 pair
  · exact h0n6 pair
  exact h0n7 pair

end Erdos556External.Odd33SixFanCertificate
