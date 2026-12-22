module
import all Odd33SixFanCheck1Part0
import all Odd33SixFanCheck1Part1
import all Odd33SixFanCheck1Part2
import all Odd33SixFanCheck1Part3
import all Odd33SixFanCheck1Part4
import all Odd33SixFanCheck1Part5
import all Odd33SixFanCheck1Part6

import all Odd33SixFanCheck1Part7

namespace Erdos556External.Odd33SixFanCertificate

theorem check1 (n : Nat) (cap : n≤7) (pair : Fin 3) : checked 1 n pair=true := by
  have cases : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h1n0 pair
  · exact h1n1 pair
  · exact h1n2 pair
  · exact h1n3 pair
  · exact h1n4 pair
  · exact h1n5 pair
  · exact h1n6 pair
  exact h1n7 pair

end Erdos556External.Odd33SixFanCertificate
