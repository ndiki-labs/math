module
import all C32ContactCertificates

namespace Erdos556External.C32ContactCertificates
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cell23 : Certificate :=
  .cover [[23, 24, 50, 76], [25, 26, 52, 78], [7, 27, 46, 47], [0, 1, 53, 79], [45, 64, 65, 84], [43, 44, 63, 83], [8, 9, 28, 48], [14, 40, 66, 67], [19, 20, 39, 59], [12, 38, 90, 91], [13, 33, 72, 73], [6, 32, 58, 85], [4, 5, 31, 57], [17, 18, 37, 77], [11, 51, 70, 71], [34, 60, 86, 87], [15, 16, 42, 68], [35, 55, 74, 75], [2, 54, 80, 81], [21, 22, 41, 61], [3, 29, 56, 82], [10, 30, 49, 69], [36, 62, 88, 89]]

theorem ready23 : verify 23 23 (List.range 92) cell23=true :=
  by decide +kernel

theorem bound23 (S : Finset Nat) (subset : ∀ a∈S,a<92) (independent : Independent 23 S) :
    S.card≤23 :=
  sound ready23 S (fun v hv=>List.mem_range.mpr (subset v hv)) independent

end Erdos556External.C32ContactCertificates
