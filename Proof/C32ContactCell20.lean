module
import all C32ContactCertificates

namespace Erdos556External.C32ContactCertificates
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cell20 : Certificate :=
  .cover [[20, 43, 44, 67], [21, 22, 45, 68], [39, 56, 72, 73], [37, 38, 54, 71], [7, 23, 24, 40], [8, 25, 41, 42], [0, 1, 47, 70], [2, 3, 26, 49], [10, 27, 60, 61], [11, 34, 57, 58], [16, 17, 33, 50], [15, 32, 65, 66], [9, 55, 78, 79], [14, 31, 48, 64], [30, 53, 76, 77], [12, 13, 36, 59], [29, 46, 62, 63], [5, 6, 52, 75], [4, 28, 51, 74], [18, 19, 35, 69]]

theorem ready20 : verify 20 20 (List.range 80) cell20=true :=
  by decide +kernel

theorem bound20 (S : Finset Nat) (subset : ∀ a∈S,a<80) (independent : Independent 20 S) :
    S.card≤20 :=
  sound ready20 S (fun v hv=>List.mem_range.mpr (subset v hv)) independent

end Erdos556External.C32ContactCertificates
