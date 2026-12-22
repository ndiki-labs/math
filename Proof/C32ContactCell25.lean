module
import all C32ContactCertificates

namespace Erdos556External.C32ContactCertificates
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cell25 : Certificate :=
  .cover [[25, 26, 54, 82], [27, 28, 56, 84], [7, 29, 50, 51], [0, 1, 57, 85], [48, 49, 70, 92], [47, 69, 90, 91], [5, 6, 34, 62], [19, 20, 41, 63], [13, 35, 78, 79], [14, 42, 98, 99], [15, 43, 71, 72], [21, 22, 65, 87], [8, 36, 64, 93], [2, 30, 58, 86], [9, 31, 52, 53], [10, 32, 75, 76], [37, 59, 80, 81], [3, 4, 60, 88], [38, 66, 94, 95], [16, 44, 45, 73], [23, 24, 67, 89], [17, 18, 46, 74], [39, 40, 61, 83], [12, 68, 96, 97], [11, 33, 55, 77]]

theorem ready25 : verify 25 25 (List.range 100) cell25=true :=
  by decide +kernel

theorem bound25 (S : Finset Nat) (subset : ∀ a∈S,a<100) (independent : Independent 25 S) :
    S.card≤25 :=
  sound ready25 S (fun v hv=>List.mem_range.mpr (subset v hv)) independent

end Erdos556External.C32ContactCertificates
