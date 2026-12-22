module
import all C32ContactCertificates

namespace Erdos556External.C32ContactCertificates
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cell26 : Certificate :=
  .cover [[26, 27, 56, 85], [28, 29, 58, 87], [7, 30, 52, 53], [0, 1, 59, 88], [50, 51, 73, 96], [48, 49, 71, 94], [18, 47, 76, 77], [24, 25, 70, 93], [5, 6, 35, 64], [19, 20, 42, 65], [13, 36, 81, 82], [8, 37, 66, 95], [12, 41, 99, 100], [17, 40, 63, 86], [9, 32, 54, 55], [10, 33, 78, 79], [11, 34, 57, 80], [3, 4, 62, 91], [23, 46, 69, 92], [16, 45, 74, 75], [39, 68, 97, 98], [15, 44, 102, 103], [14, 43, 72, 101], [21, 22, 67, 90], [38, 61, 83, 84], [2, 31, 60, 89]]

theorem ready26 : verify 26 26 (List.range 104) cell26=true :=
  by decide +kernel

theorem bound26 (S : Finset Nat) (subset : ∀ a∈S,a<104) (independent : Independent 26 S) :
    S.card≤26 :=
  sound ready26 S (fun v hv=>List.mem_range.mpr (subset v hv)) independent

end Erdos556External.C32ContactCertificates
