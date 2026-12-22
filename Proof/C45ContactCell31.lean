module
import all C32ContactCertificates

namespace Erdos556External.C32ContactCertificates
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cell31 : Certificate :=
  .cover [[31, 32, 66, 100], [33, 34, 68, 102], [7, 35, 62, 63], [0, 1, 69, 103], [60, 61, 88, 116], [58, 59, 86, 114], [23, 57, 91, 92], [29, 30, 85, 113], [8, 9, 36, 64], [21, 22, 56, 90], [10, 37, 65, 93], [2, 70, 104, 105], [42, 76, 77, 111], [27, 28, 55, 83], [20, 54, 89, 123], [43, 44, 78, 112], [15, 71, 98, 99], [14, 48, 49, 117], [13, 41, 96, 97], [26, 82, 109, 110], [6, 40, 74, 75], [3, 38, 72, 106], [4, 5, 39, 73], [11, 67, 94, 95], [18, 45, 46, 101], [12, 47, 81, 115], [17, 51, 119, 120], [16, 50, 84, 118], [19, 87, 121, 122], [25, 52, 53, 108], [24, 79, 80, 107]]

theorem ready31 : verify 31 31 (List.range 124) cell31=true :=
  by decide +kernel

theorem bound31 (S : Finset Nat) (subset : ∀ a∈S,a<124) (independent : Independent 31 S) :
    S.card≤31 :=
  sound ready31 S (fun v hv=>List.mem_range.mpr (subset v hv)) independent

end Erdos556External.C32ContactCertificates
