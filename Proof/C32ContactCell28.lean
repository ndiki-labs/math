module
import all C32ContactCertificates

namespace Erdos556External.C32ContactCertificates
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cell28 : Certificate :=
  .cover [[28, 29, 60, 91], [30, 31, 62, 93], [7, 32, 56, 57], [0, 1, 63, 94], [54, 55, 79, 104], [52, 53, 77, 102], [20, 51, 82, 83], [26, 27, 76, 101], [8, 9, 33, 58], [18, 19, 50, 81], [43, 67, 68, 92], [40, 71, 72, 103], [4, 5, 36, 98], [11, 61, 85, 86], [42, 73, 74, 105], [24, 25, 49, 99], [17, 48, 80, 111], [22, 23, 47, 97], [16, 78, 109, 110], [41, 65, 66, 90], [2, 3, 34, 96], [10, 35, 59, 84], [12, 13, 37, 87], [6, 38, 69, 100], [44, 75, 106, 107], [14, 15, 46, 108], [21, 45, 70, 95], [39, 64, 88, 89]]

theorem ready28 : verify 28 28 (List.range 112) cell28=true :=
  by decide +kernel

theorem bound28 (S : Finset Nat) (subset : ∀ a∈S,a<112) (independent : Independent 28 S) :
    S.card≤28 :=
  sound ready28 S (fun v hv=>List.mem_range.mpr (subset v hv)) independent

end Erdos556External.C32ContactCertificates
