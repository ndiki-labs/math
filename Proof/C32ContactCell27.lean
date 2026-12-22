module
import all C32ContactCertificates

namespace Erdos556External.C32ContactCertificates
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cell27 : Certificate :=
  .cover [[27, 28, 58, 88], [29, 30, 60, 90], [7, 31, 54, 55], [0, 1, 61, 91], [53, 76, 77, 100], [51, 52, 75, 99], [8, 9, 32, 56], [17, 47, 48, 78], [16, 46, 106, 107], [19, 49, 79, 80], [22, 23, 70, 94], [24, 25, 72, 96], [10, 34, 57, 81], [39, 40, 63, 87], [2, 3, 33, 93], [4, 64, 65, 95], [5, 6, 36, 66], [18, 41, 42, 89], [11, 71, 101, 102], [35, 59, 82, 83], [13, 37, 84, 85], [12, 43, 73, 103], [20, 44, 67, 68], [21, 45, 69, 92], [14, 74, 104, 105], [15, 38, 62, 86], [26, 50, 97, 98]]

theorem ready27 : verify 27 27 (List.range 108) cell27=true :=
  by decide +kernel

theorem bound27 (S : Finset Nat) (subset : ∀ a∈S,a<108) (independent : Independent 27 S) :
    S.card≤27 :=
  sound ready27 S (fun v hv=>List.mem_range.mpr (subset v hv)) independent

end Erdos556External.C32ContactCertificates
