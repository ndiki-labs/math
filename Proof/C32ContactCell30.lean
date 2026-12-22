module
import all C32ContactCertificates

namespace Erdos556External.C32ContactCertificates
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cell30 : Certificate :=
  .cover [[30, 31, 64, 97], [32, 33, 66, 99], [7, 34, 60, 61], [0, 1, 67, 100], [58, 59, 85, 112], [56, 57, 83, 110], [22, 55, 88, 89], [28, 29, 82, 109], [8, 9, 35, 62], [20, 21, 54, 87], [10, 37, 63, 90], [19, 52, 86, 119], [11, 65, 91, 92], [12, 13, 39, 93], [46, 79, 80, 113], [26, 27, 53, 107], [6, 40, 73, 106], [41, 42, 75, 108], [47, 48, 74, 101], [14, 68, 94, 95], [15, 81, 114, 115], [44, 77, 78, 111], [24, 25, 51, 105], [18, 84, 117, 118], [45, 71, 72, 98], [4, 5, 38, 104], [16, 17, 50, 116], [23, 49, 76, 103], [43, 69, 70, 96], [2, 3, 36, 102]]

theorem ready30 : verify 30 30 (List.range 120) cell30=true :=
  by decide +kernel

theorem bound30 (S : Finset Nat) (subset : ∀ a∈S,a<120) (independent : Independent 30 S) :
    S.card≤30 :=
  sound ready30 S (fun v hv=>List.mem_range.mpr (subset v hv)) independent

end Erdos556External.C32ContactCertificates
