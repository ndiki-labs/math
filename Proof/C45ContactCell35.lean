module
import all C32ContactCertificates

namespace Erdos556External.C32ContactCertificates
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cell35 : Certificate :=
  .cover [[35, 36, 74, 112], [37, 38, 76, 114], [7, 39, 70, 71], [0, 1, 77, 115], [68, 69, 100, 132], [66, 67, 98, 130], [27, 65, 103, 104], [33, 34, 97, 129], [8, 9, 40, 72], [25, 26, 64, 102], [10, 41, 73, 105], [2, 3, 79, 117], [24, 62, 101, 139], [12, 13, 44, 108], [5, 6, 82, 120], [45, 83, 121, 122], [51, 89, 90, 128], [43, 75, 106, 107], [14, 78, 109, 110], [46, 47, 85, 123], [16, 48, 80, 111], [4, 42, 118, 119], [15, 53, 91, 92], [28, 29, 60, 124], [21, 59, 135, 136], [20, 52, 84, 116], [17, 55, 93, 131], [22, 23, 54, 86], [61, 99, 137, 138], [30, 94, 125, 126], [11, 49, 87, 88], [18, 50, 81, 113], [56, 57, 95, 133], [19, 58, 96, 134], [31, 32, 63, 127]]

theorem ready35 : verify 35 35 (List.range 140) cell35=true :=
  by decide +kernel

theorem bound35 (S : Finset Nat) (subset : ∀ a∈S,a<140) (independent : Independent 35 S) :
    S.card≤35 :=
  sound ready35 S (fun v hv=>List.mem_range.mpr (subset v hv)) independent

end Erdos556External.C32ContactCertificates
