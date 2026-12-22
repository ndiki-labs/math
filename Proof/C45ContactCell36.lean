module
import all C32ContactCertificates

namespace Erdos556External.C32ContactCertificates
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cell36 : Certificate :=
  .cover [[36, 37, 76, 115], [38, 39, 78, 117], [7, 40, 72, 73], [0, 1, 79, 118], [70, 71, 103, 136], [68, 69, 101, 134], [28, 67, 106, 107], [34, 35, 100, 133], [8, 9, 41, 74], [26, 27, 66, 105], [10, 42, 75, 108], [2, 3, 81, 120], [25, 64, 104, 143], [12, 13, 45, 111], [5, 6, 84, 123], [46, 85, 124, 125], [51, 52, 91, 130], [11, 77, 109, 110], [4, 43, 44, 83], [17, 18, 50, 116], [16, 49, 82, 114], [56, 95, 96, 135], [30, 31, 63, 129], [29, 62, 127, 128], [22, 61, 139, 140], [24, 102, 141, 142], [57, 89, 90, 122], [23, 55, 88, 121], [15, 54, 93, 94], [47, 48, 87, 126], [14, 80, 112, 113], [53, 92, 131, 132], [32, 33, 65, 98], [20, 21, 86, 119], [59, 60, 99, 138], [19, 58, 97, 137]]

theorem ready36 : verify 36 36 (List.range 144) cell36=true :=
  by decide +kernel

theorem bound36 (S : Finset Nat) (subset : ∀ a∈S,a<144) (independent : Independent 36 S) :
    S.card≤36 :=
  sound ready36 S (fun v hv=>List.mem_range.mpr (subset v hv)) independent

end Erdos556External.C32ContactCertificates
