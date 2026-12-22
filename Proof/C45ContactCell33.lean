module
import all C32ContactCertificates

namespace Erdos556External.C32ContactCertificates
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cell33 : Certificate :=
  .cover [[33, 34, 70, 106], [35, 36, 72, 108], [7, 37, 66, 67], [0, 1, 73, 109], [64, 65, 94, 124], [62, 63, 92, 122], [25, 61, 97, 98], [31, 32, 91, 121], [8, 9, 38, 68], [23, 24, 60, 96], [10, 39, 69, 99], [2, 3, 75, 111], [22, 58, 95, 131], [13, 43, 102, 103], [16, 46, 76, 105], [45, 81, 82, 118], [4, 40, 112, 113], [52, 53, 89, 125], [29, 30, 59, 119], [28, 87, 88, 117], [14, 50, 51, 123], [15, 44, 74, 104], [20, 21, 80, 110], [57, 93, 129, 130], [19, 55, 56, 128], [26, 27, 86, 116], [12, 48, 49, 85], [6, 42, 79, 115], [5, 41, 78, 114], [11, 71, 100, 101], [47, 83, 84, 120], [17, 18, 77, 107], [54, 90, 126, 127]]

theorem ready33 : verify 33 33 (List.range 132) cell33=true :=
  by decide +kernel

theorem bound33 (S : Finset Nat) (subset : ∀ a∈S,a<132) (independent : Independent 33 S) :
    S.card≤33 :=
  sound ready33 S (fun v hv=>List.mem_range.mpr (subset v hv)) independent

end Erdos556External.C32ContactCertificates
