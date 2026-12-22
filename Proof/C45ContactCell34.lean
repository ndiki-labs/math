module
import all C32ContactCertificates

namespace Erdos556External.C32ContactCertificates
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cell34 : Certificate :=
  .cover [[34, 35, 72, 109], [36, 37, 74, 111], [7, 38, 68, 69], [0, 1, 75, 112], [66, 67, 97, 128], [64, 65, 95, 126], [26, 63, 100, 101], [32, 33, 94, 125], [8, 9, 39, 70], [24, 25, 62, 99], [10, 40, 71, 102], [2, 3, 77, 114], [23, 60, 98, 135], [12, 13, 43, 105], [5, 6, 80, 117], [49, 50, 87, 124], [44, 81, 118, 119], [14, 51, 88, 89], [27, 28, 58, 120], [45, 76, 106, 107], [20, 57, 131, 132], [16, 46, 47, 108], [29, 91, 121, 122], [15, 52, 90, 127], [21, 82, 83, 113], [22, 53, 84, 115], [59, 96, 133, 134], [19, 56, 93, 130], [30, 31, 61, 92], [17, 54, 55, 129], [18, 48, 79, 110], [4, 41, 78, 116], [11, 85, 86, 123], [42, 73, 103, 104]]

theorem ready34 : verify 34 34 (List.range 136) cell34=true :=
  by decide +kernel

theorem bound34 (S : Finset Nat) (subset : ∀ a∈S,a<136) (independent : Independent 34 S) :
    S.card≤34 :=
  sound ready34 S (fun v hv=>List.mem_range.mpr (subset v hv)) independent

end Erdos556External.C32ContactCertificates
