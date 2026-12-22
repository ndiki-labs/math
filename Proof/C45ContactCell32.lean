module
import all C32ContactCertificates

namespace Erdos556External.C32ContactCertificates
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cell32 : Certificate :=
  .cover [[32, 33, 68, 103], [34, 35, 70, 105], [7, 36, 64, 65], [0, 1, 71, 106], [62, 63, 91, 120], [60, 61, 89, 118], [24, 59, 94, 95], [30, 31, 88, 117], [8, 9, 37, 66], [22, 23, 58, 93], [10, 38, 67, 96], [2, 3, 73, 108], [21, 56, 92, 127], [50, 78, 79, 107], [13, 42, 99, 100], [14, 49, 84, 119], [26, 27, 55, 113], [20, 90, 125, 126], [19, 48, 76, 77], [5, 6, 41, 111], [25, 54, 83, 112], [18, 53, 123, 124], [17, 46, 75, 104], [11, 12, 47, 82], [40, 69, 97, 98], [52, 80, 81, 109], [4, 39, 74, 110], [16, 44, 45, 102], [15, 43, 72, 101], [29, 87, 115, 116], [51, 86, 121, 122], [28, 57, 85, 114]]

theorem ready32 : verify 32 32 (List.range 128) cell32=true :=
  by decide +kernel

theorem bound32 (S : Finset Nat) (subset : ∀ a∈S,a<128) (independent : Independent 32 S) :
    S.card≤32 :=
  sound ready32 S (fun v hv=>List.mem_range.mpr (subset v hv)) independent

end Erdos556External.C32ContactCertificates
