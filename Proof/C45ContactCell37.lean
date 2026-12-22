module
import all C32ContactCertificates

namespace Erdos556External.C32ContactCertificates
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cell37 : Certificate :=
  .cover [[37, 38, 78, 118], [39, 40, 80, 120], [7, 41, 74, 75], [0, 1, 81, 121], [72, 73, 106, 140], [70, 71, 104, 138], [29, 69, 109, 110], [35, 36, 103, 137], [8, 9, 42, 76], [27, 28, 68, 108], [10, 43, 77, 111], [2, 3, 83, 123], [26, 66, 107, 147], [12, 13, 46, 114], [5, 6, 86, 126], [14, 47, 48, 115], [15, 49, 82, 116], [16, 50, 84, 117], [19, 20, 53, 87], [45, 79, 112, 113], [4, 44, 124, 125], [22, 56, 89, 90], [23, 63, 143, 144], [62, 96, 129, 130], [34, 102, 135, 136], [61, 94, 95, 128], [21, 101, 141, 142], [54, 55, 88, 122], [59, 60, 93, 127], [33, 67, 100, 134], [24, 57, 58, 91], [18, 98, 99, 139], [17, 51, 85, 119], [11, 52, 92, 132], [30, 64, 97, 131], [31, 32, 65, 133], [25, 105, 145, 146]]

theorem ready37 : verify 37 37 (List.range 148) cell37=true :=
  by decide +kernel

theorem bound37 (S : Finset Nat) (subset : ∀ a∈S,a<148) (independent : Independent 37 S) :
    S.card≤37 :=
  sound ready37 S (fun v hv=>List.mem_range.mpr (subset v hv)) independent

end Erdos556External.C32ContactCertificates
