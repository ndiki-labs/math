module
import all C32ContactCertificates

namespace Erdos556External.C32ContactCertificates
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cell42 : Certificate :=
  .cover [[42, 43, 88, 133], [44, 45, 90, 135], [7, 46, 84, 85], [0, 1, 91, 136], [82, 83, 121, 160], [80, 81, 119, 158], [34, 79, 124, 125], [40, 41, 118, 157], [8, 9, 47, 86], [32, 33, 78, 123], [10, 48, 87, 126], [2, 3, 93, 138], [31, 76, 122, 167], [12, 13, 51, 129], [5, 6, 96, 141], [14, 52, 53, 130], [15, 54, 92, 131], [16, 55, 94, 132], [19, 20, 58, 97], [11, 89, 127, 128], [4, 49, 50, 95], [17, 18, 56, 134], [57, 102, 103, 148], [59, 104, 149, 150], [25, 26, 64, 142], [63, 108, 109, 154], [30, 69, 146, 147], [75, 120, 165, 166], [36, 37, 114, 153], [23, 68, 113, 159], [24, 62, 101, 140], [22, 61, 100, 139], [29, 106, 107, 145], [35, 74, 151, 152], [28, 73, 163, 164], [21, 66, 67, 112], [60, 98, 99, 137], [27, 105, 143, 144], [71, 72, 117, 162], [70, 115, 116, 161], [38, 39, 77, 155], [65, 110, 111, 156]]

theorem ready42 : verify 42 42 (List.range 168) cell42=true :=
  by decide +kernel

theorem bound42 (S : Finset Nat) (subset : ∀ a∈S,a<168) (independent : Independent 42 S) :
    S.card≤42 :=
  sound ready42 S (fun v hv=>List.mem_range.mpr (subset v hv)) independent

end Erdos556External.C32ContactCertificates
