module
import all C32ContactCertificates

namespace Erdos556External.C32ContactCertificates
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cell40 : Certificate :=
  .cover [[40, 41, 84, 127], [42, 43, 86, 129], [7, 44, 80, 81], [0, 1, 87, 130], [78, 79, 115, 152], [76, 77, 113, 150], [32, 75, 118, 119], [38, 39, 112, 149], [8, 9, 45, 82], [30, 31, 74, 117], [10, 46, 83, 120], [2, 3, 89, 132], [29, 72, 116, 159], [12, 13, 49, 123], [5, 6, 92, 135], [14, 50, 51, 124], [15, 52, 88, 125], [16, 53, 90, 126], [19, 20, 56, 93], [11, 85, 121, 122], [4, 47, 48, 91], [17, 18, 54, 128], [55, 98, 99, 142], [61, 62, 105, 148], [67, 68, 104, 141], [66, 103, 139, 140], [25, 111, 154, 155], [23, 24, 110, 153], [36, 37, 73, 147], [60, 97, 133, 134], [22, 59, 95, 96], [35, 109, 145, 146], [26, 27, 70, 156], [33, 69, 106, 143], [63, 100, 136, 137], [34, 71, 107, 144], [28, 114, 157, 158], [65, 101, 102, 138], [21, 64, 108, 151], [57, 58, 94, 131]]

theorem ready40 : verify 40 40 (List.range 160) cell40=true :=
  by decide +kernel

theorem bound40 (S : Finset Nat) (subset : ∀ a∈S,a<160) (independent : Independent 40 S) :
    S.card≤40 :=
  sound ready40 S (fun v hv=>List.mem_range.mpr (subset v hv)) independent

end Erdos556External.C32ContactCertificates
