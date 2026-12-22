module
import all C32ContactCertificates

namespace Erdos556External.C32ContactCertificates
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cell41 : Certificate :=
  .cover [[41, 42, 86, 130], [43, 44, 88, 132], [7, 45, 82, 83], [0, 1, 89, 133], [80, 81, 118, 156], [78, 79, 116, 154], [33, 77, 121, 122], [39, 40, 115, 153], [8, 9, 46, 84], [31, 32, 76, 120], [10, 47, 85, 123], [2, 3, 91, 135], [30, 74, 119, 163], [12, 13, 50, 126], [5, 6, 94, 138], [14, 51, 52, 127], [15, 53, 90, 128], [16, 54, 92, 129], [19, 20, 57, 95], [11, 87, 124, 125], [4, 48, 49, 93], [17, 18, 55, 131], [56, 100, 101, 145], [68, 106, 143, 144], [63, 107, 108, 152], [58, 102, 146, 147], [26, 64, 139, 140], [27, 71, 159, 160], [21, 65, 109, 110], [34, 35, 72, 148], [59, 96, 97, 134], [36, 112, 149, 150], [37, 38, 75, 151], [61, 62, 99, 137], [24, 25, 113, 157], [69, 70, 114, 158], [22, 60, 98, 136], [23, 67, 111, 155], [29, 104, 105, 142], [28, 66, 103, 141], [73, 117, 161, 162]]

theorem ready41 : verify 41 41 (List.range 164) cell41=true :=
  by decide +kernel

theorem bound41 (S : Finset Nat) (subset : ∀ a∈S,a<164) (independent : Independent 41 S) :
    S.card≤41 :=
  sound ready41 S (fun v hv=>List.mem_range.mpr (subset v hv)) independent

end Erdos556External.C32ContactCertificates
