module
import all C32ContactCertificates

namespace Erdos556External.C32ContactCertificates
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cell38 : Certificate :=
  .cover [[38, 39, 80, 121], [40, 41, 82, 123], [7, 42, 76, 77], [0, 1, 83, 124], [74, 75, 109, 144], [72, 73, 107, 142], [30, 71, 112, 113], [36, 37, 106, 141], [8, 9, 43, 78], [28, 29, 70, 111], [10, 44, 79, 114], [2, 3, 85, 126], [27, 68, 110, 151], [12, 13, 47, 117], [5, 6, 88, 129], [14, 48, 49, 118], [15, 50, 84, 119], [16, 51, 86, 120], [20, 54, 55, 89], [11, 81, 115, 116], [4, 45, 46, 87], [18, 52, 53, 122], [17, 58, 99, 140], [65, 100, 134, 135], [63, 98, 132, 133], [62, 96, 97, 131], [24, 25, 66, 148], [31, 32, 101, 136], [59, 93, 94, 128], [33, 103, 137, 138], [21, 22, 104, 145], [34, 35, 69, 139], [56, 90, 91, 125], [23, 57, 92, 127], [64, 105, 146, 147], [19, 60, 102, 143], [26, 61, 95, 130], [67, 108, 149, 150]]

theorem ready38 : verify 38 38 (List.range 152) cell38=true :=
  by decide +kernel

theorem bound38 (S : Finset Nat) (subset : ∀ a∈S,a<152) (independent : Independent 38 S) :
    S.card≤38 :=
  sound ready38 S (fun v hv=>List.mem_range.mpr (subset v hv)) independent

end Erdos556External.C32ContactCertificates
