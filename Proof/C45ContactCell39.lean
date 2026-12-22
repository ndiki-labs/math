module
import all C32ContactCertificates

namespace Erdos556External.C32ContactCertificates
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cell39 : Certificate :=
  .cover [[39, 40, 82, 124], [41, 42, 84, 126], [7, 43, 78, 79], [0, 1, 85, 127], [76, 77, 112, 148], [74, 75, 110, 146], [31, 73, 115, 116], [37, 38, 109, 145], [8, 9, 44, 80], [29, 30, 72, 114], [10, 45, 81, 117], [2, 3, 87, 129], [28, 70, 113, 155], [12, 13, 48, 120], [5, 6, 90, 132], [14, 49, 50, 121], [15, 51, 86, 122], [16, 52, 88, 123], [19, 20, 55, 91], [21, 63, 105, 147], [56, 57, 92, 128], [22, 58, 93, 94], [34, 106, 141, 142], [27, 98, 99, 134], [64, 100, 135, 136], [69, 111, 153, 154], [25, 26, 68, 152], [32, 33, 104, 140], [61, 62, 97, 133], [67, 103, 138, 139], [66, 101, 102, 137], [24, 108, 150, 151], [23, 65, 107, 149], [35, 36, 71, 143], [4, 46, 130, 131], [17, 59, 60, 144], [11, 53, 95, 96], [18, 54, 89, 125], [47, 83, 118, 119]]

theorem ready39 : verify 39 39 (List.range 156) cell39=true :=
  by decide +kernel

theorem bound39 (S : Finset Nat) (subset : ∀ a∈S,a<156) (independent : Independent 39 S) :
    S.card≤39 :=
  sound ready39 S (fun v hv=>List.mem_range.mpr (subset v hv)) independent

end Erdos556External.C32ContactCertificates
