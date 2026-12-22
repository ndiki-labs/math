module
import all C32ContactCertificates

namespace Erdos556External.C32ContactCertificates
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cell43 : Certificate :=
  .cover [[43, 44, 90, 136], [45, 46, 92, 138], [7, 47, 86, 87], [0, 1, 93, 139], [84, 85, 124, 164], [82, 83, 122, 162], [35, 81, 127, 128], [41, 42, 121, 161], [8, 9, 48, 88], [33, 34, 80, 126], [10, 49, 89, 129], [2, 3, 95, 141], [32, 78, 125, 171], [12, 13, 52, 132], [5, 6, 98, 144], [14, 53, 54, 133], [15, 55, 94, 134], [16, 56, 96, 135], [19, 20, 59, 99], [11, 91, 130, 131], [4, 50, 51, 97], [17, 18, 57, 137], [58, 104, 105, 151], [60, 106, 152, 153], [26, 66, 145, 146], [65, 111, 112, 158], [72, 73, 119, 165], [39, 40, 79, 159], [38, 117, 118, 157], [24, 25, 71, 163], [63, 64, 103, 143], [21, 100, 101, 140], [67, 113, 114, 160], [61, 62, 108, 154], [22, 23, 102, 142], [28, 68, 107, 147], [27, 74, 120, 166], [29, 75, 167, 168], [69, 109, 148, 149], [30, 70, 110, 150], [31, 123, 169, 170], [37, 76, 77, 156], [36, 115, 116, 155]]

theorem ready43 : verify 43 43 (List.range 172) cell43=true :=
  by decide +kernel

theorem bound43 (S : Finset Nat) (subset : ∀ a∈S,a<172) (independent : Independent 43 S) :
    S.card≤43 :=
  sound ready43 S (fun v hv=>List.mem_range.mpr (subset v hv)) independent

end Erdos556External.C32ContactCertificates
