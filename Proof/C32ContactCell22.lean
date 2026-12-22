module
import all C32ContactCertificates

namespace Erdos556External.C32ContactCertificates
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cell22 : Certificate :=
  .cover [[22, 47, 48, 73], [23, 24, 49, 74], [43, 61, 62, 80], [41, 42, 60, 79], [6, 7, 25, 44], [8, 27, 45, 46], [13, 38, 63, 64], [14, 15, 40, 65], [10, 29, 66, 67], [4, 5, 30, 55], [31, 56, 81, 82], [18, 19, 37, 75], [11, 36, 86, 87], [12, 50, 68, 69], [16, 17, 35, 54], [34, 53, 71, 72], [2, 3, 28, 78], [9, 59, 84, 85], [33, 51, 52, 70], [0, 1, 26, 76], [32, 57, 58, 83], [20, 21, 39, 77]]

theorem ready22 : verify 22 22 (List.range 88) cell22=true :=
  by decide +kernel

theorem bound22 (S : Finset Nat) (subset : ∀ a∈S,a<88) (independent : Independent 22 S) :
    S.card≤22 :=
  sound ready22 S (fun v hv=>List.mem_range.mpr (subset v hv)) independent

end Erdos556External.C32ContactCertificates
