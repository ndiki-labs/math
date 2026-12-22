module
import all C32ContactCertificates

namespace Erdos556External.C32ContactCertificates
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cell24 : Certificate :=
  .cover [[24, 25, 52, 79], [26, 53, 54, 81], [46, 47, 67, 88], [45, 65, 66, 86], [6, 7, 27, 48], [8, 29, 49, 50], [16, 17, 44, 71], [15, 42, 69, 70], [36, 57, 77, 78], [1, 2, 56, 83], [0, 28, 55, 82], [21, 22, 63, 84], [23, 43, 64, 85], [35, 62, 89, 90], [3, 4, 31, 58], [11, 32, 73, 74], [12, 39, 93, 94], [5, 33, 60, 87], [18, 38, 59, 80], [19, 20, 40, 61], [13, 34, 75, 76], [14, 41, 68, 95], [10, 37, 91, 92], [9, 30, 51, 72]]

theorem ready24 : verify 24 24 (List.range 96) cell24=true :=
  by decide +kernel

theorem bound24 (S : Finset Nat) (subset : ∀ a∈S,a<96) (independent : Independent 24 S) :
    S.card≤24 :=
  sound ready24 S (fun v hv=>List.mem_range.mpr (subset v hv)) independent

end Erdos556External.C32ContactCertificates
