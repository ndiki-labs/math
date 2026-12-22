module
import all C32ContactCertificates

namespace Erdos556External.C32ContactCertificates
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cell29 : Certificate :=
  .cover [[29, 30, 62, 94], [31, 32, 64, 96], [7, 33, 58, 59], [0, 1, 65, 97], [56, 57, 82, 108], [55, 80, 81, 106], [8, 9, 34, 60], [21, 53, 85, 86], [28, 54, 79, 105], [19, 20, 52, 84], [26, 27, 78, 104], [47, 72, 73, 98], [14, 46, 110, 111], [13, 39, 90, 91], [15, 16, 48, 112], [40, 41, 66, 92], [42, 67, 68, 93], [2, 3, 35, 99], [22, 23, 74, 100], [10, 36, 61, 87], [11, 43, 75, 107], [37, 63, 88, 89], [4, 5, 69, 101], [18, 44, 70, 95], [12, 45, 77, 109], [6, 38, 71, 103], [50, 51, 83, 115], [17, 49, 113, 114], [24, 25, 76, 102]]

theorem ready29 : verify 29 29 (List.range 116) cell29=true :=
  by decide +kernel

theorem bound29 (S : Finset Nat) (subset : ∀ a∈S,a<116) (independent : Independent 29 S) :
    S.card≤29 :=
  sound ready29 S (fun v hv=>List.mem_range.mpr (subset v hv)) independent

end Erdos556External.C32ContactCertificates
