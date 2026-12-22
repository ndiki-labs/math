module
import all C13PentagonEdgeWindowBits
import Mathlib.Tactic.FinCases

/-! Christian Hissibini, private. Check the first-row slices of one
necessary edge window. The union of slices exhausts its stable lists. -/
namespace Erdos556External.C13PentagonEdgeWindow6
open C13PentagonEdgeWindowBits (slice blocks search all_slices)
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem slice_0 : slice [0, 1, 8, 9, 10] 13 0=false := by decide +kernel
theorem slice_1 : slice [0, 1, 8, 9, 10] 13 1=false := by decide +kernel
theorem slice_2 : slice [0, 1, 8, 9, 10] 13 2=false := by decide +kernel
theorem slice_3 : slice [0, 1, 8, 9, 10] 13 3=false := by decide +kernel
theorem slice_4 : slice [0, 1, 8, 9, 10] 13 4=false := by decide +kernel
theorem slice_5 : slice [0, 1, 8, 9, 10] 13 5=false := by decide +kernel
theorem slice_6 : slice [0, 1, 8, 9, 10] 13 6=false := by decide +kernel
theorem slice_7 : slice [0, 1, 8, 9, 10] 13 7=false := by decide +kernel
theorem slice_8 : slice [0, 1, 8, 9, 10] 13 8=false := by decide +kernel
theorem slice_9 : slice [0, 1, 8, 9, 10] 13 9=false := by decide +kernel
theorem slice_10 : slice [0, 1, 8, 9, 10] 13 10=false := by decide +kernel
theorem slice_11 : slice [0, 1, 8, 9, 10] 13 11=false := by decide +kernel
theorem slice_12 : slice [0, 1, 8, 9, 10] 13 12=false := by decide +kernel
theorem slice_13 : slice [0, 1, 8, 9, 10] 13 13=false := by decide +kernel
theorem slice_14 : slice [0, 1, 8, 9, 10] 13 14=false := by decide +kernel
theorem slice_15 : slice [0, 1, 8, 9, 10] 13 15=false := by decide +kernel
theorem slice_16 : slice [0, 1, 8, 9, 10] 13 16=false := by decide +kernel
theorem slice_17 : slice [0, 1, 8, 9, 10] 13 17=false := by decide +kernel
theorem slice_18 : slice [0, 1, 8, 9, 10] 13 18=false := by decide +kernel
theorem slice_19 : slice [0, 1, 8, 9, 10] 13 19=false := by decide +kernel
theorem slice_20 : slice [0, 1, 8, 9, 10] 13 20=false := by decide +kernel
theorem slice_21 : slice [0, 1, 8, 9, 10] 13 21=false := by decide +kernel
theorem slice_22 : slice [0, 1, 8, 9, 10] 13 22=false := by decide +kernel
theorem slice_23 : slice [0, 1, 8, 9, 10] 13 23=false := by decide +kernel
theorem slice_24 : slice [0, 1, 8, 9, 10] 13 24=false := by decide +kernel
theorem slice_25 : slice [0, 1, 8, 9, 10] 13 25=false := by decide +kernel
theorem slice_26 : slice [0, 1, 8, 9, 10] 13 26=false := by decide +kernel
theorem slice_27 : slice [0, 1, 8, 9, 10] 13 27=false := by decide +kernel

theorem checked : search [0, 1, 8, 9, 10] 13=false := by
  apply all_slices _ (by decide +kernel)
  intro b
  change Fin 28 at b
  fin_cases b
  · exact slice_0
  · exact slice_1
  · exact slice_2
  · exact slice_3
  · exact slice_4
  · exact slice_5
  · exact slice_6
  · exact slice_7
  · exact slice_8
  · exact slice_9
  · exact slice_10
  · exact slice_11
  · exact slice_12
  · exact slice_13
  · exact slice_14
  · exact slice_15
  · exact slice_16
  · exact slice_17
  · exact slice_18
  · exact slice_19
  · exact slice_20
  · exact slice_21
  · exact slice_22
  · exact slice_23
  · exact slice_24
  · exact slice_25
  · exact slice_26
  · exact slice_27

#print axioms checked
end Erdos556External.C13PentagonEdgeWindow6
