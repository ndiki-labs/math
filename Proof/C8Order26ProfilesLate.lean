module
import all C8Order26ProfileBase

namespace Erdos556External.C8Order26Profiles
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem p18_0_0 : sliceOK 18 [0,0] 0=true := by decide +kernel

private theorem p18_0_1 : sliceOK 18 [0,1] 1=true := by decide +kernel

private theorem p18_0_2 : sliceOK 18 [0,2] 2=true := by decide +kernel

private theorem p18_0_3 : sliceOK 18 [0,3] 3=true := by decide +kernel

private theorem p18_0_4 : sliceOK 18 [0,4] 4=true := by decide +kernel

private theorem p18_0_5 : sliceOK 18 [0,5] 5=true := by decide +kernel

private theorem p18_0_6 : sliceOK 18 [0,6] 6=true := by decide +kernel

private theorem p18_0 : sliceOK 18 [0] 0=true := by
  apply split_slice [0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p18_0_0
  · exact p18_0_1
  · exact p18_0_2
  · exact p18_0_3
  · exact p18_0_4
  · exact p18_0_5
  · exact p18_0_6

private theorem p18_1 : sliceOK 18 [1] 1=true := by decide +kernel

private theorem p18_2 : sliceOK 18 [2] 2=true := by decide +kernel

private theorem p18_3 : sliceOK 18 [3] 3=true := by decide +kernel

private theorem p18_4 : sliceOK 18 [4] 4=true := by decide +kernel

private theorem p18_5 : sliceOK 18 [5] 5=true := by decide +kernel

private theorem p18_6 : sliceOK 18 [6] 6=true := by decide +kernel

theorem whole18 : sliceOK 18 [] 0=true := by
  apply split_slice [] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤6 at hi
  have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p18_0
  · exact p18_1
  · exact p18_2
  · exact p18_3
  · exact p18_4
  · exact p18_5
  · exact p18_6

private theorem p19_0_0 : sliceOK 19 [0,0] 0=true := by decide +kernel

private theorem p19_0_1 : sliceOK 19 [0,1] 1=true := by decide +kernel

private theorem p19_0_2 : sliceOK 19 [0,2] 2=true := by decide +kernel

private theorem p19_0_3 : sliceOK 19 [0,3] 3=true := by decide +kernel

private theorem p19_0_4 : sliceOK 19 [0,4] 4=true := by decide +kernel

private theorem p19_0_5 : sliceOK 19 [0,5] 5=true := by decide +kernel

private theorem p19_0_6 : sliceOK 19 [0,6] 6=true := by decide +kernel

private theorem p19_0_7 : sliceOK 19 [0,7] 7=true := by decide +kernel

private theorem p19_0_8 : sliceOK 19 [0,8] 8=true := by decide +kernel

private theorem p19_0 : sliceOK 19 [0] 0=true := by
  apply split_slice [0] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤8 at hi
  have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p19_0_0
  · exact p19_0_1
  · exact p19_0_2
  · exact p19_0_3
  · exact p19_0_4
  · exact p19_0_5
  · exact p19_0_6
  · exact p19_0_7
  · exact p19_0_8

private theorem p19_1_1 : sliceOK 19 [1,1] 1=true := by decide +kernel

private theorem p19_1_2 : sliceOK 19 [1,2] 2=true := by decide +kernel

private theorem p19_1_3 : sliceOK 19 [1,3] 3=true := by decide +kernel

private theorem p19_1_4 : sliceOK 19 [1,4] 4=true := by decide +kernel

private theorem p19_1_5 : sliceOK 19 [1,5] 5=true := by decide +kernel

private theorem p19_1_6 : sliceOK 19 [1,6] 6=true := by decide +kernel

private theorem p19_1_7 : sliceOK 19 [1,7] 7=true := by decide +kernel

private theorem p19_1_8 : sliceOK 19 [1,8] 8=true := by decide +kernel

private theorem p19_1 : sliceOK 19 [1] 1=true := by
  apply split_slice [1] 1 (by decide)
  intro a lo hi
  change 1≤a at lo
  change a≤8 at hi
  have cases : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p19_1_1
  · exact p19_1_2
  · exact p19_1_3
  · exact p19_1_4
  · exact p19_1_5
  · exact p19_1_6
  · exact p19_1_7
  · exact p19_1_8

private theorem p19_2 : sliceOK 19 [2] 2=true := by decide +kernel

private theorem p19_3 : sliceOK 19 [3] 3=true := by decide +kernel

private theorem p19_4 : sliceOK 19 [4] 4=true := by decide +kernel

private theorem p19_5 : sliceOK 19 [5] 5=true := by decide +kernel

private theorem p19_6 : sliceOK 19 [6] 6=true := by decide +kernel

private theorem p19_7 : sliceOK 19 [7] 7=true := by decide +kernel

private theorem p19_8 : sliceOK 19 [8] 8=true := by decide +kernel

theorem whole19 : sliceOK 19 [] 0=true := by
  apply split_slice [] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤8 at hi
  have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p19_0
  · exact p19_1
  · exact p19_2
  · exact p19_3
  · exact p19_4
  · exact p19_5
  · exact p19_6
  · exact p19_7
  · exact p19_8

private theorem p20_0 : sliceOK 20 [0] 0=true := by decide +kernel

private theorem p20_1 : sliceOK 20 [1] 1=true := by decide +kernel

private theorem p20_2 : sliceOK 20 [2] 2=true := by decide +kernel

private theorem p20_3 : sliceOK 20 [3] 3=true := by decide +kernel

private theorem p20_4 : sliceOK 20 [4] 4=true := by decide +kernel

private theorem p20_5 : sliceOK 20 [5] 5=true := by decide +kernel

private theorem p20_6 : sliceOK 20 [6] 6=true := by decide +kernel

private theorem p20_7 : sliceOK 20 [7] 7=true := by decide +kernel

private theorem p20_8 : sliceOK 20 [8] 8=true := by decide +kernel

theorem whole20 : sliceOK 20 [] 0=true := by
  apply split_slice [] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤8 at hi
  have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p20_0
  · exact p20_1
  · exact p20_2
  · exact p20_3
  · exact p20_4
  · exact p20_5
  · exact p20_6
  · exact p20_7
  · exact p20_8

private theorem p21_0 : sliceOK 21 [0] 0=true := by decide +kernel

private theorem p21_1 : sliceOK 21 [1] 1=true := by decide +kernel

private theorem p21_2 : sliceOK 21 [2] 2=true := by decide +kernel

private theorem p21_3 : sliceOK 21 [3] 3=true := by decide +kernel

private theorem p21_4 : sliceOK 21 [4] 4=true := by decide +kernel

private theorem p21_5 : sliceOK 21 [5] 5=true := by decide +kernel

private theorem p21_6 : sliceOK 21 [6] 6=true := by decide +kernel

private theorem p21_7 : sliceOK 21 [7] 7=true := by decide +kernel

private theorem p21_8 : sliceOK 21 [8] 8=true := by decide +kernel

private theorem p21_9 : sliceOK 21 [9] 9=true := by decide +kernel

theorem whole21 : sliceOK 21 [] 0=true := by
  apply split_slice [] 0 (by decide)
  intro a lo hi
  change 0≤a at lo
  change a≤9 at hi
  have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact p21_0
  · exact p21_1
  · exact p21_2
  · exact p21_3
  · exact p21_4
  · exact p21_5
  · exact p21_6
  · exact p21_7
  · exact p21_8
  · exact p21_9

theorem whole22 : sliceOK 22 [] 0=true := by decide +kernel

theorem whole23 : sliceOK 23 [] 0=true := by decide +kernel

theorem whole24 : sliceOK 24 [] 0=true := by decide +kernel

theorem whole25 : sliceOK 25 [] 0=true := by decide +kernel

end Erdos556External.C8Order26Profiles
