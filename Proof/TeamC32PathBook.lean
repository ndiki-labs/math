module
import all TeamC32CutAssembly
import all TeamC32Bicycle
import all TeamC32PathCells64
import all TeamC32PathCells72
import all TeamC32PathCells80
import all TeamC32PathCells88
import all TeamC32PathCells96
import all TeamC32PathCells104
import all TeamC32PathCells112
import all TeamC32PathCells120

namespace Erdos556External.TeamC32PathBook

open TeamC32CutData (profile)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem plan64 (s : Nat) (lo : 64≤s) (hi : s<72) :
    Nonempty (TeamC32CyclicNumbers.OrderPlan s (profile.degree s) (profile.links s)) := by
  have exactOrder : s=64 ∨ s=65 ∨ s=66 ∨ s=67 ∨ s=68 ∨ s=69 ∨ s=70 ∨ s=71 := by omega
  rcases exactOrder with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨TeamC32PathCells.row64⟩
  · exact ⟨TeamC32PathCells.row65⟩
  · exact ⟨TeamC32PathCells.row66⟩
  · exact ⟨TeamC32PathCells.row67⟩
  · exact ⟨TeamC32PathCells.row68⟩
  · exact ⟨TeamC32PathCells.row69⟩
  · exact ⟨TeamC32PathCells.row70⟩
  · exact ⟨TeamC32PathCells.row71⟩

private theorem plan72 (s : Nat) (lo : 72≤s) (hi : s<80) :
    Nonempty (TeamC32CyclicNumbers.OrderPlan s (profile.degree s) (profile.links s)) := by
  have exactOrder : s=72 ∨ s=73 ∨ s=74 ∨ s=75 ∨ s=76 ∨ s=77 ∨ s=78 ∨ s=79 := by omega
  rcases exactOrder with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨TeamC32PathCells.row72⟩
  · exact ⟨TeamC32PathCells.row73⟩
  · exact ⟨TeamC32PathCells.row74⟩
  · exact ⟨TeamC32PathCells.row75⟩
  · exact ⟨TeamC32PathCells.row76⟩
  · exact ⟨TeamC32PathCells.row77⟩
  · exact ⟨TeamC32PathCells.row78⟩
  · exact ⟨TeamC32PathCells.row79⟩

private theorem plan80 (s : Nat) (lo : 80≤s) (hi : s<88) :
    Nonempty (TeamC32CyclicNumbers.OrderPlan s (profile.degree s) (profile.links s)) := by
  have exactOrder : s=80 ∨ s=81 ∨ s=82 ∨ s=83 ∨ s=84 ∨ s=85 ∨ s=86 ∨ s=87 := by omega
  rcases exactOrder with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨TeamC32PathCells.row80⟩
  · exact ⟨TeamC32PathCells.row81⟩
  · exact ⟨TeamC32PathCells.row82⟩
  · exact ⟨TeamC32PathCells.row83⟩
  · exact ⟨TeamC32PathCells.row84⟩
  · exact ⟨TeamC32PathCells.row85⟩
  · exact ⟨TeamC32PathCells.row86⟩
  · exact ⟨TeamC32PathCells.row87⟩

private theorem plan88 (s : Nat) (lo : 88≤s) (hi : s<96) :
    Nonempty (TeamC32CyclicNumbers.OrderPlan s (profile.degree s) (profile.links s)) := by
  have exactOrder : s=88 ∨ s=89 ∨ s=90 ∨ s=91 ∨ s=92 ∨ s=93 ∨ s=94 ∨ s=95 := by omega
  rcases exactOrder with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨TeamC32PathCells.row88⟩
  · exact ⟨TeamC32PathCells.row89⟩
  · exact ⟨TeamC32PathCells.row90⟩
  · exact ⟨TeamC32PathCells.row91⟩
  · exact ⟨TeamC32PathCells.row92⟩
  · exact ⟨TeamC32PathCells.row93⟩
  · exact ⟨TeamC32PathCells.row94⟩
  · exact ⟨TeamC32PathCells.row95⟩

private theorem plan96 (s : Nat) (lo : 96≤s) (hi : s<104) :
    Nonempty (TeamC32CyclicNumbers.OrderPlan s (profile.degree s) (profile.links s)) := by
  have exactOrder : s=96 ∨ s=97 ∨ s=98 ∨ s=99 ∨ s=100 ∨ s=101 ∨ s=102 ∨ s=103 := by omega
  rcases exactOrder with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨TeamC32PathCells.row96⟩
  · exact ⟨TeamC32PathCells.row97⟩
  · exact ⟨TeamC32PathCells.row98⟩
  · exact ⟨TeamC32PathCells.row99⟩
  · exact ⟨TeamC32PathCells.row100⟩
  · exact ⟨TeamC32PathCells.row101⟩
  · exact ⟨TeamC32PathCells.row102⟩
  · exact ⟨TeamC32PathCells.row103⟩

private theorem plan104 (s : Nat) (lo : 104≤s) (hi : s<112) :
    Nonempty (TeamC32CyclicNumbers.OrderPlan s (profile.degree s) (profile.links s)) := by
  have exactOrder : s=104 ∨ s=105 ∨ s=106 ∨ s=107 ∨ s=108 ∨ s=109 ∨ s=110 ∨ s=111 := by omega
  rcases exactOrder with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨TeamC32PathCells.row104⟩
  · exact ⟨TeamC32PathCells.row105⟩
  · exact ⟨TeamC32PathCells.row106⟩
  · exact ⟨TeamC32PathCells.row107⟩
  · exact ⟨TeamC32PathCells.row108⟩
  · exact ⟨TeamC32PathCells.row109⟩
  · exact ⟨TeamC32PathCells.row110⟩
  · exact ⟨TeamC32PathCells.row111⟩

private theorem plan112 (s : Nat) (lo : 112≤s) (hi : s<120) :
    Nonempty (TeamC32CyclicNumbers.OrderPlan s (profile.degree s) (profile.links s)) := by
  have exactOrder : s=112 ∨ s=113 ∨ s=114 ∨ s=115 ∨ s=116 ∨ s=117 ∨ s=118 ∨ s=119 := by omega
  rcases exactOrder with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨TeamC32PathCells.row112⟩
  · exact ⟨TeamC32PathCells.row113⟩
  · exact ⟨TeamC32PathCells.row114⟩
  · exact ⟨TeamC32PathCells.row115⟩
  · exact ⟨TeamC32PathCells.row116⟩
  · exact ⟨TeamC32PathCells.row117⟩
  · exact ⟨TeamC32PathCells.row118⟩
  · exact ⟨TeamC32PathCells.row119⟩

private theorem plan120 (s : Nat) (lo : 120≤s) (hi : s<126) :
    Nonempty (TeamC32CyclicNumbers.OrderPlan s (profile.degree s) (profile.links s)) := by
  have exactOrder : s=120 ∨ s=121 ∨ s=122 ∨ s=123 ∨ s=124 ∨ s=125 := by omega
  rcases exactOrder with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨TeamC32PathCells.row120⟩
  · exact ⟨TeamC32PathCells.row121⟩
  · exact ⟨TeamC32PathCells.row122⟩
  · exact ⟨TeamC32PathCells.row123⟩
  · exact ⟨TeamC32PathCells.row124⟩
  · exact ⟨TeamC32PathCells.row125⟩

theorem plan (s : Nat) (lo : 64≤s) (hi : s<126) :
    Nonempty (TeamC32CyclicNumbers.OrderPlan s (profile.degree s) (profile.links s)) := by
  by_cases below72 : s<72
  · exact plan64 s (by omega) below72
  by_cases below80 : s<80
  · exact plan72 s (by omega) below80
  by_cases below88 : s<88
  · exact plan80 s (by omega) below88
  by_cases below96 : s<96
  · exact plan88 s (by omega) below96
  by_cases below104 : s<104
  · exact plan96 s (by omega) below104
  by_cases below112 : s<112
  · exact plan104 s (by omega) below112
  by_cases below120 : s<120
  · exact plan112 s (by omega) below120
  exact plan120 s (by omega) hi

#print axioms plan

end Erdos556External.TeamC32PathBook
