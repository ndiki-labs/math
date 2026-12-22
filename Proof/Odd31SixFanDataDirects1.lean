module
import all Odd31FanRule

namespace Erdos556External.Odd31SixFanCatalogue10
open Odd31FanRule Odd35LocalRoute Odd34FanData
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

def directs1 : List (DirectRule 6) := [
  ⟨[(0,8),(1,2),(1,6),(2,3),(3,4),(4,5),(5,8),(8,0),(2,1),(6,1),(3,2),(4,3),(5,4),(8,5)], [0, 8, 5, 4, 3, 2, 1, 6]⟩,
  ⟨[(0,3),(1,2),(1,7),(2,3),(4,5),(4,7),(5,6),(3,0),(2,1),(7,1),(3,2),(5,4),(7,4),(6,5)], [0, 3, 2, 1, 7, 4, 5, 6]⟩,
  ⟨[(0,1),(1,2),(2,5),(3,4),(3,7),(4,5),(6,7),(1,0),(2,1),(5,2),(4,3),(7,3),(5,4),(7,6)], [0, 1, 2, 5, 4, 3, 7, 6]⟩,
  ⟨[(0,7),(1,4),(1,5),(2,3),(2,7),(3,4),(5,6),(7,0),(4,1),(5,1),(3,2),(7,2),(4,3),(6,5)], [0, 7, 2, 3, 4, 1, 5, 6]⟩,
  ⟨[(0,7),(1,2),(1,6),(2,3),(3,4),(4,5),(5,7),(7,0),(2,1),(6,1),(3,2),(4,3),(5,4),(7,5)], [0, 7, 5, 4, 3, 2, 1, 6]⟩,
  ⟨[(0,1),(1,7),(2,3),(2,6),(3,4),(4,5),(5,7),(1,0),(7,1),(3,2),(6,2),(4,3),(5,4),(7,5)], [0, 1, 7, 5, 4, 3, 2, 6]⟩,
  ⟨[(0,7),(1,2),(1,3),(2,4),(3,7),(4,5),(5,6),(7,0),(2,1),(3,1),(4,2),(7,3),(5,4),(6,5)], [0, 7, 3, 1, 2, 4, 5, 6]⟩,
  ⟨[(0,7),(1,2),(1,5),(2,6),(3,4),(3,7),(4,5),(7,0),(2,1),(5,1),(6,2),(4,3),(7,3),(5,4)], [0, 7, 3, 4, 5, 1, 2, 6]⟩
]

theorem directs1Valid : (directs1.all fun D=>decide D.valid)=true := by
  apply List.all_eq_true.mpr
  intro D member
  simp only [directs1,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply decide_eq_true
  all_goals
    unfold DirectRule.valid Detour Chain
    refine ⟨by decide,by decide,rfl,rfl,by decide,?_⟩
    intro j
    fin_cases j <;> decide

end Erdos556External.Odd31SixFanCatalogue10
