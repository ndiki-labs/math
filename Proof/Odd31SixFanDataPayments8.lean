module
import all Odd31FanRule

namespace Erdos556External.Odd31SixFanCatalogue10
open Odd31FanRule Odd35LocalRoute Odd34FanData
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

def payments8 : List (PayRule 6) := [
  ⟨[(0,1),(0,7),(1,2),(1,6),(2,3),(2,4),(3,4),(3,7),(3,8),(4,5),(5,6),(1,0),(7,0),(2,1),(6,1),(3,2),(4,2),(4,3),(7,3),(8,3),(5,4),(6,5)], ⟨[0, 1, 5, 7, 8], [5, 6, 1, 0, 7, 3, 8], [((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5,some 6]),((0,5),[some 0,none,some 5,some 4,some 3,some 2,some 1,some 6]),((0,7),[some 0,none,some 7,some 3,some 4,some 2,some 1,some 6]),((0,8),[some 0,none,some 8,some 3,some 4,some 2,some 1,some 6]),((1,5),[some 0,some 7,some 3,some 4,some 5,none,some 1,some 6]),((1,7),[some 0,some 7,none,some 1,some 2,some 4,some 5,some 6]),((1,8),[some 0,some 1,none,some 8,some 3,some 4,some 5,some 6]),((5,7),[some 0,some 7,none,some 5,some 4,some 2,some 1,some 6]),((5,8),[some 0,some 1,some 2,some 3,some 8,none,some 5,some 6]),((7,8),[some 0,some 7,none,some 8,some 3,some 2,some 1,some 6])], []⟩⟩,
  ⟨[(0,1),(1,2),(1,5),(1,6),(2,3),(3,4),(3,8),(4,5),(5,6),(5,8),(1,0),(2,1),(5,1),(6,1),(3,2),(4,3),(8,3),(5,4),(6,5),(8,5)], ⟨[0, 1, 2, 4, 8], [0, 1, 2, 3, 4, 5, 8], [((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5,some 6]),((0,2),[some 0,none,some 2,some 3,some 4,some 5,some 1,some 6]),((0,4),[some 0,none,some 4,some 3,some 2,some 1,some 5,some 6]),((0,8),[some 0,none,some 8,some 5,some 4,some 3,some 2,some 1,some 6]),((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5,some 6]),((1,4),[some 0,some 1,none,some 4,some 3,some 8,some 5,some 6]),((1,8),[some 0,some 1,none,some 8,some 3,some 4,some 5,some 6]),((2,4),[some 0,some 1,some 2,none,some 4,some 3,some 8,some 5,some 6]),((2,8),[some 0,some 1,some 2,none,some 8,some 3,some 4,some 5,some 6]),((4,8),[some 0,some 1,some 2,some 3,some 8,none,some 4,some 5,some 6])], []⟩⟩,
  ⟨[(0,1),(0,3),(1,2),(1,7),(1,8),(2,3),(3,4),(3,7),(4,5),(5,6),(5,8),(1,0),(3,0),(2,1),(7,1),(8,1),(3,2),(4,3),(7,3),(5,4),(6,5),(8,5)], ⟨[0, 1, 2, 4, 8], [0, 1, 2, 3, 4, 5, 8], [((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5,some 6]),((0,2),[some 0,none,some 2,some 1,some 7,some 3,some 4,some 5,some 6]),((0,4),[some 0,none,some 4,some 3,some 2,some 1,some 8,some 5,some 6]),((0,8),[some 0,none,some 8,some 1,some 2,some 3,some 4,some 5,some 6]),((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5,some 6]),((1,4),[some 0,some 3,some 2,some 1,none,some 4,some 5,some 6]),((1,8),[some 0,some 3,some 2,some 1,none,some 8,some 5,some 6]),((2,4),[some 0,some 3,some 7,some 1,some 2,none,some 4,some 5,some 6]),((2,8),[some 0,some 1,some 8,none,some 2,some 3,some 4,some 5,some 6]),((4,8),[some 0,some 3,some 2,some 1,some 8,none,some 4,some 5,some 6])], []⟩⟩,
  ⟨[(0,1),(1,2),(1,3),(1,8),(2,3),(3,4),(3,5),(3,8),(4,5),(5,6),(6,8),(1,0),(2,1),(3,1),(8,1),(3,2),(4,3),(5,3),(8,3),(5,4),(6,5),(8,6)], ⟨[0, 1, 2, 4, 5], [0, 1, 2, 3, 4, 5], [((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5,some 6]),((0,2),[some 0,none,some 2,some 1,some 3,some 4,some 5,some 6]),((0,4),[some 0,none,some 4,some 3,some 2,some 1,some 8,some 6]),((0,5),[some 0,none,some 5,some 4,some 3,some 1,some 8,some 6]),((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5,some 6]),((1,4),[some 0,some 1,none,some 4,some 5,some 3,some 8,some 6]),((1,5),[some 0,some 1,none,some 5,some 4,some 3,some 8,some 6]),((2,4),[some 0,some 1,some 2,none,some 4,some 3,some 5,some 6]),((2,5),[some 0,some 1,some 8,some 3,some 2,none,some 5,some 6]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5,some 6])], []⟩⟩
]

theorem payments8Valid : (payments8.all fun D=>decide D.valid)=true := by
  apply List.all_eq_true.mpr
  intro D member
  simp only [payments8,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl <;> apply decide_eq_true
  all_goals
    unfold PayRule.valid
    refine ⟨by decide,by decide,⟨by decide,?_⟩,?_,?_⟩
    · intro i
      fin_cases i <;> decide
    · apply List.all_eq_true.mpr
      intro a ha
      apply List.all_eq_true.mpr
      intro b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      rcases ha with rfl|rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl|rfl
      all_goals
        apply decide_eq_true
        intro ne
        first
        | exact (ne rfl).elim
        | unfold Detour Chain
          refine ⟨by decide,by decide,rfl,rfl,by decide,?_⟩
          intro i
          fin_cases i <;> decide
    · decide

end Erdos556External.Odd31SixFanCatalogue10
