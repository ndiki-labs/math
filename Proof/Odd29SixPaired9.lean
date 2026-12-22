module
import all Odd29FanPairedRule

namespace Erdos556External.Odd29SixFan9
open Odd35LowPattern Odd34FanData Odd29FanRule Odd29FanPairedRule
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

def paired0 : List (PairRule 6) := [
  ⟨[(0,1),(1,2),(1,5),(1,7),(1,8),(2,3),(3,4),(3,7),(3,8),(4,5),(5,6),(1,0),(2,1),(5,1),(7,1),(8,1),(3,2),(4,3),(7,3),(8,3),(5,4),(6,5)], ⟨[0, 2, 7, 8], [], [((0,2),[some 0,none,some 2,some 3,some 7,some 1,some 5,some 6]),((0,7),[some 0,none,some 7,some 3,some 2,some 1,some 5,some 6]),((0,8),[some 0,none,some 8,some 3,some 2,some 1,some 5,some 6]),((2,7),[some 0,some 1,some 7,none,some 2,some 3,some 4,some 5,some 6]),((2,8),[some 0,some 1,some 8,none,some 2,some 3,some 4,some 5,some 6]),((7,8),[some 0,some 1,some 8,none,some 7,some 3,some 4,some 5,some 6])], [((7,8),[0, 1, 8, 7, 3, 4, 5, 6])]⟩, 1, 1⟩,
  ⟨[(0,1),(1,2),(1,7),(1,8),(2,3),(3,4),(3,5),(3,7),(4,5),(5,6),(1,0),(2,1),(7,1),(8,1),(3,2),(4,3),(5,3),(7,3),(5,4),(6,5)], ⟨[0, 2, 7, 8], [], [((0,2),[some 0,none,some 2,some 1,some 7,some 3,some 5,some 6]),((0,7),[some 0,none,some 7,some 1,some 2,some 3,some 5,some 6]),((0,8),[some 0,none,some 8,some 1,some 2,some 3,some 5,some 6]),((2,7),[some 0,some 1,some 7,none,some 2,some 3,some 5,some 6]),((2,8),[some 0,some 1,some 8,none,some 2,some 3,some 5,some 6]),((7,8),[some 0,some 1,some 8,none,some 7,some 3,some 5,some 6])], [((7,8),[0, 1, 8, 7, 3, 4, 5, 6])]⟩, 1, 1⟩,
  ⟨[(0,1),(0,2),(1,2),(2,3),(2,7),(2,8),(3,4),(4,5),(4,7),(5,6),(1,0),(2,0),(2,1),(3,2),(7,2),(8,2),(4,3),(5,4),(7,4),(6,5)], ⟨[0, 3, 7, 8], [], [((0,3),[some 0,none,some 3,some 2,some 7,some 4,some 5,some 6]),((0,7),[some 0,none,some 7,some 2,some 3,some 4,some 5,some 6]),((0,8),[some 0,none,some 8,some 2,some 3,some 4,some 5,some 6]),((3,7),[some 0,some 2,some 7,none,some 3,some 4,some 5,some 6]),((3,8),[some 0,some 2,some 8,none,some 3,some 4,some 5,some 6]),((7,8),[some 0,some 2,some 8,none,some 7,some 4,some 5,some 6])], [((7,8),[0, 1, 2, 8, 7, 4, 5, 6])]⟩, 2, 2⟩]
private theorem paired0Valid : (paired0.all fun D=>decide D.valid)=true := by decide +kernel

def paired : List (PairRule 6) := paired0
theorem pairedValid : (paired.all fun D=>decide D.valid)=true := by
  simp only [paired,List.all_append,paired0Valid,Bool.and_self]

end Erdos556External.Odd29SixFan9
