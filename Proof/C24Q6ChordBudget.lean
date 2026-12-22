module
import all C24ChordBudgetData

namespace Erdos556External.C24ChordBudgetData
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def chords6 : Chords 6 := [(1,3), (2,4)]
def rules6 : Routes 6 := #[
  [],
  [((0,2),1698894448), ((2,4),1699160848)],
  [((1,3),1698838288), ((3,5),1702052368)],
  [((0,2),1698894448), ((0,3),1698829168), ((1,3),1698838288), ((2,4),1699160848), ((2,5),1701987088), ((3,5),1702052368)]
]
theorem budget6 (mask : Fin 4) : Charge chords6 rules6 mask.val 42 := by
  revert mask
  decide +kernel
theorem routes6 (mask : Fin 4) (i j : Fin 6) : Valid chords6 rules6 mask.val i j := by
  revert mask i j
  decide +kernel
#print axioms budget6
#print axioms routes6
end Erdos556External.C24ChordBudgetData
