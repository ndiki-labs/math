module
import all C32Q5Certificates

namespace Erdos556External.C32Q5Certificates
open C32WeakDetourData
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def row12 (j : Fin 14) : Option (Step 5) :=
  match j.val with
  | 1 => some (.pay 1 ⟨[1, 2, 4, 6],[7],[1, 2, 3, 4, 5, 6],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 6,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((2,4),[some 0,some 1,some 2,none,some 4,some 3,some 6,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 4,none,some 6,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 7,none,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 3,some 7,none,some 6,some 5])],[((6,7),[0, 1, 2, 3, 7, 6, 5]),((2,4),[0, 1, 2, 4, 3, 6, 5]),((2,8),[0, 1, 8, 2, 3, 4, 5]),((4,8),[0, 1, 8, 4, 3, 6, 5]),((6,8),[0, 1, 8, 6, 3, 4, 5]),((7,8),[0, 1, 8, 7, 3, 4, 5]),((1,4),[0, 6, 3, 2, 1, 4, 5])]⟩)
  | 12 => some (.pay 1 ⟨[2, 3, 4, 6],[7, 8],[2, 3, 4, 5, 6],[((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,4),[some 0,some 1,some 2,none,some 4,some 3,some 6,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((2,8),[some 0,some 1,some 8,none,some 2,some 3,some 4,some 5]),((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 5]),((3,8),[some 0,some 1,some 8,none,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 4,none,some 6,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 5]),((4,8),[some 0,some 1,some 8,none,some 4,some 3,some 6,some 5]),((6,7),[some 0,some 1,some 2,some 3,some 6,none,some 7,some 5]),((6,8),[some 0,some 1,some 8,none,some 6,some 3,some 4,some 5]),((7,8),[some 0,some 1,some 8,none,some 7,some 3,some 4,some 5])],[((6,7),[0, 1, 2, 3, 6, 7, 5]),((2,4),[0, 1, 2, 4, 3, 6, 5]),((2,8),[0, 1, 8, 2, 3, 4, 5]),((4,8),[0, 1, 8, 4, 3, 6, 5]),((6,8),[0, 1, 8, 6, 3, 4, 5]),((7,8),[0, 1, 8, 7, 3, 4, 5]),((1,4),[0, 6, 3, 2, 1, 4, 5]),((5,8),[0, 6, 3, 2, 1, 8, 5]),((0,8),[0, 8, 1, 2, 3, 4, 5])]⟩)
  | _ => none

private theorem check12 : ∀ j : Fin 14, eligible (profile 12) (profile j) →
    Accepts (profile 12) (profile j) (row12 j) := by decide +kernel

theorem choose12 (j : Fin 14) (h : eligible (profile 12) (profile j)) :
    Certificate (profile 12) (profile j) :=
  accepts_certificate _ _ _ (check12 j h)

private def row13 (j : Fin 14) : Option (Step 5) :=
  match j.val with
  | 2 => some (.pay 0 ⟨[0, 1, 2, 4],[6, 7],[0, 1, 2, 3, 4],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,2),[some 0,none,some 2,some 1,some 6,some 3,some 4,some 5]),((0,4),[some 0,none,some 4,some 3,some 2,some 1,some 6,some 5]),((0,6),[some 0,none,some 6,some 1,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 1,some 2,some 3,some 4,some 5]),((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 6,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((2,4),[some 0,some 1,some 2,none,some 4,some 3,some 6,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 4,none,some 6,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 7,none,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 3,some 7,none,some 6,some 5])],[((6,7),[0, 1, 2, 3, 7, 6, 5]),((2,4),[0, 1, 2, 4, 3, 6, 5]),((0,2),[0, 2, 1, 6, 3, 4, 5]),((0,4),[0, 4, 3, 2, 1, 6, 5]),((1,8),[0, 8, 1, 2, 3, 4, 5]),((2,8),[0, 8, 2, 1, 6, 3, 4, 5]),((4,8),[0, 8, 4, 3, 2, 1, 6, 5]),((6,8),[0, 8, 6, 1, 2, 3, 4, 5]),((7,8),[0, 8, 7, 1, 2, 3, 4, 5])]⟩)
  | 13 => some (.pay 0 ⟨[0, 1, 2, 4],[6, 7],[0, 1, 2, 3, 4],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,2),[some 0,none,some 2,some 1,some 6,some 3,some 4,some 5]),((0,4),[some 0,none,some 4,some 3,some 2,some 1,some 6,some 5]),((0,6),[some 0,none,some 6,some 1,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 1,some 2,some 3,some 4,some 5]),((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 6,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((2,4),[some 0,some 1,some 2,none,some 4,some 3,some 6,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 4,none,some 6,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 5]),((6,7),[some 0,some 1,some 2,some 3,some 6,none,some 7,some 5])],[((6,7),[0, 1, 2, 3, 6, 7, 5]),((2,4),[0, 1, 2, 4, 3, 6, 5]),((0,2),[0, 2, 1, 6, 3, 4, 5]),((0,4),[0, 4, 3, 2, 1, 6, 5]),((1,8),[0, 8, 1, 2, 3, 4, 5]),((2,8),[0, 8, 2, 1, 6, 3, 4, 5]),((4,8),[0, 8, 4, 3, 2, 1, 6, 5]),((6,8),[0, 8, 6, 1, 2, 3, 4, 5]),((7,8),[0, 8, 7, 1, 2, 3, 4, 5])]⟩)
  | _ => none

private theorem check13 : ∀ j : Fin 14, eligible (profile 13) (profile j) →
    Accepts (profile 13) (profile j) (row13 j) := by decide +kernel

theorem choose13 (j : Fin 14) (h : eligible (profile 13) (profile j)) :
    Certificate (profile 13) (profile j) :=
  accepts_certificate _ _ _ (check13 j h)

end Erdos556External.C32Q5Certificates
