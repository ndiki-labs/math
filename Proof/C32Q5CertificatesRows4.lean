module
import all C32Q5Certificates

namespace Erdos556External.C32Q5Certificates
open C32WeakDetourData
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def row4 (j : Fin 14) : Option (Step 5) :=
  match j.val with
  | 4 => some (.pay 0 ⟨[0, 2, 3, 6],[7],[0, 1, 2, 3, 4, 6],[((0,2),[some 0,none,some 2,some 1,some 6,some 4,some 5]),((0,3),[some 0,none,some 3,some 2,some 1,some 6,some 4,some 5]),((0,6),[some 0,none,some 6,some 1,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 1,some 2,some 3,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((6,7),[some 0,some 1,some 6,none,some 7,some 4,some 5])],[((2,5),[0, 1, 6, 4, 3, 2, 5]),((0,3),[0, 3, 2, 1, 6, 4, 5]),((2,8),[0, 8, 2, 1, 6, 4, 5]),((3,8),[0, 8, 3, 2, 1, 6, 4, 5]),((6,8),[0, 8, 6, 1, 2, 3, 4, 5]),((7,8),[0, 8, 7, 1, 2, 3, 4, 5])]⟩)
  | _ => none

private theorem check4 : ∀ j : Fin 14, eligible (profile 4) (profile j) →
    Accepts (profile 4) (profile j) (row4 j) := by decide +kernel

theorem choose4 (j : Fin 14) (h : eligible (profile 4) (profile j)) :
    Certificate (profile 4) (profile j) :=
  accepts_certificate _ _ _ (check4 j h)

private def row5 (j : Fin 14) : Option (Step 5) :=
  match j.val with
  | 5 => some (.pay 0 ⟨[1, 2, 3, 6],[7, 8],[1, 2, 3, 4, 6],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((1,8),[some 0,some 8,none,some 1,some 2,some 3,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((2,8),[some 0,some 8,none,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((3,8),[some 0,some 8,none,some 3,some 2,some 6,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5]),((6,8),[some 0,some 8,none,some 6,some 2,some 3,some 4,some 5]),((7,8),[some 0,some 8,none,some 7,some 2,some 3,some 4,some 5])],[((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5]),((1,8),[0, 8, 1, 2, 3, 4, 5]),((3,8),[0, 8, 3, 2, 6, 4, 5]),((6,8),[0, 8, 6, 2, 3, 4, 5]),((7,8),[0, 8, 7, 2, 3, 4, 5])]⟩)
  | 6 => some (.pay 1 ⟨[1, 2, 3, 7],[5, 6],[1, 0, 7, 2, 3],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((1,5),[some 0,some 7,some 4,some 3,some 2,some 1,none,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((2,5),[some 0,some 7,some 4,some 3,some 2,none,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((3,5),[some 0,some 1,some 2,some 6,some 4,some 3,none,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((7,5),[some 0,some 1,some 2,some 3,some 4,some 7,none,some 5]),((7,6),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 4,some 6,none,some 5])],[((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5]),((2,8),[0, 1, 8, 2, 3, 4, 5]),((3,8),[0, 1, 8, 3, 2, 6, 4, 5]),((6,8),[0, 1, 8, 6, 2, 3, 4, 5]),((7,8),[0, 1, 8, 7, 2, 3, 4, 5]),((1,5),[0, 7, 4, 3, 2, 1, 5]),((5,8),[0, 7, 4, 3, 2, 1, 8, 5])]⟩)
  | _ => none

private theorem check5 : ∀ j : Fin 14, eligible (profile 5) (profile j) →
    Accepts (profile 5) (profile j) (row5 j) := by decide +kernel

theorem choose5 (j : Fin 14) (h : eligible (profile 5) (profile j)) :
    Certificate (profile 5) (profile j) :=
  accepts_certificate _ _ _ (check5 j h)

private def row6 (j : Fin 14) : Option (Step 5) :=
  match j.val with
  | 0 => some (.pay 1 ⟨[1, 2, 3, 6],[5, 7],[1, 0, 6, 2, 3],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,5),[some 0,some 6,some 4,some 3,some 2,some 1,none,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((2,5),[some 0,some 6,some 4,some 3,some 2,none,some 5]),((2,7),[some 0,some 7,none,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,5),[some 0,some 1,some 2,some 6,some 4,some 3,none,some 5]),((3,7),[some 0,some 1,some 2,some 7,none,some 3,some 4,some 5]),((6,5),[some 0,some 1,some 2,some 3,some 4,some 6,none,some 5]),((6,7),[some 0,some 1,some 2,some 7,none,some 6,some 4,some 5]),((5,7),[some 0,some 6,some 4,some 3,some 2,some 7,none,some 5])],[((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 7, 6, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5]),((2,8),[0, 1, 8, 2, 3, 4, 5]),((3,8),[0, 1, 8, 3, 2, 6, 4, 5]),((6,8),[0, 1, 8, 6, 2, 3, 4, 5]),((7,8),[0, 1, 8, 7, 2, 3, 4, 5]),((1,5),[0, 6, 4, 3, 2, 1, 5]),((5,8),[0, 6, 4, 3, 2, 1, 8, 5])]⟩)
  | 3 => some (.pay 1 ⟨[1, 2, 3, 6],[5, 7],[1, 0, 6, 2, 3],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,5),[some 0,some 6,some 4,some 3,some 2,some 1,none,some 5]),((1,7),[some 0,some 6,some 2,some 1,none,some 7,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((2,5),[some 0,some 6,some 4,some 3,some 2,none,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,5),[some 0,some 1,some 2,some 6,some 4,some 3,none,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((6,5),[some 0,some 1,some 2,some 3,some 4,some 6,none,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 4,some 7,none,some 5])],[((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5]),((2,8),[0, 1, 8, 2, 3, 4, 5]),((3,8),[0, 1, 8, 3, 2, 6, 4, 5]),((6,8),[0, 1, 8, 6, 2, 3, 4, 5]),((7,8),[0, 6, 2, 1, 8, 7, 4, 5]),((1,5),[0, 6, 4, 3, 2, 1, 5]),((5,8),[0, 6, 4, 3, 2, 1, 8, 5])]⟩)
  | 5 => some (.pay 1 ⟨[1, 2, 3, 6],[5, 7],[1, 0, 6, 2, 3],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,5),[some 0,some 6,some 4,some 3,some 2,some 1,none,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((2,5),[some 0,some 6,some 4,some 3,some 2,none,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,5),[some 0,some 1,some 2,some 6,some 4,some 3,none,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((6,5),[some 0,some 1,some 2,some 3,some 4,some 6,none,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 4,some 7,none,some 5])],[((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5]),((2,8),[0, 1, 8, 2, 3, 4, 5]),((3,8),[0, 1, 8, 3, 2, 6, 4, 5]),((6,8),[0, 1, 8, 6, 2, 3, 4, 5]),((7,8),[0, 1, 8, 7, 2, 3, 4, 5]),((1,5),[0, 6, 4, 3, 2, 1, 5]),((5,8),[0, 6, 4, 3, 2, 1, 8, 5])]⟩)
  | 6 => some (.pay 1 ⟨[1, 2, 3, 6],[5, 7],[1, 0, 6, 2, 3],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,5),[some 0,some 6,some 4,some 3,some 2,some 1,none,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((2,5),[some 0,some 6,some 4,some 3,some 2,none,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,5),[some 0,some 1,some 2,some 6,some 4,some 3,none,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((6,5),[some 0,some 1,some 2,some 3,some 4,some 6,none,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 4,some 7,none,some 5])],[((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5]),((2,8),[0, 1, 8, 2, 3, 4, 5]),((3,8),[0, 1, 8, 3, 2, 6, 4, 5]),((6,8),[0, 1, 8, 6, 2, 3, 4, 5]),((7,8),[0, 1, 8, 7, 2, 3, 4, 5]),((1,5),[0, 6, 4, 3, 2, 1, 5]),((5,8),[0, 6, 4, 3, 2, 1, 8, 5])]⟩)
  | 10 => some (.direct 1 [0, 6, 4, 3, 2, 7, 5])
  | _ => none

private theorem check6 : ∀ j : Fin 14, eligible (profile 6) (profile j) →
    Accepts (profile 6) (profile j) (row6 j) := by decide +kernel

theorem choose6 (j : Fin 14) (h : eligible (profile 6) (profile j)) :
    Certificate (profile 6) (profile j) :=
  accepts_certificate _ _ _ (check6 j h)

private def row7 (j : Fin 14) : Option (Step 5) :=
  match j.val with
  | _ => none

private theorem check7 : ∀ j : Fin 14, eligible (profile 7) (profile j) →
    Accepts (profile 7) (profile j) (row7 j) := by decide +kernel

theorem choose7 (j : Fin 14) (h : eligible (profile 7) (profile j)) :
    Certificate (profile 7) (profile j) :=
  accepts_certificate _ _ _ (check7 j h)

end Erdos556External.C32Q5Certificates
