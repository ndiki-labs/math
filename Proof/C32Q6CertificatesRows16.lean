module
import all C32Q6Certificates

namespace Erdos556External.C32Q6Certificates
open C32WeakDetourData
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def row16 (j : Fin 26) : Option (Step 6) :=
  match j.val with
  | _ => none

private theorem check16 : ∀ j : Fin 26, eligible (profile 16) (profile j) →
    Accepts (profile 16) (profile j) (row16 j) := by decide +kernel

theorem choose16 (j : Fin 26) (h : eligible (profile 16) (profile j)) :
    Certificate (profile 16) (profile j) :=
  accepts_certificate _ _ _ (check16 j h)

private def row17 (j : Fin 26) : Option (Step 6) :=
  match j.val with
  | 0 => some (.pay 1 ⟨[0, 1, 5, 7, 8],[],[1, 0, 8, 2, 7, 6, 5],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5,some 6]),((0,5),[some 0,none,some 5,some 4,some 3,some 2,some 7,some 6]),((0,7),[some 0,none,some 7,some 2,some 3,some 4,some 5,some 6]),((0,8),[some 0,none,some 8,some 2,some 3,some 4,some 5,some 6]),((1,5),[some 0,some 1,none,some 5,some 4,some 3,some 2,some 7,some 6]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5,some 6]),((1,8),[some 0,some 1,none,some 8,some 2,some 3,some 4,some 5,some 6]),((5,7),[some 0,some 1,some 2,some 3,some 4,some 5,none,some 7,some 6]),((5,8),[some 0,some 8,none,some 5,some 4,some 3,some 2,some 7,some 6]),((7,8),[some 0,some 7,none,some 8,some 2,some 3,some 4,some 5,some 6])],[((1,5),[0, 1, 5, 4, 3, 2, 7, 6]),((5,9),[0, 1, 9, 5, 4, 3, 2, 7, 6]),((7,9),[0, 1, 9, 7, 2, 3, 4, 5, 6]),((8,9),[0, 1, 9, 8, 2, 3, 4, 5, 6]),((1,3),[0, 7, 2, 1, 3, 4, 5, 6]),((7,8),[0, 7, 8, 2, 3, 4, 5, 6]),((0,9),[0, 9, 1, 2, 3, 4, 5, 6])]⟩)
  | 6 => some (.pay 1 ⟨[0, 1, 3, 7],[5, 8],[1, 0, 7, 2, 3],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5,some 6]),((0,3),[some 0,none,some 3,some 2,some 8,some 4,some 5,some 6]),((0,7),[some 0,none,some 7,some 2,some 3,some 4,some 5,some 6]),((0,5),[some 0,none,some 5,some 4,some 3,some 2,some 7,some 6]),((0,8),[some 0,none,some 8,some 2,some 3,some 4,some 5,some 6]),((1,3),[some 0,some 1,none,some 3,some 2,some 8,some 4,some 5,some 6]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5,some 6]),((1,5),[some 0,some 1,none,some 5,some 4,some 3,some 2,some 7,some 6]),((1,8),[some 0,some 1,none,some 8,some 2,some 3,some 4,some 5,some 6]),((3,7),[some 0,some 1,some 2,some 7,none,some 3,some 4,some 5,some 6]),((3,5),[some 0,some 1,some 2,some 8,some 4,some 3,none,some 5,some 6]),((3,8),[some 0,some 1,some 2,some 3,none,some 8,some 4,some 5,some 6]),((7,5),[some 0,some 1,some 2,some 3,some 4,some 5,none,some 7,some 6]),((7,8),[some 0,some 1,some 2,some 3,some 4,some 8,none,some 7,some 6]),((5,8),[some 0,some 1,some 2,some 3,some 4,some 8,none,some 5,some 6])],[((7,8),[0, 1, 2, 3, 4, 8, 7, 6]),((3,5),[0, 1, 2, 8, 4, 3, 5, 6]),((1,3),[0, 1, 3, 2, 8, 4, 5, 6]),((1,5),[0, 1, 5, 4, 3, 2, 7, 6]),((3,9),[0, 1, 9, 3, 2, 8, 4, 5, 6]),((5,9),[0, 1, 9, 5, 4, 3, 2, 7, 6]),((7,9),[0, 1, 9, 7, 2, 3, 4, 5, 6]),((8,9),[0, 1, 9, 8, 2, 3, 4, 5, 6]),((0,9),[0, 9, 1, 2, 3, 4, 5, 6])]⟩)
  | 10 => some (.direct 1 [0, 8, 5, 4, 3, 2, 7, 6])
  | 17 => some (.pay 1 ⟨[0, 1, 5, 7, 8],[],[1, 0, 7, 2, 8, 6, 5],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5,some 6]),((0,5),[some 0,none,some 5,some 4,some 3,some 2,some 7,some 6]),((0,7),[some 0,none,some 7,some 2,some 3,some 4,some 5,some 6]),((0,8),[some 0,none,some 8,some 2,some 3,some 4,some 5,some 6]),((1,5),[some 0,some 1,none,some 5,some 4,some 3,some 2,some 7,some 6]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5,some 6]),((1,8),[some 0,some 1,none,some 8,some 2,some 3,some 4,some 5,some 6]),((5,7),[some 0,some 1,some 2,some 3,some 4,some 5,none,some 7,some 6]),((5,8),[some 0,some 1,some 2,some 3,some 4,some 5,none,some 8,some 6]),((7,8),[some 0,some 7,none,some 8,some 2,some 3,some 4,some 5,some 6])],[((1,5),[0, 1, 5, 4, 3, 2, 7, 6]),((5,9),[0, 1, 9, 5, 4, 3, 2, 7, 6]),((7,9),[0, 1, 9, 7, 2, 3, 4, 5, 6]),((8,9),[0, 1, 9, 8, 2, 3, 4, 5, 6]),((1,3),[0, 7, 2, 1, 3, 4, 5, 6]),((7,8),[0, 7, 8, 2, 3, 4, 5, 6]),((0,9),[0, 9, 1, 2, 3, 4, 5, 6])]⟩)
  | 25 => some (.pay 1 ⟨[0, 1, 3, 7],[5, 8],[1, 0, 7, 2, 3],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5,some 6]),((0,3),[some 0,none,some 3,some 2,some 8,some 4,some 5,some 6]),((0,7),[some 0,none,some 7,some 2,some 3,some 4,some 5,some 6]),((0,5),[some 0,none,some 5,some 4,some 3,some 2,some 7,some 6]),((0,8),[some 0,none,some 8,some 2,some 3,some 4,some 5,some 6]),((1,3),[some 0,some 1,none,some 3,some 2,some 8,some 4,some 5,some 6]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5,some 6]),((1,5),[some 0,some 1,none,some 5,some 4,some 3,some 2,some 7,some 6]),((1,8),[some 0,some 1,none,some 8,some 2,some 3,some 4,some 5,some 6]),((3,7),[some 0,some 1,some 2,some 7,none,some 3,some 4,some 5,some 6]),((3,5),[some 0,some 1,some 2,some 3,none,some 5,some 4,some 8,some 6]),((3,8),[some 0,some 1,some 2,some 3,none,some 8,some 4,some 5,some 6]),((7,5),[some 0,some 1,some 2,some 3,some 4,some 5,none,some 7,some 6]),((7,8),[some 0,some 1,some 2,some 3,some 4,some 8,none,some 7,some 6]),((5,8),[some 0,some 1,some 2,some 3,some 4,some 5,none,some 8,some 6])],[((7,8),[0, 1, 2, 3, 4, 8, 7, 6]),((3,5),[0, 1, 2, 3, 5, 4, 8, 6]),((1,3),[0, 1, 3, 2, 8, 4, 5, 6]),((1,5),[0, 1, 5, 4, 3, 2, 7, 6]),((3,9),[0, 1, 9, 3, 2, 8, 4, 5, 6]),((5,9),[0, 1, 9, 5, 4, 3, 2, 7, 6]),((7,9),[0, 1, 9, 7, 2, 3, 4, 5, 6]),((8,9),[0, 1, 9, 8, 2, 3, 4, 5, 6]),((0,9),[0, 9, 1, 2, 3, 4, 5, 6])]⟩)
  | _ => none

private theorem check17 : ∀ j : Fin 26, eligible (profile 17) (profile j) →
    Accepts (profile 17) (profile j) (row17 j) := by decide +kernel

theorem choose17 (j : Fin 26) (h : eligible (profile 17) (profile j)) :
    Certificate (profile 17) (profile j) :=
  accepts_certificate _ _ _ (check17 j h)

private def row18 (j : Fin 26) : Option (Step 6) :=
  match j.val with
  | _ => none

private theorem check18 : ∀ j : Fin 26, eligible (profile 18) (profile j) →
    Accepts (profile 18) (profile j) (row18 j) := by decide +kernel

theorem choose18 (j : Fin 26) (h : eligible (profile 18) (profile j)) :
    Certificate (profile 18) (profile j) :=
  accepts_certificate _ _ _ (check18 j h)

private def row19 (j : Fin 26) : Option (Step 6) :=
  match j.val with
  | 1 => some (.pay 1 ⟨[1, 2, 4, 5],[7, 8],[1, 2, 3, 4, 5],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5,some 6]),((1,4),[some 0,some 7,some 3,some 2,some 1,none,some 4,some 5,some 6]),((1,5),[some 0,some 1,none,some 5,some 4,some 3,some 7,some 6]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5,some 6]),((1,8),[some 0,some 1,none,some 8,some 3,some 4,some 5,some 6]),((2,4),[some 0,some 1,some 2,none,some 4,some 3,some 7,some 6]),((2,5),[some 0,some 1,some 2,none,some 5,some 4,some 3,some 7,some 6]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5,some 6]),((2,8),[some 0,some 1,some 2,none,some 8,some 3,some 4,some 5,some 6]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5,some 6]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 6]),((4,8),[some 0,some 1,some 2,some 3,some 8,none,some 4,some 5,some 6]),((5,7),[some 0,some 1,some 2,some 3,some 4,some 5,none,some 7,some 6]),((5,8),[some 0,some 1,some 2,some 3,some 8,none,some 5,some 6]),((7,8),[some 0,some 1,some 2,some 3,some 8,none,some 7,some 6])],[((2,5),[0, 1, 2, 5, 4, 3, 7, 6]),((2,9),[0, 1, 9, 2, 3, 4, 5, 6]),((5,9),[0, 1, 9, 5, 4, 3, 7, 6]),((7,9),[0, 1, 9, 7, 3, 4, 5, 6]),((8,9),[0, 1, 9, 8, 3, 4, 5, 6]),((1,4),[0, 7, 3, 2, 1, 4, 5, 6]),((4,9),[0, 7, 3, 2, 1, 9, 4, 5, 6])]⟩)
  | 12 => some (.pay 1 ⟨[4, 5, 6, 7],[1, 2, 8],[4, 5, 6, 7],[((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5,some 6]),((4,6),[some 0,some 1,some 2,some 3,some 8,some 5,some 4,none,some 6]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 6]),((4,1),[some 0,some 1,none,some 4,some 3,some 8,some 5,some 6]),((4,2),[some 0,some 1,some 2,none,some 4,some 3,some 7,some 6]),((4,8),[some 0,some 1,some 2,some 3,some 4,none,some 8,some 5,some 6]),((5,6),[some 0,some 1,some 2,some 3,some 4,some 5,none,some 6]),((5,7),[some 0,some 1,some 2,some 3,some 4,some 5,none,some 7,some 6]),((5,1),[some 0,some 1,none,some 5,some 4,some 3,some 7,some 6]),((5,2),[some 0,some 1,some 2,none,some 5,some 4,some 3,some 7,some 6]),((5,8),[some 0,some 1,some 2,some 3,some 8,none,some 5,some 6]),((6,7),[some 0,some 8,some 5,some 4,some 3,some 7,none,some 6]),((6,1),[some 0,some 8,some 5,some 4,some 3,some 2,some 1,none,some 6]),((6,2),[some 0,some 8,some 5,some 4,some 3,some 2,none,some 6]),((6,8),[some 0,some 1,some 2,some 3,some 4,some 5,some 8,none,some 6]),((7,1),[some 0,some 1,none,some 7,some 3,some 4,some 5,some 6]),((7,2),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5,some 6]),((7,8),[some 0,some 1,some 2,some 3,some 7,none,some 8,some 5,some 6]),((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5,some 6]),((1,8),[some 0,some 1,none,some 8,some 3,some 4,some 5,some 6]),((2,8),[some 0,some 1,some 2,none,some 8,some 3,some 4,some 5,some 6])],[((7,8),[0, 1, 2, 3, 4, 5, 8, 7, 6]),((4,6),[0, 1, 2, 3, 8, 5, 4, 6]),((2,4),[0, 1, 2, 4, 3, 8, 5, 6]),((2,5),[0, 1, 2, 5, 4, 3, 7, 6]),((1,4),[0, 1, 4, 5, 8, 3, 7, 6]),((2,9),[0, 1, 9, 2, 3, 4, 5, 6]),((4,9),[0, 1, 9, 4, 3, 8, 5, 6]),((5,9),[0, 1, 9, 5, 4, 3, 7, 6]),((7,9),[0, 1, 9, 7, 3, 4, 5, 6]),((8,9),[0, 1, 9, 8, 3, 4, 5, 6]),((1,5),[0, 8, 5, 1, 2, 3, 7, 6]),((1,6),[0, 8, 5, 4, 3, 2, 1, 6]),((6,9),[0, 8, 5, 4, 3, 2, 1, 9, 6])]⟩)
  | 19 => some (.pay 1 ⟨[1, 2, 4, 5],[7, 8],[1, 2, 3, 4, 5],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5,some 6]),((1,4),[some 0,some 7,some 3,some 2,some 1,none,some 4,some 5,some 6]),((1,5),[some 0,some 1,none,some 5,some 4,some 3,some 7,some 6]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5,some 6]),((1,8),[some 0,some 1,none,some 8,some 3,some 4,some 5,some 6]),((2,4),[some 0,some 1,some 2,none,some 4,some 3,some 7,some 6]),((2,5),[some 0,some 1,some 2,none,some 5,some 4,some 3,some 7,some 6]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5,some 6]),((2,8),[some 0,some 1,some 2,none,some 8,some 3,some 4,some 5,some 6]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5,some 6]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 6]),((4,8),[some 0,some 1,some 2,some 3,some 4,none,some 8,some 6]),((5,7),[some 0,some 1,some 2,some 3,some 4,some 5,none,some 7,some 6]),((5,8),[some 0,some 1,some 2,some 3,some 4,some 5,none,some 8,some 6]),((7,8),[some 0,some 1,some 2,some 3,some 7,none,some 8,some 6])],[((2,5),[0, 1, 2, 5, 4, 3, 7, 6]),((2,9),[0, 1, 9, 2, 3, 4, 5, 6]),((5,9),[0, 1, 9, 5, 4, 3, 7, 6]),((7,9),[0, 1, 9, 7, 3, 4, 5, 6]),((8,9),[0, 1, 9, 8, 3, 4, 5, 6]),((1,4),[0, 7, 3, 2, 1, 4, 5, 6]),((4,9),[0, 7, 3, 2, 1, 9, 4, 5, 6])]⟩)
  | _ => none

private theorem check19 : ∀ j : Fin 26, eligible (profile 19) (profile j) →
    Accepts (profile 19) (profile j) (row19 j) := by decide +kernel

theorem choose19 (j : Fin 26) (h : eligible (profile 19) (profile j)) :
    Certificate (profile 19) (profile j) :=
  accepts_certificate _ _ _ (check19 j h)

end Erdos556External.C32Q6Certificates
