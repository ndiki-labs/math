module
import all C32Q5Certificates

namespace Erdos556External.C32Q5Certificates
open C32WeakDetourData
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def row8 (j : Fin 14) : Option (Step 5) :=
  match j.val with
  | _ => none

private theorem check8 : ∀ j : Fin 14, eligible (profile 8) (profile j) →
    Accepts (profile 8) (profile j) (row8 j) := by decide +kernel

theorem choose8 (j : Fin 14) (h : eligible (profile 8) (profile j)) :
    Certificate (profile 8) (profile j) :=
  accepts_certificate _ _ _ (check8 j h)

private def row9 (j : Fin 14) : Option (Step 5) :=
  match j.val with
  | _ => none

private theorem check9 : ∀ j : Fin 14, eligible (profile 9) (profile j) →
    Accepts (profile 9) (profile j) (row9 j) := by decide +kernel

theorem choose9 (j : Fin 14) (h : eligible (profile 9) (profile j)) :
    Certificate (profile 9) (profile j) :=
  accepts_certificate _ _ _ (check9 j h)

private def row10 (j : Fin 14) : Option (Step 5) :=
  match j.val with
  | 0 => some (.pay 1 ⟨[0, 1, 6, 7],[4],[1, 0, 6, 2, 7],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,6),[some 0,none,some 6,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 2,some 3,some 4,some 5]),((0,4),[some 0,none,some 4,some 3,some 2,some 6,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 2,some 6,some 5]),((6,7),[some 0,some 1,some 2,some 7,none,some 6,some 5]),((6,4),[some 0,some 1,some 2,some 3,some 4,none,some 6,some 5]),((7,4),[some 0,some 1,some 2,some 7,none,some 4,some 5])],[((1,4),[0, 1, 4, 3, 2, 6, 5]),((4,8),[0, 1, 8, 4, 3, 2, 6, 5]),((6,8),[0, 1, 8, 6, 2, 3, 4, 5]),((7,8),[0, 1, 8, 7, 2, 3, 4, 5]),((1,3),[0, 6, 2, 1, 3, 4, 5]),((6,7),[0, 6, 7, 2, 3, 4, 5]),((0,8),[0, 8, 1, 2, 3, 4, 5])]⟩)
  | 6 => some (.direct 1 [0, 7, 4, 3, 2, 6, 5])
  | 10 => some (.pay 1 ⟨[0, 1, 6, 7],[4],[1, 0, 6, 2, 7],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,6),[some 0,none,some 6,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 2,some 3,some 4,some 5]),((0,4),[some 0,none,some 4,some 3,some 2,some 6,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 2,some 6,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 5]),((6,4),[some 0,some 1,some 2,some 3,some 4,none,some 6,some 5]),((7,4),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 5])],[((1,4),[0, 1, 4, 3, 2, 6, 5]),((4,8),[0, 1, 8, 4, 3, 2, 6, 5]),((6,8),[0, 1, 8, 6, 2, 3, 4, 5]),((7,8),[0, 1, 8, 7, 2, 3, 4, 5]),((1,3),[0, 6, 2, 1, 3, 4, 5]),((6,7),[0, 6, 7, 2, 3, 4, 5]),((0,8),[0, 8, 1, 2, 3, 4, 5])]⟩)
  | _ => none

private theorem check10 : ∀ j : Fin 14, eligible (profile 10) (profile j) →
    Accepts (profile 10) (profile j) (row10 j) := by decide +kernel

theorem choose10 (j : Fin 14) (h : eligible (profile 10) (profile j)) :
    Certificate (profile 10) (profile j) :=
  accepts_certificate _ _ _ (check10 j h)

private def row11 (j : Fin 14) : Option (Step 5) :=
  match j.val with
  | _ => none

private theorem check11 : ∀ j : Fin 14, eligible (profile 11) (profile j) →
    Accepts (profile 11) (profile j) (row11 j) := by decide +kernel

theorem choose11 (j : Fin 14) (h : eligible (profile 11) (profile j)) :
    Certificate (profile 11) (profile j) :=
  accepts_certificate _ _ _ (check11 j h)

end Erdos556External.C32Q5Certificates
