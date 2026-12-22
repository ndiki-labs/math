module
import all C24WeakDetourData
import all C32Q5Certificates

namespace Erdos556External.C24Q5Certificates
open C32WeakDetourData (Core eligible ValidProfile)
open C24WeakDetourData
open C32Q5Certificates (profile)
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private def row0 (j : Fin 14) : Option (Entry 5) :=
  if j.val=0 then some (.small ⟨3,.pay ⟨[1, 2, 6, 7],[8],[1, 0, 6, 2, 7],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((1,8),[some 0,some 1,none,some 8,some 3,some 4,some 5]),((2,6),[some 0,some 6,none,some 2,some 3,some 4,some 5]),((2,7),[some 0,some 7,none,some 2,some 3,some 4,some 5]),((2,8),[some 0,some 1,some 2,none,some 8,some 3,some 4,some 5]),((6,7),[some 0,some 6,none,some 7,some 2,some 3,some 4,some 5]),((6,8),[some 0,some 6,none,some 8,some 3,some 4,some 5]),((7,8),[some 0,some 7,none,some 8,some 3,some 4,some 5])],[((4,8),[0, 1, 2, 3, 8, 4, 5]),((6,8),[0, 1, 2, 6, 8, 3, 4, 5]),((7,8),[0, 1, 2, 7, 8, 3, 4, 5]),((2,8),[0, 1, 2, 8, 3, 4, 5]),((1,3),[0, 6, 2, 1, 3, 4, 5]),((1,8),[0, 6, 2, 1, 8, 3, 4, 5]),((6,7),[0, 6, 7, 2, 3, 4, 5])]⟩⟩) else
  if j.val=6 then some (.small ⟨1,.pay ⟨[1, 2, 3, 6],[5, 7],[1, 0, 6, 2, 3],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 7,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,5),[some 0,some 7,some 4,some 3,some 2,some 1,none,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,6),[some 0,some 6,none,some 2,some 3,some 4,some 5]),((2,5),[some 0,some 7,some 4,some 3,some 2,none,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 6,none,some 3,some 4,some 5]),((3,5),[some 0,some 1,some 2,some 7,some 4,some 3,none,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((6,5),[some 0,some 7,some 4,some 3,some 2,some 6,none,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 4,some 7,none,some 5])],[((6,7),[0, 1, 2, 6, 7, 4, 5]),((3,5),[0, 1, 2, 7, 4, 3, 5]),((1,3),[0, 1, 3, 2, 7, 4, 5]),((2,8),[0, 1, 8, 2, 3, 4, 5]),((3,8),[0, 1, 8, 3, 2, 7, 4, 5]),((6,8),[0, 1, 8, 6, 2, 3, 4, 5]),((7,8),[0, 1, 8, 7, 2, 3, 4, 5]),((1,5),[0, 7, 4, 3, 2, 1, 5]),((5,8),[0, 7, 4, 3, 2, 1, 8, 5])]⟩⟩) else
  if j.val=10 then some (.small ⟨1,.pay ⟨[0, 4, 6, 7],[8],[4, 5, 7, 0, 6],[((0,4),[some 0,none,some 4,some 3,some 2,some 7,some 5]),((0,6),[some 0,none,some 6,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 2,some 3,some 4,some 5]),((0,8),[some 0,none,some 8,some 1,some 2,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 2,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 5]),((4,8),[some 0,some 6,some 2,some 1,some 8,none,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 5]),((6,8),[some 0,some 1,some 8,none,some 6,some 2,some 7,some 5]),((7,8),[some 0,some 6,some 2,some 1,some 8,none,some 7,some 5])],[((1,4),[0, 1, 4, 3, 2, 7, 5]),((2,8),[0, 1, 8, 2, 3, 4, 5]),((3,8),[0, 1, 8, 3, 2, 7, 5]),((4,8),[0, 1, 8, 4, 3, 2, 7, 5]),((6,8),[0, 1, 8, 6, 2, 3, 4, 5]),((7,8),[0, 1, 8, 7, 2, 3, 4, 5]),((6,7),[0, 6, 7, 2, 3, 4, 5]),((0,8),[0, 8, 1, 2, 3, 4, 5])]⟩⟩) else
  none

private theorem checked0 : ∀ j : Fin 14, eligible (profile 0) (profile j) →
    Checks (profile 0) (profile j) (row0 j) := by decide +kernel

theorem choose0 (j : Fin 14) (h : eligible (profile 0) (profile j)) :
    Certificate (profile 0) (profile j) := certificate (checked0 j h)

private def row1 (j : Fin 14) : Option (Entry 5) :=
  if j.val=1 then some (.small ⟨2,.pay ⟨[1, 4, 5, 6, 8],[],[5, 4, 3, 6, 0, 1, 2, 8],[((1,4),[some 0,some 6,some 3,some 2,some 1,none,some 4,some 5]),((1,5),[some 0,some 6,some 3,some 2,some 1,none,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((1,8),[some 0,some 1,none,some 8,some 2,some 3,some 4,some 5]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 6,none,some 4,some 5]),((4,8),[some 0,some 1,some 2,some 8,none,some 4,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 6,none,some 5]),((5,8),[some 0,some 6,some 3,some 2,some 8,none,some 5]),((6,8),[some 0,some 6,none,some 8,some 2,some 3,some 4,some 5])],[((3,8),[0, 1, 2, 8, 3, 4, 5]),((6,8),[0, 1, 2, 8, 6, 3, 4, 5]),((7,8),[0, 1, 2, 8, 7, 3, 4, 5]),((1,8),[0, 1, 8, 2, 3, 4, 5]),((1,4),[0, 6, 3, 2, 1, 4, 5]),((4,8),[0, 6, 3, 2, 8, 4, 5])]⟩⟩) else
  if j.val=12 then some (.small ⟨1,.pay ⟨[1, 2, 4, 7],[6],[1, 2, 3, 4, 5, 7],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 7,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((2,4),[some 0,some 1,some 2,none,some 4,some 3,some 7,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 6,none,some 4,some 5]),((7,6),[some 0,some 1,some 2,some 3,some 6,none,some 7,some 5])],[((6,7),[0, 1, 2, 3, 6, 7, 5]),((2,4),[0, 1, 2, 4, 3, 7, 5]),((2,8),[0, 1, 8, 2, 3, 4, 5]),((4,8),[0, 1, 8, 4, 3, 7, 5]),((6,8),[0, 1, 8, 6, 3, 4, 5]),((7,8),[0, 1, 8, 7, 3, 4, 5]),((1,4),[0, 6, 3, 2, 1, 4, 5])]⟩⟩) else
  none

private theorem checked1 : ∀ j : Fin 14, eligible (profile 1) (profile j) →
    Checks (profile 1) (profile j) (row1 j) := by decide +kernel

theorem choose1 (j : Fin 14) (h : eligible (profile 1) (profile j)) :
    Certificate (profile 1) (profile j) := certificate (checked1 j h)

private def row2 (j : Fin 14) : Option (Entry 5) :=
  if j.val=2 then some (.small ⟨0,.pay ⟨[1, 2, 6, 7],[8],[2, 1, 6, 3, 7],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((1,8),[some 0,some 8,none,some 1,some 2,some 3,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((2,8),[some 0,some 8,none,some 2,some 3,some 4,some 5]),((6,7),[some 0,some 1,some 6,none,some 7,some 3,some 4,some 5]),((6,8),[some 0,some 8,none,some 6,some 3,some 4,some 5]),((7,8),[some 0,some 8,none,some 7,some 3,some 4,some 5])],[((2,4),[0, 1, 6, 3, 2, 4, 5]),((6,7),[0, 1, 6, 7, 3, 4, 5]),((0,2),[0, 2, 1, 6, 3, 4, 5]),((1,8),[0, 8, 1, 2, 3, 4, 5]),((2,8),[0, 8, 2, 1, 6, 3, 4, 5]),((6,8),[0, 8, 6, 1, 2, 3, 4, 5]),((7,8),[0, 8, 7, 1, 2, 3, 4, 5])]⟩⟩) else
  if j.val=13 then some (.small ⟨0,.pay ⟨[0, 1, 2, 4],[6, 7],[0, 1, 2, 3, 4],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,2),[some 0,none,some 2,some 1,some 6,some 3,some 4,some 5]),((0,4),[some 0,none,some 4,some 3,some 2,some 1,some 7,some 5]),((0,6),[some 0,none,some 6,some 1,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 1,some 2,some 3,some 4,some 5]),((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 7,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((2,4),[some 0,some 1,some 2,none,some 4,some 3,some 7,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 5]),((6,7),[some 0,some 1,some 2,some 3,some 6,none,some 7,some 5])],[((6,7),[0, 1, 2, 3, 6, 7, 5]),((2,4),[0, 1, 2, 4, 3, 7, 5]),((0,2),[0, 2, 1, 6, 3, 4, 5]),((0,4),[0, 4, 3, 2, 1, 7, 5]),((1,8),[0, 8, 1, 2, 3, 4, 5]),((2,8),[0, 8, 2, 1, 6, 3, 4, 5]),((4,8),[0, 8, 4, 3, 2, 1, 7, 5]),((6,8),[0, 8, 6, 1, 2, 3, 4, 5]),((7,8),[0, 8, 7, 1, 2, 3, 4, 5])]⟩⟩) else
  none

private theorem checked2 : ∀ j : Fin 14, eligible (profile 2) (profile j) →
    Checks (profile 2) (profile j) (row2 j) := by decide +kernel

theorem choose2 (j : Fin 14) (h : eligible (profile 2) (profile j)) :
    Certificate (profile 2) (profile j) := certificate (checked2 j h)

private def row3 (j : Fin 14) : Option (Entry 5) :=
  if j.val=3 then some (.small ⟨3,.pay ⟨[1, 2, 5, 6, 8],[],[5, 4, 6, 0, 1, 2, 3, 8],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,5),[some 0,some 6,some 4,some 3,some 2,some 1,none,some 5]),((1,6),[some 0,some 6,none,some 1,some 2,some 3,some 4,some 5]),((1,8),[some 0,some 1,none,some 8,some 3,some 4,some 5]),((2,5),[some 0,some 6,some 4,some 3,some 2,none,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((2,8),[some 0,some 1,some 2,none,some 8,some 3,some 4,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 4,some 6,none,some 5]),((5,8),[some 0,some 1,some 2,some 3,some 8,none,some 5]),((6,8),[some 0,some 6,none,some 8,some 3,some 4,some 5])],[((4,8),[0, 1, 2, 3, 8, 4, 5]),((6,8),[0, 1, 2, 3, 8, 6, 4, 5]),((7,8),[0, 1, 2, 3, 8, 7, 4, 5]),((2,8),[0, 1, 2, 8, 3, 4, 5]),((1,5),[0, 6, 4, 3, 2, 1, 5])]⟩⟩) else
  if j.val=6 then some (.small ⟨1,.pay ⟨[1, 2, 3, 7],[5, 6],[1, 0, 7, 2, 3],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 7,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((1,5),[some 0,some 6,some 4,some 3,some 2,some 1,none,some 5]),((1,6),[some 0,some 6,none,some 1,some 2,some 3,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((2,5),[some 0,some 6,some 4,some 3,some 2,none,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((3,5),[some 0,some 1,some 2,some 7,some 4,some 3,none,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((7,5),[some 0,some 1,some 2,some 3,some 4,some 7,none,some 5]),((7,6),[some 0,some 1,some 2,some 7,none,some 6,some 4,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 4,some 6,none,some 5])],[((3,5),[0, 1, 2, 7, 4, 3, 5]),((6,7),[0, 1, 2, 7, 6, 4, 5]),((1,3),[0, 1, 3, 2, 7, 4, 5]),((2,8),[0, 1, 8, 2, 3, 4, 5]),((3,8),[0, 1, 8, 3, 2, 7, 4, 5]),((7,8),[0, 1, 8, 7, 2, 3, 4, 5]),((1,5),[0, 6, 4, 3, 2, 1, 5]),((5,8),[0, 6, 4, 3, 2, 1, 8, 5]),((6,8),[0, 6, 8, 1, 2, 3, 4, 5])]⟩⟩) else
  none

private theorem checked3 : ∀ j : Fin 14, eligible (profile 3) (profile j) →
    Checks (profile 3) (profile j) (row3 j) := by decide +kernel

theorem choose3 (j : Fin 14) (h : eligible (profile 3) (profile j)) :
    Certificate (profile 3) (profile j) := certificate (checked3 j h)

end Erdos556External.C24Q5Certificates
