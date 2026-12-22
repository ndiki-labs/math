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

private def row4 (j : Fin 14) : Option (Entry 5) :=
  if j.val=4 then some (.small ⟨2,.pay ⟨[0, 3, 6, 8],[7],[0, 1, 6, 4, 3, 2, 8],[((0,3),[some 0,none,some 3,some 2,some 1,some 6,some 4,some 5]),((0,6),[some 0,none,some 6,some 1,some 2,some 3,some 4,some 5]),((0,8),[some 0,none,some 8,some 2,some 1,some 6,some 4,some 5]),((0,7),[some 0,none,some 7,some 1,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,8),[some 0,some 1,some 2,some 8,none,some 3,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((6,8),[some 0,some 1,some 2,some 8,none,some 6,some 4,some 5]),((6,7),[some 0,some 1,some 6,none,some 7,some 4,some 5]),((8,7),[some 0,some 1,some 2,some 8,none,some 7,some 4,some 5])],[((3,8),[0, 1, 2, 8, 3, 4, 5]),((6,8),[0, 1, 2, 8, 6, 4, 5]),((7,8),[0, 1, 2, 8, 7, 4, 5]),((5,8),[0, 1, 6, 4, 3, 2, 8, 5]),((1,8),[0, 1, 8, 2, 3, 4, 5]),((0,3),[0, 3, 2, 1, 6, 4, 5]),((0,8),[0, 8, 2, 1, 6, 4, 5])]⟩⟩) else
  none

private theorem checked4 : ∀ j : Fin 14, eligible (profile 4) (profile j) →
    Checks (profile 4) (profile j) (row4 j) := by decide +kernel

theorem choose4 (j : Fin 14) (h : eligible (profile 4) (profile j)) :
    Certificate (profile 4) (profile j) := certificate (checked4 j h)

private def row5 (j : Fin 14) : Option (Entry 5) :=
  if j.val=5 then some (.small ⟨0,.pay ⟨[1, 2, 3, 6],[7, 8],[1, 2, 3, 4, 6],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((1,8),[some 0,some 8,none,some 1,some 2,some 3,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((2,8),[some 0,some 8,none,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((3,8),[some 0,some 8,none,some 3,some 2,some 6,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5]),((6,8),[some 0,some 8,none,some 6,some 2,some 3,some 4,some 5]),((7,8),[some 0,some 8,none,some 7,some 2,some 3,some 4,some 5])],[((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5]),((1,8),[0, 8, 1, 2, 3, 4, 5]),((3,8),[0, 8, 3, 2, 6, 4, 5]),((6,8),[0, 8, 6, 2, 3, 4, 5]),((7,8),[0, 8, 7, 2, 3, 4, 5])]⟩⟩) else
  if j.val=6 then some (.small ⟨1,.pay ⟨[1, 2, 3, 7],[5, 6],[1, 0, 7, 2, 3],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((1,5),[some 0,some 7,some 4,some 3,some 2,some 1,none,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((2,5),[some 0,some 7,some 4,some 3,some 2,none,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((3,5),[some 0,some 1,some 2,some 6,some 4,some 3,none,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((7,5),[some 0,some 1,some 2,some 3,some 4,some 7,none,some 5]),((7,6),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 4,some 6,none,some 5])],[((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5]),((2,8),[0, 1, 8, 2, 3, 4, 5]),((3,8),[0, 1, 8, 3, 2, 6, 4, 5]),((6,8),[0, 1, 8, 6, 2, 3, 4, 5]),((7,8),[0, 1, 8, 7, 2, 3, 4, 5]),((1,5),[0, 7, 4, 3, 2, 1, 5]),((5,8),[0, 7, 4, 3, 2, 1, 8, 5])]⟩⟩) else
  none

private theorem checked5 : ∀ j : Fin 14, eligible (profile 5) (profile j) →
    Checks (profile 5) (profile j) (row5 j) := by decide +kernel

theorem choose5 (j : Fin 14) (h : eligible (profile 5) (profile j)) :
    Certificate (profile 5) (profile j) := certificate (checked5 j h)

private def row6 (j : Fin 14) : Option (Entry 5) :=
  if j.val=0 then some (.small ⟨1,.pay ⟨[1, 2, 3, 6],[5, 7],[1, 0, 6, 2, 3],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,5),[some 0,some 6,some 4,some 3,some 2,some 1,none,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((2,5),[some 0,some 6,some 4,some 3,some 2,none,some 5]),((2,7),[some 0,some 7,none,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,5),[some 0,some 1,some 2,some 6,some 4,some 3,none,some 5]),((3,7),[some 0,some 1,some 2,some 7,none,some 3,some 4,some 5]),((6,5),[some 0,some 1,some 2,some 3,some 4,some 6,none,some 5]),((6,7),[some 0,some 1,some 2,some 7,none,some 6,some 4,some 5]),((5,7),[some 0,some 6,some 4,some 3,some 2,some 7,none,some 5])],[((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 7, 6, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5]),((2,8),[0, 1, 8, 2, 3, 4, 5]),((3,8),[0, 1, 8, 3, 2, 6, 4, 5]),((6,8),[0, 1, 8, 6, 2, 3, 4, 5]),((7,8),[0, 1, 8, 7, 2, 3, 4, 5]),((1,5),[0, 6, 4, 3, 2, 1, 5]),((5,8),[0, 6, 4, 3, 2, 1, 8, 5])]⟩⟩) else
  if j.val=3 then some (.small ⟨1,.pay ⟨[1, 2, 3, 6],[5, 7],[1, 0, 6, 2, 3],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,5),[some 0,some 6,some 4,some 3,some 2,some 1,none,some 5]),((1,7),[some 0,some 6,some 2,some 1,none,some 7,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((2,5),[some 0,some 6,some 4,some 3,some 2,none,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,5),[some 0,some 1,some 2,some 6,some 4,some 3,none,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((6,5),[some 0,some 1,some 2,some 3,some 4,some 6,none,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 4,some 7,none,some 5])],[((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5]),((2,8),[0, 1, 8, 2, 3, 4, 5]),((3,8),[0, 1, 8, 3, 2, 6, 4, 5]),((6,8),[0, 1, 8, 6, 2, 3, 4, 5]),((7,8),[0, 6, 2, 1, 8, 7, 4, 5]),((1,5),[0, 6, 4, 3, 2, 1, 5]),((5,8),[0, 6, 4, 3, 2, 1, 8, 5])]⟩⟩) else
  if j.val=5 then some (.small ⟨1,.pay ⟨[1, 2, 3, 6],[5, 7],[1, 0, 6, 2, 3],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,5),[some 0,some 6,some 4,some 3,some 2,some 1,none,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((2,5),[some 0,some 6,some 4,some 3,some 2,none,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,5),[some 0,some 1,some 2,some 6,some 4,some 3,none,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((6,5),[some 0,some 1,some 2,some 3,some 4,some 6,none,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 4,some 7,none,some 5])],[((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5]),((2,8),[0, 1, 8, 2, 3, 4, 5]),((3,8),[0, 1, 8, 3, 2, 6, 4, 5]),((6,8),[0, 1, 8, 6, 2, 3, 4, 5]),((7,8),[0, 1, 8, 7, 2, 3, 4, 5]),((1,5),[0, 6, 4, 3, 2, 1, 5]),((5,8),[0, 6, 4, 3, 2, 1, 8, 5])]⟩⟩) else
  if j.val=6 then some (.small ⟨1,.pay ⟨[1, 2, 3, 6],[5, 7],[1, 0, 6, 2, 3],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,5),[some 0,some 6,some 4,some 3,some 2,some 1,none,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((2,5),[some 0,some 6,some 4,some 3,some 2,none,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,5),[some 0,some 1,some 2,some 6,some 4,some 3,none,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((6,5),[some 0,some 1,some 2,some 3,some 4,some 6,none,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 4,some 7,none,some 5])],[((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5]),((2,8),[0, 1, 8, 2, 3, 4, 5]),((3,8),[0, 1, 8, 3, 2, 6, 4, 5]),((6,8),[0, 1, 8, 6, 2, 3, 4, 5]),((7,8),[0, 1, 8, 7, 2, 3, 4, 5]),((1,5),[0, 6, 4, 3, 2, 1, 5]),((5,8),[0, 6, 4, 3, 2, 1, 8, 5])]⟩⟩) else
  if j.val=10 then some (.small ⟨1,.direct [0, 6, 4, 3, 2, 7, 5]⟩) else
  none

private theorem checked6 : ∀ j : Fin 14, eligible (profile 6) (profile j) →
    Checks (profile 6) (profile j) (row6 j) := by decide +kernel

theorem choose6 (j : Fin 14) (h : eligible (profile 6) (profile j)) :
    Certificate (profile 6) (profile j) := certificate (checked6 j h)

private def row7 (_ : Fin 14) : Option (Entry 5) :=
  none

private theorem checked7 : ∀ j : Fin 14, eligible (profile 7) (profile j) →
    Checks (profile 7) (profile j) (row7 j) := by decide +kernel

theorem choose7 (j : Fin 14) (h : eligible (profile 7) (profile j)) :
    Certificate (profile 7) (profile j) := certificate (checked7 j h)

end Erdos556External.C24Q5Certificates
