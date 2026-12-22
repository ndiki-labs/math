module
import all C20WeakDetourData
import all C32Q5Certificates

namespace Erdos556External.C20Q5Certificates
open C32WeakDetourData (Core eligible ValidProfile)
open C20WeakDetourData
open C32Q5Certificates (profile)
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private def row0 (j : Fin 14) : Option (Entry 5) :=
  if j.val=0 then some (.basic (.leaf (.pay ⟨[1, 3, 4, 6],[7],[1, 0, 6, 2, 3, 4],[((1,3),[some 0,some 6,some 2,some 1,none,some 3,some 4,some 5]),((1,4),[some 0,some 6,some 2,some 1,none,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 6,none,some 3,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 7,none,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 2,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 7,none,some 4,some 5]),((6,7),[some 0,some 6,none,some 7,some 2,some 3,some 4,some 5])],[((3,8),[0, 1, 2, 6, 8, 3, 4, 5]),((4,8),[0, 1, 2, 6, 8, 4, 5]),((1,8),[0, 1, 8, 6, 2, 3, 4, 5]),((1,3),[0, 6, 2, 1, 3, 4, 5]),((6,7),[0, 6, 7, 2, 3, 4, 5]),((7,8),[0, 6, 8, 7, 2, 3, 4, 5])]⟩)) []) else
  if j.val=6 then some (.basic (.leaf (.pay ⟨[3, 4, 5, 7],[8],[3, 2, 7, 4, 5],[((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5]),((3,5),[some 0,some 1,some 2,some 7,some 4,some 3,none,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((3,8),[some 0,some 6,some 8,none,some 3,some 4,some 5]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5]),((4,7),[some 0,some 1,some 2,some 7,none,some 4,some 5]),((4,8),[some 0,some 1,some 2,some 6,some 8,none,some 4,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 4,some 7,none,some 5]),((5,8),[some 0,some 1,some 2,some 6,some 8,none,some 5]),((7,8),[some 0,some 6,some 8,none,some 7,some 4,some 5])],[((6,7),[0, 1, 2, 6, 7, 4, 5]),((3,8),[0, 1, 2, 6, 8, 3, 4, 5]),((4,8),[0, 1, 2, 6, 8, 4, 5]),((7,8),[0, 1, 2, 6, 8, 7, 4, 5]),((3,5),[0, 1, 2, 7, 4, 3, 5]),((1,3),[0, 1, 3, 2, 7, 4, 5]),((1,8),[0, 1, 8, 6, 2, 3, 4, 5]),((2,8),[0, 6, 8, 2, 3, 4, 5]),((1,5),[0, 7, 4, 3, 2, 1, 5]),((5,8),[0, 7, 4, 3, 2, 6, 8, 5]),((0,8),[0, 8, 6, 2, 3, 4, 5])]⟩)) []) else
  if j.val=10 then some (.basic (.leaf (.pay ⟨[0, 1, 4, 7],[8],[1, 0, 7, 5, 4],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,4),[some 0,none,some 4,some 3,some 2,some 7,some 5]),((0,7),[some 0,none,some 7,some 2,some 3,some 4,some 5]),((0,8),[some 0,none,some 8,some 6,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 2,some 7,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((1,8),[some 0,some 1,none,some 8,some 6,some 2,some 7,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 5]),((4,8),[some 0,some 1,some 2,some 6,some 8,none,some 4,some 5]),((7,8),[some 0,some 1,some 2,some 6,some 8,none,some 7,some 5])],[((3,8),[0, 1, 2, 6, 8, 3, 4, 5]),((4,8),[0, 1, 2, 6, 8, 4, 5]),((7,8),[0, 1, 2, 6, 8, 7, 5]),((1,4),[0, 1, 4, 3, 2, 7, 5]),((1,8),[0, 1, 8, 6, 2, 3, 4, 5]),((1,3),[0, 6, 2, 1, 3, 4, 5]),((6,7),[0, 6, 7, 2, 3, 4, 5]),((2,8),[0, 6, 8, 2, 3, 4, 5]),((0,8),[0, 8, 6, 2, 3, 4, 5])]⟩)) []) else
  none

private theorem checked0 : ∀ j : Fin 14, eligible (profile 0) (profile j) →
    Checks (profile 0) (profile j) (row0 j) := by decide +kernel

theorem choose0 (j : Fin 14) (h : eligible (profile 0) (profile j)) :
    Certificate (profile 0) (profile j) := certificate (checked0 j h)

private def row1 (j : Fin 14) : Option (Entry 5) :=
  if j.val=1 then some (.basic (.fork 0 2 (.leaf (.pay ⟨[1, 2, 3, 4, 8],[],[4, 3, 2, 1, 0, 6, 8],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 2,some 1,none,some 3,some 4,some 5]),((1,4),[some 0,some 6,some 3,some 2,some 1,none,some 4,some 5]),((1,8),[some 0,some 1,none,some 8,some 6,some 3,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,4),[some 0,some 6,some 3,some 2,none,some 4,some 5]),((2,8),[some 0,some 2,none,some 8,some 6,some 3,some 4,some 5]),((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5]),((3,8),[some 0,some 6,some 8,none,some 3,some 4,some 5]),((4,8),[some 0,some 2,some 3,some 6,some 8,none,some 4,some 5])],[((4,8),[0, 1, 2, 3, 6, 8, 4, 5]),((5,8),[0, 1, 2, 3, 6, 8, 5]),((2,8),[0, 1, 2, 8, 6, 3, 4, 5]),((1,8),[0, 1, 8, 6, 3, 4, 5]),((1,4),[0, 6, 3, 2, 1, 4, 5]),((7,8),[0, 6, 8, 7, 3, 4, 5])]⟩)) (.leaf (.pay ⟨[1, 2, 4, 7],[8],[2, 1, 0, 7, 3, 4],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 6,some 3,some 2,some 1,none,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((1,8),[some 0,some 1,none,some 8,some 6,some 3,some 4,some 5]),((2,4),[some 0,some 6,some 3,some 2,none,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((2,8),[some 0,some 6,some 8,none,some 2,some 3,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 7,none,some 4,some 5]),((4,8),[some 0,some 7,some 3,some 6,some 8,none,some 4,some 5]),((7,8),[some 0,some 6,some 8,none,some 7,some 3,some 4,some 5])],[((4,8),[0, 1, 2, 3, 6, 8, 4, 5]),((5,8),[0, 1, 2, 3, 6, 8, 5]),((2,8),[0, 1, 2, 8, 6, 3, 4, 5]),((1,8),[0, 1, 8, 6, 3, 4, 5]),((1,4),[0, 6, 3, 2, 1, 4, 5]),((7,8),[0, 6, 8, 7, 3, 4, 5])]⟩))) []) else
  if j.val=12 then some (.basic (.leaf (.pay ⟨[1, 4, 5, 7],[6],[1, 0, 7, 5, 4],[((1,4),[some 0,some 1,none,some 4,some 3,some 7,some 5]),((1,5),[some 0,some 6,some 3,some 2,some 1,none,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 6,none,some 4,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 7,none,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 6,none,some 5]),((7,6),[some 0,some 1,some 2,some 3,some 6,none,some 7,some 5])],[((6,7),[0, 1, 2, 3, 6, 7, 5]),((4,8),[0, 1, 2, 3, 6, 8, 4, 5]),((5,8),[0, 1, 2, 3, 6, 8, 5]),((7,8),[0, 1, 2, 3, 6, 8, 7, 5]),((2,4),[0, 1, 2, 4, 3, 7, 5]),((1,8),[0, 1, 8, 6, 3, 4, 5]),((1,4),[0, 6, 3, 2, 1, 4, 5])]⟩)) []) else
  none

private theorem checked1 : ∀ j : Fin 14, eligible (profile 1) (profile j) →
    Checks (profile 1) (profile j) (row1 j) := by decide +kernel

theorem choose1 (j : Fin 14) (h : eligible (profile 1) (profile j)) :
    Certificate (profile 1) (profile j) := certificate (checked1 j h)

private def row2 (j : Fin 14) : Option (Entry 5) :=
  if j.val=2 then some (.basic (.leaf (.pay ⟨[0, 1, 2, 6],[7],[0, 1, 2, 3, 6],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,2),[some 0,none,some 2,some 1,some 6,some 3,some 4,some 5]),((0,6),[some 0,none,some 6,some 1,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 1,some 2,some 3,some 4,some 5]),((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((6,7),[some 0,some 1,some 6,none,some 7,some 3,some 4,some 5])],[((2,8),[0, 1, 2, 8, 6, 3, 4, 5]),((2,4),[0, 1, 6, 3, 2, 4, 5]),((6,7),[0, 1, 6, 7, 3, 4, 5]),((7,8),[0, 1, 6, 8, 7, 3, 4, 5]),((1,8),[0, 1, 8, 6, 3, 4, 5]),((0,2),[0, 2, 1, 6, 3, 4, 5]),((0,8),[0, 8, 6, 1, 2, 3, 4, 5])]⟩)) []) else
  if j.val=13 then some (.basic (.leaf (.pay ⟨[0, 1, 4, 7],[8],[0, 1, 7, 3, 4],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,4),[some 0,none,some 4,some 3,some 2,some 1,some 7,some 5]),((0,7),[some 0,none,some 7,some 1,some 2,some 3,some 4,some 5]),((0,8),[some 0,none,some 8,some 6,some 1,some 7,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 7,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((1,8),[some 0,some 1,none,some 8,some 6,some 3,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 5]),((4,8),[some 0,some 1,some 6,some 8,none,some 4,some 5]),((7,8),[some 0,some 1,some 6,some 8,none,some 7,some 5])],[((6,7),[0, 1, 2, 3, 6, 7, 5]),((4,8),[0, 1, 2, 3, 6, 8, 4, 5]),((5,8),[0, 1, 2, 3, 6, 8, 5]),((7,8),[0, 1, 2, 3, 6, 8, 7, 5]),((2,4),[0, 1, 2, 4, 3, 7, 5]),((2,8),[0, 1, 2, 8, 6, 3, 4, 5]),((3,8),[0, 1, 6, 8, 3, 4, 5]),((1,8),[0, 1, 8, 6, 3, 4, 5]),((0,2),[0, 2, 1, 6, 3, 4, 5]),((0,4),[0, 4, 3, 2, 1, 7, 5]),((0,8),[0, 8, 6, 1, 2, 3, 4, 5])]⟩)) []) else
  none

private theorem checked2 : ∀ j : Fin 14, eligible (profile 2) (profile j) →
    Checks (profile 2) (profile j) (row2 j) := by decide +kernel

theorem choose2 (j : Fin 14) (h : eligible (profile 2) (profile j)) :
    Certificate (profile 2) (profile j) := certificate (checked2 j h)

private def row3 (j : Fin 14) : Option (Entry 5) :=
  if j.val=3 then some (.basic (.fork 0 2 (.leaf (.pay ⟨[1, 2, 3, 7, 8],[],[1, 2, 3, 4, 7, 0, 6, 8],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 2,some 1,none,some 3,some 4,some 5]),((1,7),[some 0,some 2,some 1,none,some 7,some 4,some 5]),((1,8),[some 0,some 1,none,some 8,some 6,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((2,8),[some 0,some 1,some 2,none,some 8,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((3,8),[some 0,some 2,some 3,none,some 8,some 6,some 4,some 5]),((7,8),[some 0,some 6,some 8,none,some 7,some 4,some 5])],[((5,8),[0, 1, 2, 3, 4, 6, 8, 5]),((3,8),[0, 1, 2, 3, 8, 6, 4, 5]),((2,8),[0, 1, 2, 8, 6, 4, 5]),((1,8),[0, 2, 1, 8, 6, 4, 5]),((1,5),[0, 6, 4, 3, 2, 1, 5])]⟩)) (.fork 2 5 (.leaf (.pay ⟨[1, 2, 3, 7],[8],[1, 2, 3, 4, 7],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 6,some 4,some 3,none,some 1,some 2,some 5]),((1,7),[some 0,some 1,none,some 7,some 4,some 3,some 2,some 5]),((1,8),[some 0,some 1,none,some 8,some 6,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((2,8),[some 0,some 1,some 2,none,some 8,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((3,8),[some 0,some 6,some 8,none,some 3,some 2,some 5]),((7,8),[some 0,some 6,some 8,none,some 7,some 4,some 5])],[((5,8),[0, 1, 2, 3, 4, 6, 8, 5]),((3,8),[0, 1, 2, 3, 8, 6, 4, 5]),((2,8),[0, 1, 2, 8, 6, 4, 5]),((1,8),[0, 1, 8, 6, 4, 3, 2, 5]),((1,3),[0, 6, 4, 3, 1, 2, 5]),((1,5),[0, 6, 4, 3, 2, 1, 5]),((6,7),[0, 6, 7, 4, 3, 2, 5]),((4,8),[0, 6, 8, 4, 3, 2, 5]),((7,8),[0, 6, 8, 7, 4, 3, 2, 5]),((0,8),[0, 8, 6, 4, 3, 2, 5])]⟩)) (.leaf (.pay ⟨[1, 2, 5, 7],[8],[2, 1, 0, 7, 4, 5],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,5),[some 0,some 6,some 4,some 3,some 2,some 1,none,some 5]),((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 4,some 5]),((1,8),[some 0,some 1,none,some 8,some 6,some 4,some 5]),((2,5),[some 0,some 6,some 4,some 3,some 2,none,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((2,8),[some 0,some 1,some 2,none,some 8,some 6,some 4,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 4,some 7,none,some 5]),((5,8),[some 0,some 7,some 4,some 6,some 8,none,some 5]),((7,8),[some 0,some 6,some 8,none,some 7,some 4,some 5])],[((5,8),[0, 1, 2, 3, 4, 6, 8, 5]),((3,8),[0, 1, 2, 3, 8, 6, 4, 5]),((2,8),[0, 1, 2, 8, 6, 4, 5]),((1,5),[0, 6, 4, 3, 2, 1, 5]),((1,8),[0, 6, 8, 1, 2, 3, 4, 5])]⟩)))) []) else
  if j.val=6 then some (.basic (.leaf (.pay ⟨[1, 2, 3, 5],[6],[1, 2, 3, 4, 5],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 7,some 4,some 5]),((1,5),[some 0,some 6,some 4,some 3,some 2,some 1,none,some 5]),((1,6),[some 0,some 6,none,some 1,some 2,some 3,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,5),[some 0,some 6,some 4,some 3,some 2,none,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((3,5),[some 0,some 1,some 2,some 7,some 4,some 3,none,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 4,some 6,none,some 5])],[((5,8),[0, 1, 2, 3, 4, 6, 8, 5]),((3,8),[0, 1, 2, 3, 8, 6, 4, 5]),((3,5),[0, 1, 2, 7, 4, 3, 5]),((6,7),[0, 1, 2, 7, 6, 4, 5]),((2,8),[0, 1, 2, 8, 6, 4, 5]),((1,3),[0, 1, 3, 2, 7, 4, 5]),((1,5),[0, 6, 4, 3, 2, 1, 5]),((1,8),[0, 6, 8, 1, 2, 3, 4, 5])]⟩)) []) else
  none

private theorem checked3 : ∀ j : Fin 14, eligible (profile 3) (profile j) →
    Checks (profile 3) (profile j) (row3 j) := by decide +kernel

theorem choose3 (j : Fin 14) (h : eligible (profile 3) (profile j)) :
    Certificate (profile 3) (profile j) := certificate (checked3 j h)

end Erdos556External.C20Q5Certificates

namespace Erdos556External.C20Q5Certificates
open C32WeakDetourData (Core eligible ValidProfile)
open C20WeakDetourData
open C32Q5Certificates (profile)
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private def row4 (j : Fin 14) : Option (Entry 5) :=
  if j.val=4 then some (.basic (.leaf (.pay ⟨[0, 2, 3, 7],[8],[0, 1, 2, 3, 4, 7],[((0,2),[some 0,none,some 2,some 1,some 6,some 4,some 5]),((0,3),[some 0,none,some 3,some 2,some 1,some 6,some 4,some 5]),((0,7),[some 0,none,some 7,some 1,some 2,some 3,some 4,some 5]),((0,8),[some 0,none,some 8,some 6,some 1,some 7,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((2,8),[some 0,some 1,some 2,none,some 8,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((3,8),[some 0,some 1,some 6,some 8,none,some 3,some 4,some 5]),((7,8),[some 0,some 1,some 6,some 8,none,some 7,some 4,some 5])],[((5,8),[0, 1, 2, 3, 4, 6, 8, 5]),((3,8),[0, 1, 2, 3, 8, 6, 4, 5]),((2,8),[0, 1, 2, 8, 6, 4, 5]),((2,5),[0, 1, 6, 4, 3, 2, 5]),((7,8),[0, 1, 6, 8, 7, 4, 5]),((0,3),[0, 3, 2, 1, 6, 4, 5]),((0,8),[0, 8, 6, 1, 2, 3, 4, 5])]⟩)) []) else
  none

private theorem checked4 : ∀ j : Fin 14, eligible (profile 4) (profile j) →
    Checks (profile 4) (profile j) (row4 j) := by decide +kernel

theorem choose4 (j : Fin 14) (h : eligible (profile 4) (profile j)) :
    Certificate (profile 4) (profile j) := certificate (checked4 j h)

private def row5 (j : Fin 14) : Option (Entry 5) :=
  if j.val=5 then some (.basic (.leaf (.pay ⟨[1, 2, 3, 6],[7],[1, 2, 3, 4, 6],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5])],[((3,8),[0, 1, 2, 3, 8, 6, 4, 5]),((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((7,8),[0, 1, 2, 6, 8, 7, 4, 5]),((2,8),[0, 1, 2, 8, 6, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5]),((1,8),[0, 1, 8, 6, 2, 3, 4, 5])]⟩)) []) else
  if j.val=6 then some (.basic (.leaf (.pay ⟨[1, 2, 5, 7],[8],[1, 2, 7, 4, 5],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,5),[some 0,some 7,some 4,some 3,some 2,some 1,none,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((1,8),[some 0,some 1,none,some 8,some 6,some 4,some 5]),((2,5),[some 0,some 7,some 4,some 3,some 2,none,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((2,8),[some 0,some 1,some 2,none,some 8,some 6,some 4,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 4,some 7,none,some 5]),((5,8),[some 0,some 1,some 2,some 6,some 8,none,some 5]),((7,8),[some 0,some 7,none,some 8,some 6,some 4,some 5])],[((5,8),[0, 1, 2, 3, 4, 6, 8, 5]),((3,8),[0, 1, 2, 3, 8, 6, 4, 5]),((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((4,8),[0, 1, 2, 6, 8, 4, 5]),((7,8),[0, 1, 2, 6, 8, 7, 4, 5]),((2,8),[0, 1, 2, 8, 6, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5]),((1,8),[0, 1, 8, 6, 2, 3, 4, 5]),((1,5),[0, 7, 4, 3, 2, 1, 5]),((0,8),[0, 8, 6, 2, 3, 4, 5])]⟩)) []) else
  none

private theorem checked5 : ∀ j : Fin 14, eligible (profile 5) (profile j) →
    Checks (profile 5) (profile j) (row5 j) := by decide +kernel

theorem choose5 (j : Fin 14) (h : eligible (profile 5) (profile j)) :
    Certificate (profile 5) (profile j) := certificate (checked5 j h)

private def row6 (j : Fin 14) : Option (Entry 5) :=
  if j.val=0 then some (.basic (.leaf (.pay ⟨[3, 4, 5, 7],[8],[5, 4, 3, 2, 7],[((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5]),((3,5),[some 0,some 1,some 2,some 6,some 4,some 3,none,some 5]),((3,7),[some 0,some 1,some 2,some 7,none,some 3,some 4,some 5]),((3,8),[some 0,some 6,some 8,none,some 3,some 4,some 5]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5]),((4,7),[some 0,some 1,some 2,some 7,none,some 4,some 5]),((4,8),[some 0,some 1,some 2,some 6,some 8,none,some 4,some 5]),((5,7),[some 0,some 6,some 4,some 3,some 2,some 7,none,some 5]),((5,8),[some 0,some 1,some 2,some 6,some 8,none,some 5]),((7,8),[some 0,some 7,none,some 8,some 6,some 4,some 5])],[((5,8),[0, 1, 2, 3, 4, 6, 8, 5]),((3,8),[0, 1, 2, 3, 8, 6, 4, 5]),((3,5),[0, 1, 2, 6, 4, 3, 5]),((4,8),[0, 1, 2, 6, 8, 4, 5]),((6,7),[0, 1, 2, 7, 6, 4, 5]),((7,8),[0, 1, 2, 7, 8, 6, 4, 5]),((2,8),[0, 1, 2, 8, 6, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5]),((1,8),[0, 1, 8, 6, 2, 3, 4, 5]),((1,5),[0, 6, 4, 3, 2, 1, 5]),((0,8),[0, 8, 6, 2, 3, 4, 5])]⟩)) []) else
  if j.val=3 then some (.basic (.leaf (.pay ⟨[1, 2, 3, 7],[8],[1, 2, 3, 4, 7],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4,some 5]),((1,7),[some 0,some 6,some 2,some 1,none,some 7,some 4,some 5]),((1,8),[some 0,some 1,none,some 8,some 6,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((2,8),[some 0,some 1,some 2,none,some 8,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((3,8),[some 0,some 6,some 8,none,some 3,some 4,some 5]),((7,8),[some 0,some 6,some 8,none,some 7,some 4,some 5])],[((5,8),[0, 1, 2, 3, 4, 6, 8, 5]),((3,8),[0, 1, 2, 3, 8, 6, 4, 5]),((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((4,8),[0, 1, 2, 6, 8, 4, 5]),((7,8),[0, 1, 2, 6, 8, 7, 4, 5]),((2,8),[0, 1, 2, 8, 6, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5]),((1,8),[0, 1, 8, 6, 2, 3, 4, 5]),((1,5),[0, 6, 4, 3, 2, 1, 5]),((0,8),[0, 8, 6, 2, 3, 4, 5])]⟩)) []) else
  if j.val=5 then some (.basic (.leaf (.pay ⟨[1, 2, 3, 7],[8],[1, 2, 3, 4, 7],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((1,8),[some 0,some 1,none,some 8,some 6,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((2,8),[some 0,some 1,some 2,none,some 8,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((3,8),[some 0,some 6,some 8,none,some 3,some 4,some 5]),((7,8),[some 0,some 6,some 8,none,some 7,some 4,some 5])],[((5,8),[0, 1, 2, 3, 4, 6, 8, 5]),((3,8),[0, 1, 2, 3, 8, 6, 4, 5]),((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((4,8),[0, 1, 2, 6, 8, 4, 5]),((7,8),[0, 1, 2, 6, 8, 7, 4, 5]),((2,8),[0, 1, 2, 8, 6, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5]),((1,8),[0, 1, 8, 6, 2, 3, 4, 5]),((1,5),[0, 6, 4, 3, 2, 1, 5]),((0,8),[0, 8, 6, 2, 3, 4, 5])]⟩)) []) else
  if j.val=6 then some (.basic (.leaf (.pay ⟨[0, 1, 3, 7],[8],[1, 0, 7, 2, 3],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,3),[some 0,none,some 3,some 2,some 6,some 4,some 5]),((0,7),[some 0,none,some 7,some 2,some 3,some 4,some 5]),((0,8),[some 0,none,some 8,some 6,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((1,8),[some 0,some 1,none,some 8,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((3,8),[some 0,some 6,some 8,none,some 3,some 4,some 5]),((7,8),[some 0,some 6,some 8,none,some 7,some 4,some 5])],[((5,8),[0, 1, 2, 3, 4, 6, 8, 5]),((3,8),[0, 1, 2, 3, 8, 6, 4, 5]),((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((4,8),[0, 1, 2, 6, 8, 4, 5]),((7,8),[0, 1, 2, 6, 8, 7, 4, 5]),((2,8),[0, 1, 2, 8, 6, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5]),((1,8),[0, 1, 8, 6, 2, 3, 4, 5]),((1,5),[0, 6, 4, 3, 2, 1, 5]),((0,8),[0, 8, 6, 2, 3, 4, 5])]⟩)) []) else
  if j.val=10 then some (.direct [0, 6, 4, 3, 2, 7, 5]) else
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

end Erdos556External.C20Q5Certificates

namespace Erdos556External.C20Q5Certificates
open C32WeakDetourData (Core eligible ValidProfile)
open C20WeakDetourData
open C32Q5Certificates (profile)
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private def row8 (_ : Fin 14) : Option (Entry 5) :=
  none

private theorem checked8 : ∀ j : Fin 14, eligible (profile 8) (profile j) →
    Checks (profile 8) (profile j) (row8 j) := by decide +kernel

theorem choose8 (j : Fin 14) (h : eligible (profile 8) (profile j)) :
    Certificate (profile 8) (profile j) := certificate (checked8 j h)

private def row9 (_ : Fin 14) : Option (Entry 5) :=
  none

private theorem checked9 : ∀ j : Fin 14, eligible (profile 9) (profile j) →
    Checks (profile 9) (profile j) (row9 j) := by decide +kernel

theorem choose9 (j : Fin 14) (h : eligible (profile 9) (profile j)) :
    Certificate (profile 9) (profile j) := certificate (checked9 j h)

private def row10 (j : Fin 14) : Option (Entry 5) :=
  if j.val=0 then some (.basic (.leaf (.pay ⟨[1, 2, 3, 7],[8],[1, 0, 7, 2, 3],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((1,8),[some 0,some 7,some 2,some 1,none,some 8,some 6,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,7),[some 0,some 7,none,some 2,some 3,some 4,some 5]),((2,8),[some 0,some 1,some 2,none,some 8,some 6,some 5]),((3,7),[some 0,some 1,some 2,some 7,none,some 3,some 4,some 5]),((3,8),[some 0,some 1,some 2,some 3,none,some 8,some 6,some 5]),((7,8),[some 0,some 1,some 2,some 7,none,some 8,some 6,some 5])],[((4,8),[0, 1, 2, 3, 4, 8, 6, 5]),((3,8),[0, 1, 2, 3, 8, 6, 5]),((7,8),[0, 1, 2, 7, 8, 6, 5]),((1,4),[0, 1, 4, 3, 2, 6, 5]),((1,8),[0, 1, 8, 6, 2, 3, 4, 5]),((1,3),[0, 6, 2, 1, 3, 4, 5]),((6,7),[0, 6, 7, 2, 3, 4, 5]),((2,8),[0, 6, 8, 2, 3, 4, 5]),((0,8),[0, 8, 6, 2, 3, 4, 5])]⟩)) []) else
  if j.val=6 then some (.direct [0, 7, 4, 3, 2, 6, 5]) else
  if j.val=10 then some (.basic (.leaf (.pay ⟨[0, 1, 4, 7],[8],[1, 0, 7, 5, 4],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,4),[some 0,none,some 4,some 3,some 2,some 6,some 5]),((0,7),[some 0,none,some 7,some 2,some 3,some 4,some 5]),((0,8),[some 0,none,some 8,some 6,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 2,some 6,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((1,8),[some 0,some 1,none,some 8,some 6,some 2,some 7,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 5]),((4,8),[some 0,some 1,some 2,some 6,some 8,none,some 4,some 5]),((7,8),[some 0,some 1,some 2,some 6,some 8,none,some 7,some 5])],[((4,8),[0, 1, 2, 3, 4, 8, 6, 5]),((3,8),[0, 1, 2, 3, 8, 6, 5]),((7,8),[0, 1, 2, 6, 8, 7, 5]),((1,4),[0, 1, 4, 3, 2, 6, 5]),((1,8),[0, 1, 8, 6, 2, 3, 4, 5]),((1,3),[0, 6, 2, 1, 3, 4, 5]),((6,7),[0, 6, 7, 2, 3, 4, 5]),((2,8),[0, 6, 8, 2, 3, 4, 5]),((0,8),[0, 8, 6, 2, 3, 4, 5])]⟩)) []) else
  none

private theorem checked10 : ∀ j : Fin 14, eligible (profile 10) (profile j) →
    Checks (profile 10) (profile j) (row10 j) := by decide +kernel

theorem choose10 (j : Fin 14) (h : eligible (profile 10) (profile j)) :
    Certificate (profile 10) (profile j) := certificate (checked10 j h)

private def row11 (_ : Fin 14) : Option (Entry 5) :=
  none

private theorem checked11 : ∀ j : Fin 14, eligible (profile 11) (profile j) →
    Checks (profile 11) (profile j) (row11 j) := by decide +kernel

theorem choose11 (j : Fin 14) (h : eligible (profile 11) (profile j)) :
    Certificate (profile 11) (profile j) := certificate (checked11 j h)

end Erdos556External.C20Q5Certificates

namespace Erdos556External.C20Q5Certificates
open C32WeakDetourData (Core eligible ValidProfile)
open C20WeakDetourData
open C32Q5Certificates (profile)
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private def row12 (j : Fin 14) : Option (Entry 5) :=
  if j.val=1 then some (.basic (.leaf (.pay ⟨[1, 4, 5, 6],[7],[1, 0, 6, 5, 4],[((1,4),[some 0,some 1,none,some 4,some 3,some 6,some 5]),((1,5),[some 0,some 6,some 3,some 2,some 1,none,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 4,none,some 6,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 7,none,some 4,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 6,none,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 7,none,some 5]),((6,7),[some 0,some 1,some 2,some 3,some 7,none,some 6,some 5])],[((4,8),[0, 1, 2, 3, 4, 8, 6, 5]),((5,8),[0, 1, 2, 3, 6, 8, 5]),((6,7),[0, 1, 2, 3, 7, 6, 5]),((7,8),[0, 1, 2, 3, 7, 8, 6, 5]),((2,4),[0, 1, 2, 4, 3, 6, 5]),((1,8),[0, 1, 8, 6, 3, 4, 5]),((1,4),[0, 6, 3, 2, 1, 4, 5])]⟩)) []) else
  if j.val=12 then some (.basic (.leaf (.pay ⟨[1, 4, 5, 7],[8],[1, 0, 7, 5, 4],[((1,4),[some 0,some 1,none,some 4,some 3,some 6,some 5]),((1,5),[some 0,some 6,some 3,some 2,some 1,none,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((1,8),[some 0,some 1,none,some 8,some 6,some 3,some 4,some 5]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 5]),((4,8),[some 0,some 6,some 8,none,some 4,some 3,some 7,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 7,none,some 5]),((5,8),[some 0,some 1,some 2,some 3,some 6,some 8,none,some 5]),((7,8),[some 0,some 6,some 8,none,some 7,some 3,some 4,some 5])],[((4,8),[0, 1, 2, 3, 4, 8, 6, 5]),((6,7),[0, 1, 2, 3, 6, 7, 5]),((5,8),[0, 1, 2, 3, 6, 8, 5]),((7,8),[0, 1, 2, 3, 6, 8, 7, 5]),((3,8),[0, 1, 2, 3, 8, 6, 5]),((2,4),[0, 1, 2, 4, 3, 6, 5]),((2,8),[0, 1, 2, 8, 6, 3, 4, 5]),((1,8),[0, 1, 8, 6, 3, 4, 5]),((1,4),[0, 6, 3, 2, 1, 4, 5])]⟩)) []) else
  none

private theorem checked12 : ∀ j : Fin 14, eligible (profile 12) (profile j) →
    Checks (profile 12) (profile j) (row12 j) := by decide +kernel

theorem choose12 (j : Fin 14) (h : eligible (profile 12) (profile j)) :
    Certificate (profile 12) (profile j) := certificate (checked12 j h)

private def row13 (j : Fin 14) : Option (Entry 5) :=
  if j.val=2 then some (.basic (.leaf (.pay ⟨[0, 1, 2, 7],[8],[0, 1, 2, 3, 7],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,2),[some 0,none,some 2,some 1,some 6,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 1,some 2,some 3,some 4,some 5]),((0,8),[some 0,none,some 8,some 6,some 3,some 4,some 5]),((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((1,8),[some 0,some 1,none,some 8,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((2,8),[some 0,some 1,some 2,none,some 8,some 6,some 5]),((7,8),[some 0,some 1,some 7,none,some 8,some 6,some 5])],[((4,8),[0, 1, 2, 3, 4, 8, 6, 5]),((5,8),[0, 1, 2, 3, 6, 8, 5]),((6,7),[0, 1, 2, 3, 7, 6, 5]),((7,8),[0, 1, 2, 3, 7, 8, 6, 5]),((3,8),[0, 1, 2, 3, 8, 6, 5]),((2,4),[0, 1, 2, 4, 3, 6, 5]),((2,8),[0, 1, 2, 8, 6, 3, 4, 5]),((1,8),[0, 1, 8, 6, 3, 4, 5]),((0,2),[0, 2, 1, 6, 3, 4, 5]),((0,4),[0, 4, 3, 2, 1, 6, 5]),((0,8),[0, 8, 6, 1, 2, 3, 4, 5])]⟩)) []) else
  if j.val=13 then some (.basic (.leaf (.pay ⟨[0, 1, 2, 4],[8],[0, 1, 2, 3, 4],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,2),[some 0,none,some 2,some 1,some 6,some 3,some 4,some 5]),((0,4),[some 0,none,some 4,some 3,some 2,some 1,some 6,some 5]),((0,8),[some 0,none,some 8,some 6,some 1,some 7,some 5]),((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 6,some 5]),((1,8),[some 0,some 1,none,some 8,some 6,some 3,some 4,some 5]),((2,4),[some 0,some 1,some 2,none,some 4,some 3,some 6,some 5]),((2,8),[some 0,some 1,some 2,none,some 8,some 6,some 5]),((4,8),[some 0,some 1,some 6,some 8,none,some 4,some 5])],[((4,8),[0, 1, 2, 3, 4, 8, 6, 5]),((5,8),[0, 1, 2, 3, 6, 8, 5]),((7,8),[0, 1, 2, 3, 6, 8, 7, 5]),((3,8),[0, 1, 2, 3, 8, 6, 5]),((2,4),[0, 1, 2, 4, 3, 6, 5]),((2,8),[0, 1, 2, 8, 6, 3, 4, 5]),((1,8),[0, 1, 8, 6, 3, 4, 5]),((0,2),[0, 2, 1, 6, 3, 4, 5]),((0,4),[0, 4, 3, 2, 1, 6, 5]),((0,8),[0, 8, 6, 1, 2, 3, 4, 5])]⟩)) []) else
  none

private theorem checked13 : ∀ j : Fin 14, eligible (profile 13) (profile j) →
    Checks (profile 13) (profile j) (row13 j) := by decide +kernel

theorem choose13 (j : Fin 14) (h : eligible (profile 13) (profile j)) :
    Certificate (profile 13) (profile j) := certificate (checked13 j h)

end Erdos556External.C20Q5Certificates

namespace Erdos556External.C20Q5Certificates
open C32WeakDetourData (Core eligible ValidProfile)
open C20WeakDetourData
open C32Q5Certificates (profile profile_cover)
set_option autoImplicit false
set_option maxHeartbeats 0

private theorem table (i j : Fin 14) (h : eligible (profile i) (profile j)) :
    Certificate (profile i) (profile j) := by
  fin_cases i
  · exact choose0 j h
  · exact choose1 j h
  · exact choose2 j h
  · exact choose3 j h
  · exact choose4 j h
  · exact choose5 j h
  · exact choose6 j h
  · exact choose7 j h
  · exact choose8 j h
  · exact choose9 j h
  · exact choose10 j h
  · exact choose11 j h
  · exact choose12 j h
  · exact choose13 j h

theorem choose (B C : Finset (Core 5)) (left : ValidProfile B) (right : ValidProfile C)
    (room : eligible B C) : Certificate B C := by
  obtain ⟨i,rfl⟩ := profile_cover B left
  obtain ⟨j,rfl⟩ := profile_cover C right
  exact table i j room

#print axioms choose
end Erdos556External.C20Q5Certificates
