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
  if j.val=0 then some (.small ⟨1,.pay ⟨[0, 4, 6, 7],[8],[4, 5, 6, 0, 7],[((0,4),[some 0,none,some 4,some 3,some 2,some 6,some 5]),((0,6),[some 0,none,some 6,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 2,some 3,some 4,some 5]),((0,8),[some 0,none,some 8,some 1,some 2,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 4,none,some 6,some 5]),((4,7),[some 0,some 1,some 2,some 7,none,some 4,some 5]),((4,8),[some 0,some 6,some 2,some 1,some 8,none,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 7,none,some 6,some 5]),((6,8),[some 0,some 7,some 2,some 1,some 8,none,some 6,some 5]),((7,8),[some 0,some 1,some 8,none,some 7,some 2,some 6,some 5])],[((1,4),[0, 1, 4, 3, 2, 6, 5]),((2,8),[0, 1, 8, 2, 3, 4, 5]),((3,8),[0, 1, 8, 3, 2, 6, 5]),((4,8),[0, 1, 8, 4, 3, 2, 6, 5]),((6,8),[0, 1, 8, 6, 2, 3, 4, 5]),((7,8),[0, 1, 8, 7, 2, 3, 4, 5]),((6,7),[0, 6, 7, 2, 3, 4, 5]),((0,8),[0, 8, 1, 2, 3, 4, 5])]⟩⟩) else
  if j.val=6 then some (.small ⟨1,.direct [0, 7, 4, 3, 2, 6, 5]⟩) else
  if j.val=10 then some (.small ⟨4,.pay ⟨[0, 1, 6, 7],[8],[1, 0, 6, 2, 7],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,6),[some 0,none,some 6,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 2,some 3,some 4,some 5]),((0,8),[some 0,none,some 8,some 4,some 3,some 2,some 6,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((1,8),[some 0,some 6,some 2,some 1,none,some 8,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 5]),((6,8),[some 0,some 1,some 2,some 6,none,some 8,some 4,some 5]),((7,8),[some 0,some 1,some 2,some 7,none,some 8,some 4,some 5])],[((5,8),[0, 1, 2, 3, 4, 8, 5]),((6,8),[0, 1, 2, 3, 4, 8, 6, 5]),((7,8),[0, 1, 2, 3, 4, 8, 7, 5]),((3,8),[0, 1, 2, 3, 8, 4, 5]),((1,4),[0, 1, 4, 3, 2, 6, 5]),((1,8),[0, 1, 8, 4, 3, 2, 6, 5]),((1,3),[0, 6, 2, 1, 3, 4, 5]),((6,7),[0, 6, 7, 2, 3, 4, 5]),((0,8),[0, 8, 4, 3, 2, 6, 5])]⟩⟩) else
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

end Erdos556External.C24Q5Certificates
