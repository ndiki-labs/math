module
import all C22WeakDetourData
import all C32Q6Certificates

namespace Erdos556External.C22Q6Certificates
open C32WeakDetourData (Core eligible ValidProfile)
open C22WeakDetourData
open C32Q6Certificates (profile)
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private def row20 (j : Fin 26) : Option (Entry 6) :=
  if j.val=2 then some (.withStar ⟨0,.pay ⟨[1, 2, 7, 8],[9],[2, 1, 7, 3, 8],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5,some 6]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5,some 6]),((1,8),[some 0,some 1,none,some 8,some 3,some 4,some 5,some 6]),((1,9),[some 0,some 9,none,some 1,some 2,some 3,some 4,some 5,some 6]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5,some 6]),((2,8),[some 0,some 1,some 2,none,some 8,some 3,some 4,some 5,some 6]),((2,9),[some 0,some 9,none,some 2,some 1,some 8,some 3,some 7,some 6]),((7,8),[some 0,some 1,some 2,some 3,some 8,none,some 7,some 6]),((7,9),[some 0,some 9,none,some 7,some 3,some 4,some 5,some 6]),((8,9),[some 0,some 9,none,some 8,some 1,some 2,some 3,some 7,some 6])],[((2,5),[0, 1, 2, 5, 4, 3, 7, 6]),((2,4),[0, 1, 7, 3, 2, 4, 5, 6]),((7,8),[0, 1, 7, 8, 3, 4, 5, 6]),((0,2),[0, 2, 1, 7, 3, 4, 5, 6]),((1,9),[0, 9, 1, 2, 3, 4, 5, 6]),((2,9),[0, 9, 2, 1, 7, 3, 4, 5, 6]),((4,9),[0, 9, 4, 3, 2, 1, 7, 6]),((5,9),[0, 9, 5, 4, 3, 2, 1, 7, 6]),((7,9),[0, 9, 7, 1, 2, 3, 4, 5, 6]),((8,9),[0, 9, 8, 1, 2, 3, 4, 5, 6])]⟩⟩ [0, 2, 1, 7, 3, 4, 5, 6]) else
  if j.val=13 then some (.direct [0, 1, 8, 5, 4, 3, 7, 6]) else
  if j.val=20 then some (.withStar ⟨0,.pay ⟨[2, 4, 5, 7],[8],[2, 1, 7, 3, 4, 5],[((2,4),[some 0,some 1,some 2,none,some 4,some 3,some 7,some 6]),((2,5),[some 0,some 1,some 2,none,some 5,some 4,some 3,some 7,some 6]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5,some 6]),((2,8),[some 0,some 1,some 2,none,some 8,some 3,some 4,some 5,some 6]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5,some 6]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 6]),((4,8),[some 0,some 1,some 2,some 3,some 4,none,some 8,some 6]),((5,7),[some 0,some 1,some 2,some 3,some 4,some 5,none,some 7,some 6]),((5,8),[some 0,some 1,some 2,some 3,some 4,some 5,none,some 8,some 6]),((7,8),[some 0,some 1,some 2,some 3,some 7,none,some 8,some 6])],[((2,5),[0, 1, 2, 5, 4, 3, 7, 6]),((2,4),[0, 1, 7, 3, 2, 4, 5, 6]),((7,8),[0, 1, 7, 8, 3, 4, 5, 6]),((0,2),[0, 2, 1, 7, 3, 4, 5, 6]),((0,5),[0, 5, 4, 3, 2, 1, 7, 6]),((2,9),[0, 9, 2, 1, 7, 3, 4, 5, 6]),((4,9),[0, 9, 4, 3, 2, 1, 7, 6]),((5,9),[0, 9, 5, 4, 3, 2, 1, 7, 6]),((7,9),[0, 9, 7, 1, 2, 3, 4, 5, 6]),((8,9),[0, 9, 8, 1, 2, 3, 4, 5, 6])]⟩⟩ [0, 2, 1, 7, 3, 4, 5, 6]) else
  none

private theorem checked20 : ∀ j : Fin 26, eligible (profile 20) (profile j) →
    Checks (profile 20) (profile j) (row20 j) := by decide +kernel

theorem choose20 (j : Fin 26) (h : eligible (profile 20) (profile j)) :
    Certificate (profile 20) (profile j) := certificate (checked20 j h)

private def row21 (_ : Fin 26) : Option (Entry 6) :=
  none

private theorem checked21 : ∀ j : Fin 26, eligible (profile 21) (profile j) →
    Checks (profile 21) (profile j) (row21 j) := by decide +kernel

theorem choose21 (j : Fin 26) (h : eligible (profile 21) (profile j)) :
    Certificate (profile 21) (profile j) := certificate (checked21 j h)

private def row22 (j : Fin 26) : Option (Entry 6) :=
  if j.val=3 then some (.withStar ⟨1,.pay ⟨[5, 6, 7, 8],[9],[5, 6, 7, 0, 8],[((5,6),[some 0,some 1,some 2,some 3,some 4,some 5,none,some 6]),((5,7),[some 0,some 1,some 2,some 3,some 4,some 5,none,some 7,some 6]),((5,8),[some 0,some 1,some 2,some 3,some 4,some 8,none,some 5,some 6]),((5,9),[some 0,some 1,some 9,none,some 5,some 4,some 7,some 6]),((6,7),[some 0,some 1,some 2,some 3,some 4,some 7,none,some 6]),((6,8),[some 0,some 1,some 2,some 3,some 4,some 8,none,some 6]),((6,9),[some 0,some 7,some 4,some 3,some 2,some 1,some 9,none,some 6]),((7,8),[some 0,some 1,some 2,some 3,some 4,some 8,none,some 7,some 6]),((7,9),[some 0,some 1,some 9,none,some 7,some 4,some 5,some 6]),((8,9),[some 0,some 1,some 9,none,some 8,some 4,some 5,some 6])],[((7,8),[0, 1, 2, 3, 4, 8, 7, 6]),((3,5),[0, 1, 2, 3, 5, 4, 7, 6]),((2,9),[0, 1, 9, 2, 3, 4, 5, 6]),((1,5),[0, 7, 4, 3, 2, 1, 5, 6]),((5,9),[0, 7, 4, 3, 2, 1, 9, 5, 6]),((6,9),[0, 7, 4, 3, 2, 1, 9, 6]),((7,9),[0, 7, 9, 1, 2, 3, 4, 5, 6]),((8,9),[0, 8, 9, 1, 2, 3, 4, 5, 6]),((0,9),[0, 9, 1, 2, 3, 4, 5, 6])]⟩⟩ [0, 7, 4, 3, 2, 1, 5, 6]) else
  if j.val=6 then some (.withStar ⟨1,.pay ⟨[2, 3, 7, 8],[9],[3, 2, 8, 0, 7],[((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5,some 6]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5,some 6]),((2,8),[some 0,some 1,some 2,none,some 8,some 4,some 5,some 6]),((2,9),[some 0,some 1,some 9,none,some 2,some 3,some 4,some 5,some 6]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5,some 6]),((3,8),[some 0,some 1,some 2,some 3,none,some 8,some 4,some 5,some 6]),((3,9),[some 0,some 1,some 9,none,some 3,some 4,some 5,some 6]),((7,8),[some 0,some 1,some 2,some 3,some 4,some 8,none,some 7,some 6]),((7,9),[some 0,some 1,some 9,none,some 7,some 4,some 5,some 6]),((8,9),[some 0,some 1,some 9,none,some 8,some 4,some 5,some 6])],[((7,8),[0, 1, 2, 3, 4, 8, 7, 6]),((3,5),[0, 1, 2, 3, 5, 4, 7, 6]),((1,3),[0, 1, 3, 2, 8, 4, 5, 6]),((2,9),[0, 1, 9, 2, 3, 4, 5, 6]),((3,9),[0, 1, 9, 3, 2, 8, 4, 5, 6]),((8,9),[0, 1, 9, 8, 2, 3, 4, 5, 6]),((5,9),[0, 7, 4, 3, 2, 1, 9, 5, 6]),((6,9),[0, 7, 4, 3, 2, 1, 9, 6]),((7,9),[0, 7, 9, 1, 2, 3, 4, 5, 6]),((4,9),[0, 8, 2, 1, 9, 4, 5, 6]),((0,9),[0, 9, 1, 2, 3, 4, 5, 6])]⟩⟩ [0, 1, 3, 2, 8, 4, 5, 6]) else
  if j.val=22 then some (.withStar ⟨1,.pay ⟨[1, 5, 6, 7, 8],[],[1, 0, 7, 4, 5, 6, 8],[((1,5),[some 0,some 7,some 4,some 3,some 2,some 1,none,some 5,some 6]),((1,6),[some 0,some 7,some 4,some 3,some 2,some 1,none,some 6]),((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 4,some 5,some 6]),((1,8),[some 0,some 7,some 4,some 3,some 2,some 1,none,some 8,some 6]),((5,6),[some 0,some 1,some 2,some 3,some 4,some 5,none,some 6]),((5,7),[some 0,some 1,some 2,some 3,some 4,some 5,none,some 7,some 6]),((5,8),[some 0,some 1,some 2,some 3,some 4,some 5,none,some 8,some 6]),((6,7),[some 0,some 1,some 2,some 3,some 4,some 7,none,some 6]),((6,8),[some 0,some 1,some 2,some 3,some 4,some 8,none,some 6]),((7,8),[some 0,some 1,some 2,some 3,some 4,some 7,none,some 8,some 6])],[((7,8),[0, 1, 2, 3, 4, 7, 8, 6]),((3,5),[0, 1, 2, 3, 5, 4, 7, 6]),((1,5),[0, 7, 4, 3, 2, 1, 5, 6]),((5,9),[0, 7, 4, 3, 2, 1, 9, 5, 6]),((6,9),[0, 7, 4, 3, 2, 1, 9, 6]),((8,9),[0, 7, 4, 3, 2, 1, 9, 8, 6]),((7,9),[0, 7, 9, 1, 2, 3, 4, 5, 6])]⟩⟩ [0, 7, 4, 3, 2, 1, 5, 6]) else
  if j.val=25 then some (.withStar ⟨1,.pay ⟨[2, 3, 7, 8],[9],[3, 2, 8, 0, 7],[((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5,some 6]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5,some 6]),((2,8),[some 0,some 1,some 2,none,some 8,some 4,some 5,some 6]),((2,9),[some 0,some 1,some 9,none,some 2,some 3,some 4,some 5,some 6]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5,some 6]),((3,8),[some 0,some 1,some 2,some 3,none,some 8,some 4,some 5,some 6]),((3,9),[some 0,some 1,some 9,none,some 3,some 2,some 8,some 6]),((7,8),[some 0,some 1,some 2,some 3,some 4,some 7,none,some 8,some 6]),((7,9),[some 0,some 1,some 9,none,some 7,some 4,some 5,some 6]),((8,9),[some 0,some 1,some 9,none,some 8,some 4,some 5,some 6])],[((7,8),[0, 1, 2, 3, 4, 7, 8, 6]),((3,5),[0, 1, 2, 3, 5, 4, 7, 6]),((1,3),[0, 1, 3, 2, 8, 4, 5, 6]),((2,9),[0, 1, 9, 2, 3, 4, 5, 6]),((3,9),[0, 1, 9, 3, 2, 8, 4, 5, 6]),((4,9),[0, 1, 9, 4, 3, 2, 8, 6]),((5,9),[0, 1, 9, 5, 4, 3, 2, 8, 6]),((7,9),[0, 1, 9, 7, 4, 3, 2, 8, 6]),((8,9),[0, 1, 9, 8, 2, 3, 4, 5, 6]),((6,9),[0, 7, 4, 3, 2, 1, 9, 6]),((0,9),[0, 9, 1, 2, 3, 4, 5, 6])]⟩⟩ [0, 1, 3, 2, 8, 4, 5, 6]) else
  none

private theorem checked22 : ∀ j : Fin 26, eligible (profile 22) (profile j) →
    Checks (profile 22) (profile j) (row22 j) := by decide +kernel

theorem choose22 (j : Fin 26) (h : eligible (profile 22) (profile j)) :
    Certificate (profile 22) (profile j) := certificate (checked22 j h)

private def row23 (j : Fin 26) : Option (Entry 6) :=
  if j.val=4 then some (.withStar ⟨0,.pay ⟨[2, 3, 5, 8],[9],[3, 2, 1, 8, 4, 5],[((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5,some 6]),((2,5),[some 0,some 1,some 2,none,some 5,some 4,some 7,some 6]),((2,8),[some 0,some 1,some 2,none,some 8,some 4,some 5,some 6]),((2,9),[some 0,some 9,none,some 2,some 1,some 7,some 4,some 5,some 6]),((3,5),[some 0,some 1,some 2,some 3,none,some 5,some 4,some 7,some 6]),((3,8),[some 0,some 1,some 2,some 3,none,some 8,some 4,some 5,some 6]),((3,9),[some 0,some 9,none,some 3,some 2,some 1,some 7,some 6]),((5,8),[some 0,some 1,some 2,some 3,some 4,some 8,none,some 5,some 6]),((5,9),[some 0,some 9,none,some 5,some 4,some 8,some 1,some 7,some 6]),((8,9),[some 0,some 9,none,some 8,some 1,some 7,some 4,some 5,some 6])],[((7,8),[0, 1, 2, 3, 4, 8, 7, 6]),((3,5),[0, 1, 2, 3, 5, 4, 7, 6]),((2,5),[0, 1, 7, 4, 3, 2, 5, 6]),((0,2),[0, 2, 3, 4, 8, 1, 7, 6]),((0,3),[0, 3, 2, 1, 7, 4, 5, 6]),((0,5),[0, 5, 4, 3, 2, 1, 7, 6]),((1,9),[0, 9, 1, 2, 3, 4, 5, 6]),((2,9),[0, 9, 2, 1, 7, 4, 5, 6]),((3,9),[0, 9, 3, 2, 1, 7, 4, 5, 6]),((4,9),[0, 9, 4, 3, 2, 1, 7, 6]),((5,9),[0, 9, 5, 4, 3, 2, 1, 7, 6]),((7,9),[0, 9, 7, 1, 2, 3, 4, 5, 6]),((8,9),[0, 9, 8, 1, 2, 3, 4, 5, 6])]⟩⟩ [0, 2, 3, 4, 8, 1, 7, 6]) else
  if j.val=23 then some (.withStar ⟨0,.pay ⟨[4, 5, 7, 8],[9],[5, 4, 7, 1, 8],[((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5,some 6]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 6]),((4,8),[some 0,some 1,some 2,some 3,some 4,none,some 8,some 6]),((4,9),[some 0,some 9,none,some 4,some 3,some 2,some 1,some 7,some 6]),((5,7),[some 0,some 1,some 2,some 3,some 4,some 5,none,some 7,some 6]),((5,8),[some 0,some 1,some 2,some 3,some 4,some 5,none,some 8,some 6]),((5,9),[some 0,some 9,none,some 5,some 4,some 7,some 1,some 8,some 6]),((7,8),[some 0,some 1,some 2,some 3,some 4,some 7,none,some 8,some 6]),((7,9),[some 0,some 9,none,some 7,some 1,some 8,some 4,some 5,some 6]),((8,9),[some 0,some 9,none,some 8,some 1,some 7,some 4,some 5,some 6])],[((7,8),[0, 1, 2, 3, 4, 7, 8, 6]),((3,5),[0, 1, 2, 3, 5, 4, 7, 6]),((2,5),[0, 1, 7, 4, 3, 2, 5, 6]),((0,5),[0, 5, 4, 3, 2, 1, 7, 6]),((1,9),[0, 9, 1, 2, 3, 4, 5, 6]),((2,9),[0, 9, 2, 1, 7, 4, 5, 6]),((3,9),[0, 9, 3, 2, 1, 7, 4, 5, 6]),((4,9),[0, 9, 4, 3, 2, 1, 7, 6]),((5,9),[0, 9, 5, 4, 3, 2, 1, 7, 6]),((7,9),[0, 9, 7, 1, 2, 3, 4, 5, 6]),((8,9),[0, 9, 8, 1, 2, 3, 4, 5, 6])]⟩⟩ [0, 2, 3, 4, 7, 1, 8, 6]) else
  none

private theorem checked23 : ∀ j : Fin 26, eligible (profile 23) (profile j) →
    Checks (profile 23) (profile j) (row23 j) := by decide +kernel

theorem choose23 (j : Fin 26) (h : eligible (profile 23) (profile j)) :
    Certificate (profile 23) (profile j) := certificate (checked23 j h)

end Erdos556External.C22Q6Certificates
