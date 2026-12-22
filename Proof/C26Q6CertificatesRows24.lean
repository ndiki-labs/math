module
public meta import Lean.PrivateName
import all C26WeakDetourData
import all C32Q6CertificatesRows24

namespace Erdos556External.C26Q6Certificates
open C32WeakDetourData
open C32Q6Certificates (profile)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "rowC286At24%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows24 `Erdos556External.C32Q6Certificates.row24))

macro "checkC286At24%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows24 `Erdos556External.C32Q6Certificates.check24))

private theorem guard24 : ∀ j : Fin 26, eligible (profile 24) (profile j) →
    C26WeakDetourData.Checks (profile 24) (profile j) (rowC286At24% j) := by decide +kernel

theorem choose24 (j : Fin 26) (h : eligible (profile 24) (profile j)) :
    C26WeakDetourData.Certificate (profile 24) (profile j) :=
  C26WeakDetourData.certificate _ _ _ (checkC286At24% j h) (guard24 j h)

macro "rowC286At25%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows24 `Erdos556External.C32Q6Certificates.row25))

private def row25Revision (j : Fin 26) : Option (Step 6) :=
  if j.val = 25 then
    some (.pay 1 ⟨[0, 3, 7, 8],[9],[3, 2, 7, 0, 8],[((0,3),[some 0,none,some 3,some 2,some 7,some 4,some 5,some 6]),((0,7),[some 0,none,some 7,some 2,some 3,some 4,some 5,some 6]),((0,8),[some 0,none,some 8,some 2,some 3,some 4,some 5,some 6]),((0,9),[some 0,none,some 9,some 1,some 2,some 3,some 4,some 5,some 6]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5,some 6]),((3,8),[some 0,some 1,some 2,some 3,none,some 8,some 4,some 5,some 6]),((3,9),[some 0,some 1,some 9,none,some 3,some 2,some 7,some 6]),((7,8),[some 0,some 1,some 2,some 3,some 4,some 7,none,some 8,some 6]),((7,9),[some 0,some 1,some 9,none,some 7,some 2,some 8,some 6]),((8,9),[some 0,some 1,some 9,none,some 8,some 2,some 7,some 6])],[((7,8),[0, 1, 2, 3, 4, 7, 8, 6]),((3,5),[0, 1, 2, 3, 5, 4, 7, 6]),((1,3),[0, 1, 3, 2, 7, 4, 5, 6]),((2,9),[0, 1, 9, 2, 3, 4, 5, 6]),((3,9),[0, 1, 9, 3, 2, 7, 4, 5, 6]),((4,9),[0, 1, 9, 4, 3, 2, 7, 6]),((5,9),[0, 1, 9, 5, 4, 3, 2, 7, 6]),((7,9),[0, 1, 9, 7, 2, 3, 4, 5, 6]),((8,9),[0, 1, 9, 8, 2, 3, 4, 5, 6]),((6,9),[0, 7, 4, 3, 2, 1, 9, 6]),((0,9),[0, 9, 1, 2, 3, 4, 5, 6])]⟩)
  else rowC286At25% j

private theorem guard25 : ∀ j : Fin 26, eligible (profile 25) (profile j) →
    Accepts (profile 25) (profile j) (row25Revision j) ∧
      C26WeakDetourData.Checks (profile 25) (profile j) (row25Revision j) := by decide +kernel

theorem choose25 (j : Fin 26) (h : eligible (profile 25) (profile j)) :
    C26WeakDetourData.Certificate (profile 25) (profile j) :=
  C26WeakDetourData.certificate _ _ _ (guard25 j h).1 (guard25 j h).2

#print axioms choose25

end Erdos556External.C26Q6Certificates
