module
public meta import Lean.PrivateName
import all C26WeakDetourData
import all C32Q6CertificatesRows16

namespace Erdos556External.C26Q6Certificates
open C32WeakDetourData
open C32Q6Certificates (profile)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "rowC286At16%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows16 `Erdos556External.C32Q6Certificates.row16))

macro "checkC286At16%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows16 `Erdos556External.C32Q6Certificates.check16))

private theorem guard16 : ∀ j : Fin 26, eligible (profile 16) (profile j) →
    C26WeakDetourData.Checks (profile 16) (profile j) (rowC286At16% j) := by decide +kernel

theorem choose16 (j : Fin 26) (h : eligible (profile 16) (profile j)) :
    C26WeakDetourData.Certificate (profile 16) (profile j) :=
  C26WeakDetourData.certificate _ _ _ (checkC286At16% j h) (guard16 j h)

macro "rowC286At17%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows16 `Erdos556External.C32Q6Certificates.row17))

macro "checkC286At17%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows16 `Erdos556External.C32Q6Certificates.check17))

private theorem guard17 : ∀ j : Fin 26, eligible (profile 17) (profile j) →
    C26WeakDetourData.Checks (profile 17) (profile j) (rowC286At17% j) := by decide +kernel

theorem choose17 (j : Fin 26) (h : eligible (profile 17) (profile j)) :
    C26WeakDetourData.Certificate (profile 17) (profile j) :=
  C26WeakDetourData.certificate _ _ _ (checkC286At17% j h) (guard17 j h)

macro "rowC286At18%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows16 `Erdos556External.C32Q6Certificates.row18))

macro "checkC286At18%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows16 `Erdos556External.C32Q6Certificates.check18))

private theorem guard18 : ∀ j : Fin 26, eligible (profile 18) (profile j) →
    C26WeakDetourData.Checks (profile 18) (profile j) (rowC286At18% j) := by decide +kernel

theorem choose18 (j : Fin 26) (h : eligible (profile 18) (profile j)) :
    C26WeakDetourData.Certificate (profile 18) (profile j) :=
  C26WeakDetourData.certificate _ _ _ (checkC286At18% j h) (guard18 j h)

macro "rowC286At19%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows16 `Erdos556External.C32Q6Certificates.row19))

private def row19Revision (j : Fin 26) : Option (Step 6) :=
  if j.val = 19 then
    some (.pay 1 ⟨[1, 2, 4, 5, 7],[],[1, 2, 3, 4, 5, 6, 7],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5,some 6]),((1,4),[some 0,some 7,some 3,some 2,some 1,none,some 4,some 5,some 6]),((1,5),[some 0,some 1,none,some 5,some 4,some 3,some 7,some 6]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5,some 6]),((2,4),[some 0,some 1,some 2,none,some 4,some 3,some 7,some 6]),((2,5),[some 0,some 1,some 2,none,some 5,some 4,some 3,some 7,some 6]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5,some 6]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5,some 6]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 6]),((5,7),[some 0,some 1,some 2,some 3,some 4,some 5,none,some 7,some 6])],[((2,5),[0, 1, 2, 5, 4, 3, 7, 6]),((2,9),[0, 1, 9, 2, 3, 4, 5, 6]),((5,9),[0, 1, 9, 5, 4, 3, 7, 6]),((7,9),[0, 1, 9, 7, 3, 4, 5, 6]),((1,4),[0, 7, 3, 2, 1, 4, 5, 6]),((4,9),[0, 7, 3, 2, 1, 9, 4, 5, 6])]⟩)
  else rowC286At19% j

private theorem guard19 : ∀ j : Fin 26, eligible (profile 19) (profile j) →
    Accepts (profile 19) (profile j) (row19Revision j) ∧
      C26WeakDetourData.Checks (profile 19) (profile j) (row19Revision j) := by decide +kernel

theorem choose19 (j : Fin 26) (h : eligible (profile 19) (profile j)) :
    C26WeakDetourData.Certificate (profile 19) (profile j) :=
  C26WeakDetourData.certificate _ _ _ (guard19 j h).1 (guard19 j h).2

#print axioms choose19

end Erdos556External.C26Q6Certificates
