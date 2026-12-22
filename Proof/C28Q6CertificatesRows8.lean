module
public meta import Lean.PrivateName
import all C28WeakDetourData
import all C32Q6CertificatesRows8

namespace Erdos556External.C28Q6Certificates
open C32WeakDetourData
open C32Q6Certificates (profile)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "rowC286At8%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows8 `Erdos556External.C32Q6Certificates.row8))

macro "checkC286At8%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows8 `Erdos556External.C32Q6Certificates.check8))

private theorem guard8 : ∀ j : Fin 26, eligible (profile 8) (profile j) →
    C28WeakDetourData.Checks (profile 8) (profile j) (rowC286At8% j) := by decide +kernel

theorem choose8 (j : Fin 26) (h : eligible (profile 8) (profile j)) :
    C28WeakDetourData.Certificate (profile 8) (profile j) :=
  C28WeakDetourData.certificate _ _ _ (checkC286At8% j h) (guard8 j h)

macro "rowC286At9%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows8 `Erdos556External.C32Q6Certificates.row9))

macro "checkC286At9%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows8 `Erdos556External.C32Q6Certificates.check9))

private theorem guard9 : ∀ j : Fin 26, eligible (profile 9) (profile j) →
    C28WeakDetourData.Checks (profile 9) (profile j) (rowC286At9% j) := by decide +kernel

theorem choose9 (j : Fin 26) (h : eligible (profile 9) (profile j)) :
    C28WeakDetourData.Certificate (profile 9) (profile j) :=
  C28WeakDetourData.certificate _ _ _ (checkC286At9% j h) (guard9 j h)

macro "rowC286At10%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows8 `Erdos556External.C32Q6Certificates.row10))

macro "checkC286At10%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows8 `Erdos556External.C32Q6Certificates.check10))

private theorem guard10 : ∀ j : Fin 26, eligible (profile 10) (profile j) →
    C28WeakDetourData.Checks (profile 10) (profile j) (rowC286At10% j) := by decide +kernel

theorem choose10 (j : Fin 26) (h : eligible (profile 10) (profile j)) :
    C28WeakDetourData.Certificate (profile 10) (profile j) :=
  C28WeakDetourData.certificate _ _ _ (checkC286At10% j h) (guard10 j h)

macro "rowC286At11%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows8 `Erdos556External.C32Q6Certificates.row11))

private def row11Revision (j : Fin 26) : Option (Step 6) :=
  if j.val = 11 then
    some (.pay 2 ⟨[3, 4, 7, 8],[9],[4, 3, 7, 5, 8],[((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5,some 6]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 5,some 6]),((3,8),[some 0,some 1,some 2,some 3,none,some 8,some 5,some 6]),((3,9),[some 0,some 1,some 2,some 9,none,some 3,some 4,some 5,some 6]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 5,some 6]),((4,8),[some 0,some 1,some 2,some 3,some 4,none,some 8,some 5,some 6]),((4,9),[some 0,some 1,some 2,some 9,none,some 4,some 5,some 6]),((7,8),[some 0,some 1,some 2,some 3,some 7,none,some 8,some 5,some 6]),((7,9),[some 0,some 1,some 2,some 9,none,some 7,some 5,some 6]),((8,9),[some 0,some 1,some 2,some 9,none,some 8,some 5,some 6])],[((4,6),[0, 1, 2, 3, 7, 5, 4, 6]),((7,8),[0, 1, 2, 3, 7, 8, 5, 6]),((2,4),[0, 1, 2, 4, 3, 7, 5, 6]),((3,9),[0, 1, 2, 9, 3, 4, 5, 6]),((4,9),[0, 1, 2, 9, 4, 3, 7, 5, 6]),((7,9),[0, 1, 2, 9, 7, 3, 4, 5, 6]),((8,9),[0, 1, 2, 9, 8, 3, 4, 5, 6]),((1,9),[0, 1, 9, 2, 3, 4, 5, 6])]⟩)
  else rowC286At11% j

private theorem guard11 : ∀ j : Fin 26, eligible (profile 11) (profile j) →
    Accepts (profile 11) (profile j) (row11Revision j) ∧
      C28WeakDetourData.Checks (profile 11) (profile j) (row11Revision j) := by decide +kernel

theorem choose11 (j : Fin 26) (h : eligible (profile 11) (profile j)) :
    C28WeakDetourData.Certificate (profile 11) (profile j) :=
  C28WeakDetourData.certificate _ _ _ (guard11 j h).1 (guard11 j h).2

#print axioms choose11

end Erdos556External.C28Q6Certificates
