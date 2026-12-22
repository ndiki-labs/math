module
public meta import Lean.PrivateName
import all C28WeakDetourData
import all C32Q6CertificatesRows0

namespace Erdos556External.C28Q6Certificates
open C32WeakDetourData
open C32Q6Certificates (profile)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "rowC286At0%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows0 `Erdos556External.C32Q6Certificates.row0))

macro "checkC286At0%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows0 `Erdos556External.C32Q6Certificates.check0))

private theorem guard0 : ∀ j : Fin 26, eligible (profile 0) (profile j) →
    C28WeakDetourData.Checks (profile 0) (profile j) (rowC286At0% j) := by decide +kernel

theorem choose0 (j : Fin 26) (h : eligible (profile 0) (profile j)) :
    C28WeakDetourData.Certificate (profile 0) (profile j) :=
  C28WeakDetourData.certificate _ _ _ (checkC286At0% j h) (guard0 j h)

macro "rowC286At1%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows0 `Erdos556External.C32Q6Certificates.row1))

macro "checkC286At1%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows0 `Erdos556External.C32Q6Certificates.check1))

private theorem guard1 : ∀ j : Fin 26, eligible (profile 1) (profile j) →
    C28WeakDetourData.Checks (profile 1) (profile j) (rowC286At1% j) := by decide +kernel

theorem choose1 (j : Fin 26) (h : eligible (profile 1) (profile j)) :
    C28WeakDetourData.Certificate (profile 1) (profile j) :=
  C28WeakDetourData.certificate _ _ _ (checkC286At1% j h) (guard1 j h)

macro "rowC286At2%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows0 `Erdos556External.C32Q6Certificates.row2))

private def row2Revision (j : Fin 26) : Option (Step 6) :=
  if j.val = 2 then
    some (.pay 0 ⟨[1, 2, 7, 8],[9],[2, 1, 7, 3, 8],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5,some 6]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5,some 6]),((1,8),[some 0,some 1,none,some 8,some 3,some 4,some 5,some 6]),((1,9),[some 0,some 9,none,some 1,some 2,some 3,some 4,some 5,some 6]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5,some 6]),((2,8),[some 0,some 1,some 2,none,some 8,some 3,some 4,some 5,some 6]),((2,9),[some 0,some 9,none,some 2,some 3,some 4,some 5,some 6]),((7,8),[some 0,some 1,some 7,none,some 8,some 3,some 4,some 5,some 6]),((7,9),[some 0,some 9,none,some 7,some 3,some 4,some 5,some 6]),((8,9),[some 0,some 9,none,some 8,some 3,some 4,some 5,some 6])],[((2,4),[0, 1, 7, 3, 2, 4, 5, 6]),((7,8),[0, 1, 7, 8, 3, 4, 5, 6]),((0,2),[0, 2, 1, 7, 3, 4, 5, 6]),((1,9),[0, 9, 1, 2, 3, 4, 5, 6]),((2,9),[0, 9, 2, 1, 7, 3, 4, 5, 6]),((7,9),[0, 9, 7, 1, 2, 3, 4, 5, 6]),((8,9),[0, 9, 8, 1, 2, 3, 4, 5, 6])]⟩)
  else rowC286At2% j

private theorem guard2 : ∀ j : Fin 26, eligible (profile 2) (profile j) →
    Accepts (profile 2) (profile j) (row2Revision j) ∧
      C28WeakDetourData.Checks (profile 2) (profile j) (row2Revision j) := by decide +kernel

theorem choose2 (j : Fin 26) (h : eligible (profile 2) (profile j)) :
    C28WeakDetourData.Certificate (profile 2) (profile j) :=
  C28WeakDetourData.certificate _ _ _ (guard2 j h).1 (guard2 j h).2

#print axioms choose2

macro "rowC286At3%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows0 `Erdos556External.C32Q6Certificates.row3))

macro "checkC286At3%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows0 `Erdos556External.C32Q6Certificates.check3))

private theorem guard3 : ∀ j : Fin 26, eligible (profile 3) (profile j) →
    C28WeakDetourData.Checks (profile 3) (profile j) (rowC286At3% j) := by decide +kernel

theorem choose3 (j : Fin 26) (h : eligible (profile 3) (profile j)) :
    C28WeakDetourData.Certificate (profile 3) (profile j) :=
  C28WeakDetourData.certificate _ _ _ (checkC286At3% j h) (guard3 j h)

end Erdos556External.C28Q6Certificates
