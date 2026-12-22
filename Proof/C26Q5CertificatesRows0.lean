module
public meta import Lean.PrivateName
import all C26WeakDetourData
import all C32Q5CertificatesRows0

namespace Erdos556External.C26Q5Certificates
open C32WeakDetourData
open C32Q5Certificates (profile)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "rowC285At0%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows0 `Erdos556External.C32Q5Certificates.row0))

macro "checkC285At0%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows0 `Erdos556External.C32Q5Certificates.check0))

private theorem guard0 : ∀ j : Fin 14, eligible (profile 0) (profile j) →
    C26WeakDetourData.Checks (profile 0) (profile j) (rowC285At0% j) := by decide +kernel

theorem choose0 (j : Fin 14) (h : eligible (profile 0) (profile j)) :
    C26WeakDetourData.Certificate (profile 0) (profile j) :=
  C26WeakDetourData.certificate _ _ _ (checkC285At0% j h) (guard0 j h)

macro "rowC285At1%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows0 `Erdos556External.C32Q5Certificates.row1))

private def row1Revision (j : Fin 14) : Option (Step 5) :=
  if j.val=1 then some (.pay 2 ⟨[4, 5, 6, 7],[8],[5, 4, 3, 6, 0, 7],[((4,5),[some 0, some 1, some 2, some 3, some 4, none, some 5]), ((4,6),[some 0, some 1, some 2, some 3, some 6, none, some 4, some 5]), ((4,7),[some 0, some 1, some 2, some 3, some 7, none, some 4, some 5]), ((4,8),[some 0, some 1, some 2, some 8, none, some 4, some 5]), ((5,6),[some 0, some 1, some 2, some 3, some 6, none, some 5]), ((5,7),[some 0, some 1, some 2, some 3, some 7, none, some 5]), ((5,8),[some 0, some 6, some 3, some 2, some 8, none, some 5]), ((6,7),[some 0, some 6, none, some 7, some 3, some 4, some 5]), ((6,8),[some 0, some 6, none, some 8, some 2, some 3, some 4, some 5]), ((7,8),[some 0, some 7, none, some 8, some 2, some 3, some 4, some 5])],[((3,8),[0, 1, 2, 8, 3, 4, 5]), ((6,8),[0, 1, 2, 8, 6, 3, 4, 5]), ((7,8),[0, 1, 2, 8, 7, 3, 4, 5]), ((1,8),[0, 1, 8, 2, 3, 4, 5]), ((1,4),[0, 6, 3, 2, 1, 4, 5]), ((4,8),[0, 6, 3, 2, 8, 4, 5])]⟩) else rowC285At1% j

private theorem guard1 : ∀ j : Fin 14, eligible (profile 1) (profile j) →
    Accepts (profile 1) (profile j) (row1Revision j) ∧
      C26WeakDetourData.Checks (profile 1) (profile j) (row1Revision j) := by decide +kernel

theorem choose1 (j : Fin 14) (h : eligible (profile 1) (profile j)) :
    C26WeakDetourData.Certificate (profile 1) (profile j) :=
  C26WeakDetourData.certificate _ _ _ (guard1 j h).1 (guard1 j h).2

macro "rowC285At2%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows0 `Erdos556External.C32Q5Certificates.row2))

macro "checkC285At2%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows0 `Erdos556External.C32Q5Certificates.check2))

private theorem guard2 : ∀ j : Fin 14, eligible (profile 2) (profile j) →
    C26WeakDetourData.Checks (profile 2) (profile j) (rowC285At2% j) := by decide +kernel

theorem choose2 (j : Fin 14) (h : eligible (profile 2) (profile j)) :
    C26WeakDetourData.Certificate (profile 2) (profile j) :=
  C26WeakDetourData.certificate _ _ _ (checkC285At2% j h) (guard2 j h)

macro "rowC285At3%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows0 `Erdos556External.C32Q5Certificates.row3))

macro "checkC285At3%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows0 `Erdos556External.C32Q5Certificates.check3))

private theorem guard3 : ∀ j : Fin 14, eligible (profile 3) (profile j) →
    C26WeakDetourData.Checks (profile 3) (profile j) (rowC285At3% j) := by decide +kernel

theorem choose3 (j : Fin 14) (h : eligible (profile 3) (profile j)) :
    C26WeakDetourData.Certificate (profile 3) (profile j) :=
  C26WeakDetourData.certificate _ _ _ (checkC285At3% j h) (guard3 j h)

end Erdos556External.C26Q5Certificates
