module
public meta import Lean.PrivateName
import all C43WeakDetourData
import all C32Q6CertificatesRows0

namespace Erdos556External.C43Q6Certificates
open C32WeakDetourData
open C32Q6Certificates (profile)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "rowC306At0%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows0 `Erdos556External.C32Q6Certificates.row0))

macro "checkC306At0%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows0 `Erdos556External.C32Q6Certificates.check0))

private theorem guard0 : ∀ j : Fin 26, eligible (profile 0) (profile j) →
    C43WeakDetourData.Checks (profile 0) (profile j) (rowC306At0% j) := by decide +kernel

theorem choose0 (j : Fin 26) (h : eligible (profile 0) (profile j)) :
    C43WeakDetourData.Certificate (profile 0) (profile j) :=
  C43WeakDetourData.certificate _ _ _ (checkC306At0% j h) (guard0 j h)

macro "rowC306At1%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows0 `Erdos556External.C32Q6Certificates.row1))

macro "checkC306At1%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows0 `Erdos556External.C32Q6Certificates.check1))

private theorem guard1 : ∀ j : Fin 26, eligible (profile 1) (profile j) →
    C43WeakDetourData.Checks (profile 1) (profile j) (rowC306At1% j) := by decide +kernel

theorem choose1 (j : Fin 26) (h : eligible (profile 1) (profile j)) :
    C43WeakDetourData.Certificate (profile 1) (profile j) :=
  C43WeakDetourData.certificate _ _ _ (checkC306At1% j h) (guard1 j h)

macro "rowC306At2%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows0 `Erdos556External.C32Q6Certificates.row2))

macro "checkC306At2%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows0 `Erdos556External.C32Q6Certificates.check2))

private theorem guard2 : ∀ j : Fin 26, eligible (profile 2) (profile j) →
    C43WeakDetourData.Checks (profile 2) (profile j) (rowC306At2% j) := by decide +kernel

theorem choose2 (j : Fin 26) (h : eligible (profile 2) (profile j)) :
    C43WeakDetourData.Certificate (profile 2) (profile j) :=
  C43WeakDetourData.certificate _ _ _ (checkC306At2% j h) (guard2 j h)

macro "rowC306At3%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows0 `Erdos556External.C32Q6Certificates.row3))

macro "checkC306At3%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows0 `Erdos556External.C32Q6Certificates.check3))

private theorem guard3 : ∀ j : Fin 26, eligible (profile 3) (profile j) →
    C43WeakDetourData.Checks (profile 3) (profile j) (rowC306At3% j) := by decide +kernel

theorem choose3 (j : Fin 26) (h : eligible (profile 3) (profile j)) :
    C43WeakDetourData.Certificate (profile 3) (profile j) :=
  C43WeakDetourData.certificate _ _ _ (checkC306At3% j h) (guard3 j h)

end Erdos556External.C43Q6Certificates
