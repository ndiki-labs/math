module
public meta import Lean.PrivateName
import all C30WeakDetourData
import all C32Q5CertificatesRows0

namespace Erdos556External.C30Q5Certificates
open C32WeakDetourData
open C32Q5Certificates (profile)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "rowC305At0%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows0 `Erdos556External.C32Q5Certificates.row0))

macro "checkC305At0%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows0 `Erdos556External.C32Q5Certificates.check0))

private theorem guard0 : ∀ j : Fin 14, eligible (profile 0) (profile j) →
    C30WeakDetourData.Checks (profile 0) (profile j) (rowC305At0% j) := by decide +kernel

theorem choose0 (j : Fin 14) (h : eligible (profile 0) (profile j)) :
    C30WeakDetourData.Certificate (profile 0) (profile j) :=
  C30WeakDetourData.certificate _ _ _ (checkC305At0% j h) (guard0 j h)

macro "rowC305At1%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows0 `Erdos556External.C32Q5Certificates.row1))

macro "checkC305At1%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows0 `Erdos556External.C32Q5Certificates.check1))

private theorem guard1 : ∀ j : Fin 14, eligible (profile 1) (profile j) →
    C30WeakDetourData.Checks (profile 1) (profile j) (rowC305At1% j) := by decide +kernel

theorem choose1 (j : Fin 14) (h : eligible (profile 1) (profile j)) :
    C30WeakDetourData.Certificate (profile 1) (profile j) :=
  C30WeakDetourData.certificate _ _ _ (checkC305At1% j h) (guard1 j h)

macro "rowC305At2%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows0 `Erdos556External.C32Q5Certificates.row2))

macro "checkC305At2%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows0 `Erdos556External.C32Q5Certificates.check2))

private theorem guard2 : ∀ j : Fin 14, eligible (profile 2) (profile j) →
    C30WeakDetourData.Checks (profile 2) (profile j) (rowC305At2% j) := by decide +kernel

theorem choose2 (j : Fin 14) (h : eligible (profile 2) (profile j)) :
    C30WeakDetourData.Certificate (profile 2) (profile j) :=
  C30WeakDetourData.certificate _ _ _ (checkC305At2% j h) (guard2 j h)

macro "rowC305At3%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows0 `Erdos556External.C32Q5Certificates.row3))

macro "checkC305At3%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows0 `Erdos556External.C32Q5Certificates.check3))

private theorem guard3 : ∀ j : Fin 14, eligible (profile 3) (profile j) →
    C30WeakDetourData.Checks (profile 3) (profile j) (rowC305At3% j) := by decide +kernel

theorem choose3 (j : Fin 14) (h : eligible (profile 3) (profile j)) :
    C30WeakDetourData.Certificate (profile 3) (profile j) :=
  C30WeakDetourData.certificate _ _ _ (checkC305At3% j h) (guard3 j h)

end Erdos556External.C30Q5Certificates
