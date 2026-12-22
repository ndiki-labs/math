module
public meta import Lean.PrivateName
import all C39WeakDetourData
import all C32Q5CertificatesRows12

namespace Erdos556External.C39Q5Certificates
open C32WeakDetourData
open C32Q5Certificates (profile)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "rowC395At12%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows12 `Erdos556External.C32Q5Certificates.row12))

macro "checkC395At12%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows12 `Erdos556External.C32Q5Certificates.check12))

private theorem guard12 : ∀ j : Fin 14, eligible (profile 12) (profile j) →
    C39WeakDetourData.Checks (profile 12) (profile j) (rowC395At12% j) := by decide +kernel

theorem choose12 (j : Fin 14) (h : eligible (profile 12) (profile j)) :
    C39WeakDetourData.Certificate (profile 12) (profile j) :=
  C39WeakDetourData.certificate _ _ _ (checkC395At12% j h) (guard12 j h)

macro "rowC395At13%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows12 `Erdos556External.C32Q5Certificates.row13))

macro "checkC395At13%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows12 `Erdos556External.C32Q5Certificates.check13))

private theorem guard13 : ∀ j : Fin 14, eligible (profile 13) (profile j) →
    C39WeakDetourData.Checks (profile 13) (profile j) (rowC395At13% j) := by decide +kernel

theorem choose13 (j : Fin 14) (h : eligible (profile 13) (profile j)) :
    C39WeakDetourData.Certificate (profile 13) (profile j) :=
  C39WeakDetourData.certificate _ _ _ (checkC395At13% j h) (guard13 j h)

end Erdos556External.C39Q5Certificates
