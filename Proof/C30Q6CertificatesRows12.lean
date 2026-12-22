module
public meta import Lean.PrivateName
import all C30WeakDetourData
import all C32Q6CertificatesRows12

namespace Erdos556External.C30Q6Certificates
open C32WeakDetourData
open C32Q6Certificates (profile)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "rowC306At12%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows12 `Erdos556External.C32Q6Certificates.row12))

macro "checkC306At12%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows12 `Erdos556External.C32Q6Certificates.check12))

private theorem guard12 : ∀ j : Fin 26, eligible (profile 12) (profile j) →
    C30WeakDetourData.Checks (profile 12) (profile j) (rowC306At12% j) := by decide +kernel

theorem choose12 (j : Fin 26) (h : eligible (profile 12) (profile j)) :
    C30WeakDetourData.Certificate (profile 12) (profile j) :=
  C30WeakDetourData.certificate _ _ _ (checkC306At12% j h) (guard12 j h)

macro "rowC306At13%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows12 `Erdos556External.C32Q6Certificates.row13))

macro "checkC306At13%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows12 `Erdos556External.C32Q6Certificates.check13))

private theorem guard13 : ∀ j : Fin 26, eligible (profile 13) (profile j) →
    C30WeakDetourData.Checks (profile 13) (profile j) (rowC306At13% j) := by decide +kernel

theorem choose13 (j : Fin 26) (h : eligible (profile 13) (profile j)) :
    C30WeakDetourData.Certificate (profile 13) (profile j) :=
  C30WeakDetourData.certificate _ _ _ (checkC306At13% j h) (guard13 j h)

macro "rowC306At14%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows12 `Erdos556External.C32Q6Certificates.row14))

macro "checkC306At14%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows12 `Erdos556External.C32Q6Certificates.check14))

private theorem guard14 : ∀ j : Fin 26, eligible (profile 14) (profile j) →
    C30WeakDetourData.Checks (profile 14) (profile j) (rowC306At14% j) := by decide +kernel

theorem choose14 (j : Fin 26) (h : eligible (profile 14) (profile j)) :
    C30WeakDetourData.Certificate (profile 14) (profile j) :=
  C30WeakDetourData.certificate _ _ _ (checkC306At14% j h) (guard14 j h)

macro "rowC306At15%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows12 `Erdos556External.C32Q6Certificates.row15))

macro "checkC306At15%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows12 `Erdos556External.C32Q6Certificates.check15))

private theorem guard15 : ∀ j : Fin 26, eligible (profile 15) (profile j) →
    C30WeakDetourData.Checks (profile 15) (profile j) (rowC306At15% j) := by decide +kernel

theorem choose15 (j : Fin 26) (h : eligible (profile 15) (profile j)) :
    C30WeakDetourData.Certificate (profile 15) (profile j) :=
  C30WeakDetourData.certificate _ _ _ (checkC306At15% j h) (guard15 j h)

end Erdos556External.C30Q6Certificates
