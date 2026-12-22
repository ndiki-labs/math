module
public meta import Lean.PrivateName
import all C26WeakDetourData
import all C32Q6CertificatesRows12

namespace Erdos556External.C26Q6Certificates
open C32WeakDetourData
open C32Q6Certificates (profile)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "rowC286At12%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows12 `Erdos556External.C32Q6Certificates.row12))

macro "checkC286At12%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows12 `Erdos556External.C32Q6Certificates.check12))

private theorem guard12 : ∀ j : Fin 26, eligible (profile 12) (profile j) →
    C26WeakDetourData.Checks (profile 12) (profile j) (rowC286At12% j) := by decide +kernel

theorem choose12 (j : Fin 26) (h : eligible (profile 12) (profile j)) :
    C26WeakDetourData.Certificate (profile 12) (profile j) :=
  C26WeakDetourData.certificate _ _ _ (checkC286At12% j h) (guard12 j h)

macro "rowC286At13%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows12 `Erdos556External.C32Q6Certificates.row13))

macro "checkC286At13%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows12 `Erdos556External.C32Q6Certificates.check13))

private theorem guard13 : ∀ j : Fin 26, eligible (profile 13) (profile j) →
    C26WeakDetourData.Checks (profile 13) (profile j) (rowC286At13% j) := by decide +kernel

theorem choose13 (j : Fin 26) (h : eligible (profile 13) (profile j)) :
    C26WeakDetourData.Certificate (profile 13) (profile j) :=
  C26WeakDetourData.certificate _ _ _ (checkC286At13% j h) (guard13 j h)

macro "rowC286At14%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows12 `Erdos556External.C32Q6Certificates.row14))

macro "checkC286At14%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows12 `Erdos556External.C32Q6Certificates.check14))

private theorem guard14 : ∀ j : Fin 26, eligible (profile 14) (profile j) →
    C26WeakDetourData.Checks (profile 14) (profile j) (rowC286At14% j) := by decide +kernel

theorem choose14 (j : Fin 26) (h : eligible (profile 14) (profile j)) :
    C26WeakDetourData.Certificate (profile 14) (profile j) :=
  C26WeakDetourData.certificate _ _ _ (checkC286At14% j h) (guard14 j h)

macro "rowC286At15%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows12 `Erdos556External.C32Q6Certificates.row15))

macro "checkC286At15%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows12 `Erdos556External.C32Q6Certificates.check15))

private theorem guard15 : ∀ j : Fin 26, eligible (profile 15) (profile j) →
    C26WeakDetourData.Checks (profile 15) (profile j) (rowC286At15% j) := by decide +kernel

theorem choose15 (j : Fin 26) (h : eligible (profile 15) (profile j)) :
    C26WeakDetourData.Certificate (profile 15) (profile j) :=
  C26WeakDetourData.certificate _ _ _ (checkC286At15% j h) (guard15 j h)

end Erdos556External.C26Q6Certificates
