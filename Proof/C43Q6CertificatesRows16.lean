module
public meta import Lean.PrivateName
import all C43WeakDetourData
import all C32Q6CertificatesRows16

namespace Erdos556External.C43Q6Certificates
open C32WeakDetourData
open C32Q6Certificates (profile)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "rowC306At16%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows16 `Erdos556External.C32Q6Certificates.row16))

macro "checkC306At16%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows16 `Erdos556External.C32Q6Certificates.check16))

private theorem guard16 : ∀ j : Fin 26, eligible (profile 16) (profile j) →
    C43WeakDetourData.Checks (profile 16) (profile j) (rowC306At16% j) := by decide +kernel

theorem choose16 (j : Fin 26) (h : eligible (profile 16) (profile j)) :
    C43WeakDetourData.Certificate (profile 16) (profile j) :=
  C43WeakDetourData.certificate _ _ _ (checkC306At16% j h) (guard16 j h)

macro "rowC306At17%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows16 `Erdos556External.C32Q6Certificates.row17))

macro "checkC306At17%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows16 `Erdos556External.C32Q6Certificates.check17))

private theorem guard17 : ∀ j : Fin 26, eligible (profile 17) (profile j) →
    C43WeakDetourData.Checks (profile 17) (profile j) (rowC306At17% j) := by decide +kernel

theorem choose17 (j : Fin 26) (h : eligible (profile 17) (profile j)) :
    C43WeakDetourData.Certificate (profile 17) (profile j) :=
  C43WeakDetourData.certificate _ _ _ (checkC306At17% j h) (guard17 j h)

macro "rowC306At18%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows16 `Erdos556External.C32Q6Certificates.row18))

macro "checkC306At18%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows16 `Erdos556External.C32Q6Certificates.check18))

private theorem guard18 : ∀ j : Fin 26, eligible (profile 18) (profile j) →
    C43WeakDetourData.Checks (profile 18) (profile j) (rowC306At18% j) := by decide +kernel

theorem choose18 (j : Fin 26) (h : eligible (profile 18) (profile j)) :
    C43WeakDetourData.Certificate (profile 18) (profile j) :=
  C43WeakDetourData.certificate _ _ _ (checkC306At18% j h) (guard18 j h)

macro "rowC306At19%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows16 `Erdos556External.C32Q6Certificates.row19))

macro "checkC306At19%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows16 `Erdos556External.C32Q6Certificates.check19))

private theorem guard19 : ∀ j : Fin 26, eligible (profile 19) (profile j) →
    C43WeakDetourData.Checks (profile 19) (profile j) (rowC306At19% j) := by decide +kernel

theorem choose19 (j : Fin 26) (h : eligible (profile 19) (profile j)) :
    C43WeakDetourData.Certificate (profile 19) (profile j) :=
  C43WeakDetourData.certificate _ _ _ (checkC306At19% j h) (guard19 j h)

end Erdos556External.C43Q6Certificates
